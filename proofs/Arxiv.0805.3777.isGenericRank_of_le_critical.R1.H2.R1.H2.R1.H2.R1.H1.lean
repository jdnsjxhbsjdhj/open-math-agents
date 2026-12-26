import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Proof of H1: complex tangent spanning for all cubic formats (m, m, m) with m >= 7. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H1

open MvPolynomial

/-- Complex tangent spanning predicate for format (a, b, c) at rank r. -/
def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))

section FillsEngine

abbrev Coord (α β γ : Type) := α ⊕ β ⊕ γ
abbrev Pt (S E F G : Type) := S ⊕ E ⊕ F ⊕ G
abbrev Conf (α β γ S E F G : Type) := Pt S E F G × Coord α β γ → ℂ
abbrev Col (α β γ S E F G : Type) := ((S ⊕ E) × α) ⊕ ((S ⊕ F) × β) ⊕ ((S ⊕ G) × γ)

def pt1 {S E F G : Type} : S ⊕ E → Pt S E F G :=
  Sum.elim Sum.inl (fun x => Sum.inr (Sum.inl x))

def pt2 {S E F G : Type} : S ⊕ F → Pt S E F G :=
  Sum.elim Sum.inl (fun y => Sum.inr (Sum.inr (Sum.inl y)))

def pt3 {S E F G : Type} : S ⊕ G → Pt S E F G :=
  Sum.elim Sum.inl (fun z => Sum.inr (Sum.inr (Sum.inr z)))

def gen1 {α β γ : Type} [DecidableEq α] (v : β → ℂ) (w : γ → ℂ) (i : α) : α × β × γ → ℂ :=
  fun t => if t.1 = i then v t.2.1 * w t.2.2 else 0

def gen2 {α β γ : Type} [DecidableEq β] (u : α → ℂ) (w : γ → ℂ) (j : β) : α × β × γ → ℂ :=
  fun t => if t.2.1 = j then u t.1 * w t.2.2 else 0

def gen3 {α β γ : Type} [DecidableEq γ] (u : α → ℂ) (v : β → ℂ) (k : γ) : α × β × γ → ℂ :=
  fun t => if t.2.2 = k then u t.1 * v t.2.1 else 0

def uvec {α β γ S E F G : Type} (c : Conf α β γ S E F G) (p : Pt S E F G) : α → ℂ :=
  fun i => c (p, Sum.inl i)

def vvec {α β γ S E F G : Type} (c : Conf α β γ S E F G) (p : Pt S E F G) : β → ℂ :=
  fun j => c (p, Sum.inr (Sum.inl j))

def wvec {α β γ S E F G : Type} (c : Conf α β γ S E F G) (p : Pt S E F G) : γ → ℂ :=
  fun k => c (p, Sum.inr (Sum.inr k))

def gens {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : Conf α β γ S E F G) : Col α β γ S E F G → (α × β × γ → ℂ)
  | Sum.inl (p, i) => gen1 (vvec c (pt1 p)) (wvec c (pt1 p)) i
  | Sum.inr (Sum.inl (p, j)) => gen2 (uvec c (pt2 p)) (wvec c (pt2 p)) j
  | Sum.inr (Sum.inr (p, k)) => gen3 (uvec c (pt3 p)) (vvec c (pt3 p)) k

def SpanC {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : Conf α β γ S E F G) : Submodule ℂ (α × β × γ → ℂ) :=
  Submodule.span ℂ (Set.range (gens c))

def FillsT (α β γ S E F G : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] : Prop :=
  ∃ c : Conf α β γ S E F G, SpanC c = ⊤

def GenT (α β γ S E F G : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] : Prop :=
  ∃ P : MvPolynomial (Pt S E F G × Coord α β γ) ℂ, P ≠ 0 ∧
    ∀ c : Conf α β γ S E F G, eval c P ≠ 0 → SpanC c = ⊤

private lemma exists_eval_ne_zero {σ : Type} {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    ∃ x : σ → ℂ, eval x P ≠ 0 := by
  by_contra! h
  exact hP (MvPolynomial.funext fun x => by simpa using h x)

private lemma eq_top_of_single {T : Type} [Fintype T] [DecidableEq T] (N : Submodule ℂ (T → ℂ))
    (h : ∀ t, (Pi.single t 1 : T → ℂ) ∈ N) : N = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rw [pi_eq_sum_univ' y]
  exact N.sum_mem fun t _ => N.smul_mem _ (h t)

private lemma map_mem_of_span {α β γ S E F G V : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [AddCommGroup V] [Module ℂ V]
    (L : (α × β × γ → ℂ) →ₗ[ℂ] V) (N : Submodule ℂ V) (c : Conf α β γ S E F G)
    (hc : SpanC c = ⊤) (h : ∀ col, L (gens c col) ∈ N) (f : α × β × γ → ℂ) : L f ∈ N := by
  have hle : (SpanC c).map L ≤ N := by
    rw [SpanC, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨col, rfl⟩, rfl⟩
    exact h col
  exact hle (Submodule.mem_map_of_mem (by rw [hc]; trivial))

private noncomputable def gensP {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] : Col α β γ S E F G → (α × β × γ) →
    MvPolynomial (Pt S E F G × Coord α β γ) ℂ
  | Sum.inl (p, i) => fun t =>
      if t.1 = i then X (pt1 p, Sum.inr (Sum.inl t.2.1)) * X (pt1 p, Sum.inr (Sum.inr t.2.2)) else 0
  | Sum.inr (Sum.inl (p, j)) => fun t =>
      if t.2.1 = j then X (pt2 p, Sum.inl t.1) * X (pt2 p, Sum.inr (Sum.inr t.2.2)) else 0
  | Sum.inr (Sum.inr (p, k)) => fun t =>
      if t.2.2 = k then X (pt3 p, Sum.inl t.1) * X (pt3 p, Sum.inr (Sum.inl t.2.1)) else 0

private lemma eval_gensP {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : Conf α β γ S E F G) (col : Col α β γ S E F G) (t : α × β × γ) :
    eval c (gensP col t) = gens c col t := by
  rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩
  · simp only [gensP, gens, gen1, vvec, wvec]; split_ifs <;> simp
  · simp only [gensP, gens, gen2, uvec, wvec]; split_ifs <;> simp
  · simp only [gensP, gens, gen3, uvec, vvec]; split_ifs <;> simp

private lemma FillsT.gen {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype S] [Fintype E] [Fintype F] [Fintype G]
    (h : FillsT α β γ S E F G) : GenT α β γ S E F G := by
  classical
  obtain ⟨c0, hc0⟩ := h
  have hmem : ∀ t : α × β × γ, ∃ r : Col α β γ S E F G → ℂ,
      ∑ col, r col • gens c0 col = Pi.single t 1 := by
    intro t
    have ht : (Pi.single t 1 : α × β × γ → ℂ) ∈ SpanC c0 := by rw [hc0]; trivial
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp ht
  choose r hr using hmem
  let NP : Matrix (α × β × γ) (α × β × γ) (MvPolynomial (Pt S E F G × Coord α β γ) ℂ) :=
    fun t t' => ∑ col, gensP col t * C (r t' col)
  have hN : ∀ c : Conf α β γ S E F G, ∀ t t',
      (eval c).mapMatrix NP t t' = ∑ col, r t' col * gens c col t := by
    intro c t t'
    show eval c (∑ col, gensP col t * C (r t' col)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [map_mul, eval_gensP, eval_C, mul_comm]
  have hdet : ∀ c : Conf α β γ S E F G, eval c NP.det = ((eval c).mapMatrix NP).det :=
    fun c => RingHom.map_det _ _
  refine ⟨NP.det, ?_, ?_⟩
  · intro h0
    have h1 : ((eval c0).mapMatrix NP) = 1 := by
      ext t t'
      rw [hN]
      have := congrFun (hr t') t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this, Matrix.one_apply, Pi.single_apply]
    have h2 := hdet c0
    rw [h0, map_zero, h1, Matrix.det_one] at h2
    exact zero_ne_one h2
  · intro c hc
    rw [hdet] at hc
    set N := (eval c).mapMatrix NP with hNdef
    rw [eq_top_iff]
    intro y _
    have hunit : IsUnit N.det := isUnit_iff_ne_zero.mpr hc
    have hy : y = ∑ t', (N⁻¹.mulVec y) t' • ∑ col, r t' col • gens c col := by
      have h3 : N.mulVec (N⁻¹.mulVec y) = y := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hunit, Matrix.one_mulVec]
      conv_lhs => rw [← h3]
      funext t
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro t' _
      rw [hNdef, hN, mul_comm]
    rw [hy]
    refine Submodule.sum_mem _ fun t' _ => Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun col _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨col, rfl⟩

private lemma FillsT.congr {α β γ S E F G α' β' γ' S' E' F' G' : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (ea : α ≃ α') (eb : β ≃ β') (ec : γ ≃ γ') (eS : S ≃ S') (eE : E ≃ E')
    (eF : F ≃ F') (eG : G ≃ G') (h : FillsT α β γ S E F G) : FillsT α' β' γ' S' E' F' G' := by
  obtain ⟨c, hc⟩ := h
  let ptm : Pt S' E' F' G' → Pt S E F G :=
    Sum.map eS.symm (Sum.map eE.symm (Sum.map eF.symm eG.symm))
  let cm : Coord α' β' γ' → Coord α β γ := Sum.map ea.symm (Sum.map eb.symm ec.symm)
  let c' : Conf α' β' γ' S' E' F' G' := fun pc => c (ptm pc.1, cm pc.2)
  let Φ : (α × β × γ → ℂ) →ₗ[ℂ] (α' × β' × γ' → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun t => (ea.symm t.1, eb.symm t.2.1, ec.symm t.2.2))
  refine ⟨c', ?_⟩
  rw [eq_top_iff]
  intro f' _
  have key := map_mem_of_span Φ (SpanC c') c hc ?_ (fun t => f' (ea t.1, eb t.2.1, ec t.2.2))
  · have he : Φ (fun t => f' (ea t.1, eb t.2.1, ec t.2.2)) = f' := by
      funext t; simp [Φ, LinearMap.funLeft]
    rwa [he] at key
  · intro col
    rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩
    · have : Φ (gens c (Sum.inl (p, i))) = gens c' (Sum.inl (Sum.map eS eE p, ea i)) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen1, vvec, wvec, pt1, c', ptm, cm, LinearMap.funLeft, Equiv.symm_apply_eq]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inl (p, j)))) =
          gens c' (Sum.inr (Sum.inl (Sum.map eS eF p, eb j))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen2, uvec, wvec, pt2, c', ptm, cm, LinearMap.funLeft, Equiv.symm_apply_eq]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inr (p, k)))) =
          gens c' (Sum.inr (Sum.inr (Sum.map eS eG p, ec k))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen3, uvec, vvec, pt3, c', ptm, cm, LinearMap.funLeft, Equiv.symm_apply_eq]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩

private lemma FillsT.swap12 {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (h : FillsT α β γ S E F G) : FillsT β α γ S F E G := by
  obtain ⟨c, hc⟩ := h
  let ptm : Pt S F E G → Pt S E F G :=
    Sum.elim Sum.inl (Sum.elim (fun f => Sum.inr (Sum.inr (Sum.inl f)))
      (Sum.elim (fun e => Sum.inr (Sum.inl e)) (fun g => Sum.inr (Sum.inr (Sum.inr g)))))
  let cm : Coord β α γ → Coord α β γ :=
    Sum.elim (fun b => Sum.inr (Sum.inl b)) (Sum.elim Sum.inl (fun k => Sum.inr (Sum.inr k)))
  let c' : Conf β α γ S F E G := fun pc => c (ptm pc.1, cm pc.2)
  let Φ : (α × β × γ → ℂ) →ₗ[ℂ] (β × α × γ → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun t => (t.2.1, t.1, t.2.2))
  refine ⟨c', ?_⟩
  rw [eq_top_iff]
  intro f' _
  have key := map_mem_of_span Φ (SpanC c') c hc ?_ (fun t => f' (t.2.1, t.1, t.2.2))
  · have he : Φ (fun t => f' (t.2.1, t.1, t.2.2)) = f' := by
      funext t; simp [Φ, LinearMap.funLeft]
    rwa [he] at key
  · intro col
    rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩
    · have : Φ (gens c (Sum.inl (p, i))) = gens c' (Sum.inr (Sum.inl (p, i))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen1, gen2, uvec, vvec, wvec, pt1, pt2, c', ptm, cm, LinearMap.funLeft]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inl (p, j)))) = gens c' (Sum.inl (p, j)) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen1, gen2, uvec, vvec, wvec, pt1, pt2, c', ptm, cm, LinearMap.funLeft]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inr (p, k)))) = gens c' (Sum.inr (Sum.inr (p, k))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen3, uvec, vvec, pt3, c', ptm, cm, LinearMap.funLeft, mul_comm]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩

private lemma FillsT.swap23 {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (h : FillsT α β γ S E F G) : FillsT α γ β S E G F := by
  obtain ⟨c, hc⟩ := h
  let ptm : Pt S E G F → Pt S E F G :=
    Sum.elim Sum.inl (Sum.elim (fun e => Sum.inr (Sum.inl e))
      (Sum.elim (fun g => Sum.inr (Sum.inr (Sum.inr g))) (fun f => Sum.inr (Sum.inr (Sum.inl f)))))
  let cm : Coord α γ β → Coord α β γ :=
    Sum.elim Sum.inl (Sum.elim (fun k => Sum.inr (Sum.inr k)) (fun b => Sum.inr (Sum.inl b)))
  let c' : Conf α γ β S E G F := fun pc => c (ptm pc.1, cm pc.2)
  let Φ : (α × β × γ → ℂ) →ₗ[ℂ] (α × γ × β → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun t => (t.1, t.2.2, t.2.1))
  refine ⟨c', ?_⟩
  rw [eq_top_iff]
  intro f' _
  have key := map_mem_of_span Φ (SpanC c') c hc ?_ (fun t => f' (t.1, t.2.2, t.2.1))
  · have he : Φ (fun t => f' (t.1, t.2.2, t.2.1)) = f' := by
      funext t; simp [Φ, LinearMap.funLeft]
    rwa [he] at key
  · intro col
    rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩
    · have : Φ (gens c (Sum.inl (p, i))) = gens c' (Sum.inl (p, i)) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen1, vvec, wvec, pt1, c', ptm, cm, LinearMap.funLeft, mul_comm]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inl (p, j)))) = gens c' (Sum.inr (Sum.inr (p, j))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen2, gen3, uvec, vvec, wvec, pt2, pt3, c', ptm, cm, LinearMap.funLeft]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : Φ (gens c (Sum.inr (Sum.inr (p, k)))) = gens c' (Sum.inr (Sum.inl (p, k))) := by
        funext t
        rcases p with s | e <;>
          simp [Φ, gens, gen2, gen3, uvec, vvec, wvec, pt2, pt3, c', ptm, cm, LinearMap.funLeft]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩

private lemma FillsT.mono {α β γ S E F G S' E' F' G' : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {fS : S → S'} {fE : E → E'} {fF : F → F'} {fG : G → G'}
    (hS : Function.Injective fS) (hE : Function.Injective fE) (hF : Function.Injective fF)
    (hG : Function.Injective fG) (h : FillsT α β γ S E F G) : FillsT α β γ S' E' F' G' := by
  classical
  obtain ⟨c, hc⟩ := h
  let pe : Pt S E F G → Pt S' E' F' G' := Sum.map fS (Sum.map fE (Sum.map fF fG))
  have hpe : Function.Injective pe := hS.sumMap (hE.sumMap (hF.sumMap hG))
  let e : Pt S E F G × Coord α β γ → Pt S' E' F' G' × Coord α β γ := Prod.map pe id
  have he : Function.Injective e := hpe.prodMap Function.injective_id
  let c' : Conf α β γ S' E' F' G' := Function.extend e c 0
  have hc' : ∀ p x, c' (pe p, x) = c (p, x) := fun p x => he.extend_apply c 0 (p, x)
  refine ⟨c', ?_⟩
  rw [eq_top_iff, ← hc]
  apply Submodule.span_le.mpr
  rintro _ ⟨col, rfl⟩
  rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩
  · have : gens c (Sum.inl (p, i)) = gens c' (Sum.inl (Sum.map fS fE p, i)) := by
      rcases p with s | x <;> simp only [gens, pt1, Sum.elim_inl, Sum.elim_inr,
        Sum.map_inl, Sum.map_inr] <;> congr 1 <;> funext y <;> exact (hc' _ _).symm
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  · have : gens c (Sum.inr (Sum.inl (p, j))) = gens c' (Sum.inr (Sum.inl (Sum.map fS fF p, j))) := by
      rcases p with s | x <;> simp only [gens, pt2, Sum.elim_inl, Sum.elim_inr,
        Sum.map_inl, Sum.map_inr] <;> congr 1 <;> funext y <;> exact (hc' _ _).symm
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  · have : gens c (Sum.inr (Sum.inr (p, k))) = gens c' (Sum.inr (Sum.inr (Sum.map fS fG p, k))) := by
      rcases p with s | x <;> simp only [gens, pt3, Sum.elim_inl, Sum.elim_inr,
        Sum.map_inl, Sum.map_inr] <;> congr 1 <;> funext y <;> exact (hc' _ _).symm
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩

/-- Box spanning predicate with side lengths (a, b, c), s tangent points, and (x, y, z) lines. -/
def Fills (a b c s x y z : ℕ) : Prop :=
  FillsT (Fin a) (Fin b) (Fin c) (Fin s) (Fin x) (Fin y) (Fin z)

theorem Fills.swap12 {a b c s x y z : ℕ} (h : Fills a b c s x y z) : Fills b a c s y x z :=
  FillsT.swap12 h

theorem Fills.swap23 {a b c s x y z : ℕ} (h : Fills a b c s x y z) : Fills a c b s x z y :=
  FillsT.swap23 h

theorem Fills.swap13 {a b c s x y z : ℕ} (h : Fills a b c s x y z) : Fills c b a s z y x :=
  h.swap12.swap23.swap12

theorem Fills.mono {a b c s x y z s' x' y' z' : ℕ} (h : Fills a b c s x y z)
    (hs : s ≤ s') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') : Fills a b c s' x' y' z' :=
  FillsT.mono (Fin.castLE_injective hs) (Fin.castLE_injective hx) (Fin.castLE_injective hy)
    (Fin.castLE_injective hz) h

theorem Fills.cast {a b c s x y z a' b' c' s' x' y' z' : ℕ} (h : Fills a b c s x y z)
    (ha : a = a') (hb : b = b') (hc : c = c') (hs : s = s') (hx : x = x') (hy : y = y')
    (hz : z = z') : Fills a' b' c' s' x' y' z' := by
  subst ha hb hc hs hx hy hz; exact h

private def extL {α1 α2 β γ : Type} : (α1 × β × γ → ℂ) →ₗ[ℂ] ((α1 ⊕ α2) × β × γ → ℂ) where
  toFun f := fun t => Sum.elim (fun i => f (i, t.2)) (fun _ => 0) t.1
  map_add' f g := by funext ⟨a, t⟩; cases a <;> simp
  map_smul' r f := by funext ⟨a, t⟩; cases a <;> simp

private def extR {α1 α2 β γ : Type} : (α2 × β × γ → ℂ) →ₗ[ℂ] ((α1 ⊕ α2) × β × γ → ℂ) where
  toFun f := fun t => Sum.elim (fun _ => 0) (fun i => f (i, t.2)) t.1
  map_add' f g := by funext ⟨a, t⟩; cases a <;> simp
  map_smul' r f := by funext ⟨a, t⟩; cases a <;> simp

private def extCL {α β γ1 γ2 : Type} : (α × β × γ1 → ℂ) →ₗ[ℂ] (α × β × (γ1 ⊕ γ2) → ℂ) where
  toFun f := fun t => Sum.elim (fun k => f (t.1, t.2.1, k)) (fun _ => 0) t.2.2
  map_add' f g := by funext ⟨a, b, k⟩; cases k <;> simp
  map_smul' r f := by funext ⟨a, b, k⟩; cases k <;> simp

private def extCR {α β γ1 γ2 : Type} : (α × β × γ2 → ℂ) →ₗ[ℂ] (α × β × (γ1 ⊕ γ2) → ℂ) where
  toFun f := fun t => Sum.elim (fun _ => 0) (fun k => f (t.1, t.2.1, k)) t.2.2
  map_add' f g := by funext ⟨a, b, k⟩; cases k <;> simp
  map_smul' r f := by funext ⟨a, b, k⟩; cases k <;> simp

private lemma splitT {α1 α2 β γ S1 S2 E F1 F2 G1 G2 : Type}
    [Fintype α1] [Fintype α2] [Fintype β] [Fintype γ]
    [DecidableEq α1] [DecidableEq α2] [DecidableEq β] [DecidableEq γ]
    (h1 : GenT α1 β γ S1 (E ⊕ S2) F1 G1) (h2 : GenT α2 β γ S2 (E ⊕ S1) F2 G2) :
    FillsT (α1 ⊕ α2) β γ (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) := by
  obtain ⟨P1, hP1, hf1⟩ := h1
  obtain ⟨P2, hP2, hf2⟩ := h2
  let p1 : Pt S1 (E ⊕ S2) F1 G1 → Pt (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) :=
    Sum.elim (fun s => Sum.inl (Sum.inl s))
      (Sum.elim (Sum.elim (fun e => Sum.inr (Sum.inl e)) (fun s => Sum.inl (Sum.inr s)))
        (Sum.elim (fun f => Sum.inr (Sum.inr (Sum.inl (Sum.inl f))))
          (fun g => Sum.inr (Sum.inr (Sum.inr (Sum.inl g))))))
  let p2 : Pt S2 (E ⊕ S1) F2 G2 → Pt (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) :=
    Sum.elim (fun s => Sum.inl (Sum.inr s))
      (Sum.elim (Sum.elim (fun e => Sum.inr (Sum.inl e)) (fun s => Sum.inl (Sum.inl s)))
        (Sum.elim (fun f => Sum.inr (Sum.inr (Sum.inl (Sum.inr f))))
          (fun g => Sum.inr (Sum.inr (Sum.inr (Sum.inr g))))))
  let k1 : Coord α1 β γ → Coord (α1 ⊕ α2) β γ := Sum.map Sum.inl id
  let k2 : Coord α2 β γ → Coord (α1 ⊕ α2) β γ := Sum.map Sum.inr id
  have hp1 : Function.Injective p1 := by
    rintro (s | (e | s) | f | g) (s' | (e' | s') | f' | g') h <;> simp [p1] at h <;> simp [h]
  have hp2 : Function.Injective p2 := by
    rintro (s | (e | s) | f | g) (s' | (e' | s') | f' | g') h <;> simp [p2] at h <;> simp [h]
  let e1 := Prod.map p1 k1
  let e2 := Prod.map p2 k2
  have he1 : Function.Injective e1 := hp1.prodMap (Sum.inl_injective.sumMap Function.injective_id)
  have he2 : Function.Injective e2 := hp2.prodMap (Sum.inr_injective.sumMap Function.injective_id)
  have hQ : rename e1 P1 * rename e2 P2 ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (rename_injective e1 he1)).mpr hP1)
      ((map_ne_zero_iff _ (rename_injective e2 he2)).mpr hP2)
  obtain ⟨g, hg⟩ := exists_eval_ne_zero hQ
  rw [map_mul, eval_rename, eval_rename] at hg
  have hs1 := hf1 (g ∘ e1) (left_ne_zero_of_mul hg)
  have hs2 := hf2 (g ∘ e2) (right_ne_zero_of_mul hg)
  let noR : Pt (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) → Bool :=
    Sum.elim (Sum.elim (fun _ => true) (fun _ => false))
      (Sum.elim (fun _ => false)
        (Sum.elim (Sum.elim (fun _ => true) (fun _ => false))
          (Sum.elim (fun _ => true) (fun _ => false))))
  let noL : Pt (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) → Bool :=
    Sum.elim (Sum.elim (fun _ => false) (fun _ => true))
      (Sum.elim (fun _ => false)
        (Sum.elim (Sum.elim (fun _ => false) (fun _ => true))
          (Sum.elim (fun _ => false) (fun _ => true))))
  let c : Conf (α1 ⊕ α2) β γ (S1 ⊕ S2) E (F1 ⊕ F2) (G1 ⊕ G2) := fun pc =>
    Sum.elim
      (Sum.elim (fun i => if noL pc.1 then 0 else g (pc.1, Sum.inl (Sum.inl i)))
        (fun i => if noR pc.1 then 0 else g (pc.1, Sum.inl (Sum.inr i))))
      (fun y => g (pc.1, Sum.inr y)) pc.2
  refine ⟨c, eq_top_of_single _ ?_⟩
  have hL : ∀ f, extL (α2 := α2) f ∈ SpanC c := by
    apply map_mem_of_span extL (SpanC c) (g ∘ e1) hs1
    rintro (⟨s | e | s, i⟩ | ⟨s | f, j⟩ | ⟨s | f, k⟩)
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inl (Sum.inl s, i))) =
          gens c (Sum.inl (Sum.inl (Sum.inl s), Sum.inl i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen1, vvec, wvec, c, e1, p1, k1, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inl (Sum.inr (Sum.inl e), i))) =
          gens c (Sum.inl (Sum.inr e, Sum.inl i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen1, vvec, wvec, c, e1, p1, k1, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inl (Sum.inr (Sum.inr s), i))) =
          gens c (Sum.inl (Sum.inl (Sum.inr s), Sum.inl i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen1, vvec, wvec, c, e1, p1, k1, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inr (Sum.inl (Sum.inl s, j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inl (Sum.inl s), j))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen2, uvec, wvec, c, e1, p1, k1, pt2, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inr (Sum.inl (Sum.inr f, j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inr (Sum.inl f), j))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen2, uvec, wvec, c, e1, p1, k1, pt2, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inr (Sum.inr (Sum.inl s, k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inl (Sum.inl s), k))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen3, uvec, vvec, c, e1, p1, k1, pt3, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extL (α2 := α2) (gens (g ∘ e1) (Sum.inr (Sum.inr (Sum.inr f, k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inr (Sum.inl f), k))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extL, gens, gen3, uvec, vvec, c, e1, p1, k1, pt3, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  have hR : ∀ f, extR (α1 := α1) f ∈ SpanC c := by
    apply map_mem_of_span extR (SpanC c) (g ∘ e2) hs2
    rintro (⟨s | e | s, i⟩ | ⟨s | f, j⟩ | ⟨s | f, k⟩)
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inl (Sum.inl s, i))) =
          gens c (Sum.inl (Sum.inl (Sum.inr s), Sum.inr i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen1, vvec, wvec, c, e2, p2, k2, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inl (Sum.inr (Sum.inl e), i))) =
          gens c (Sum.inl (Sum.inr e, Sum.inr i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen1, vvec, wvec, c, e2, p2, k2, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inl (Sum.inr (Sum.inr s), i))) =
          gens c (Sum.inl (Sum.inl (Sum.inl s), Sum.inr i)) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen1, vvec, wvec, c, e2, p2, k2, pt1]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inr (Sum.inl (Sum.inl s, j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inl (Sum.inr s), j))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen2, uvec, wvec, c, e2, p2, k2, pt2, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inr (Sum.inl (Sum.inr f, j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inr (Sum.inr f), j))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen2, uvec, wvec, c, e2, p2, k2, pt2, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inr (Sum.inr (Sum.inl s, k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inl (Sum.inr s), k))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen3, uvec, vvec, c, e2, p2, k2, pt3, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : extR (α1 := α1) (gens (g ∘ e2) (Sum.inr (Sum.inr (Sum.inr f, k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inr (Sum.inr f), k))) := by
        funext ⟨a, b, l⟩; cases a <;> simp [extR, gens, gen3, uvec, vvec, c, e2, p2, k2, pt3, noL, noR]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  rintro ⟨a | a, t⟩
  · have : (Pi.single (Sum.inl a, t) 1 : (α1 ⊕ α2) × β × γ → ℂ) = extL (Pi.single (a, t) 1) := by
      funext ⟨x, t'⟩; cases x <;> simp [extL, Pi.single_apply]
    rw [this]; exact hL _
  · have : (Pi.single (Sum.inr a, t) 1 : (α1 ⊕ α2) × β × γ → ℂ) = extR (Pi.single (a, t) 1) := by
      funext ⟨x, t'⟩; cases x <;> simp [extR, Pi.single_apply]
    rw [this]; exact hR _

theorem Fills.splitA {a1 a2 b c s1 s2 x y1 y2 z1 z2 : ℕ}
    (h1 : Fills a1 b c s1 (x + s2) y1 z1) (h2 : Fills a2 b c s2 (x + s1) y2 z2) :
    Fills (a1 + a2) b c (s1 + s2) x (y1 + y2) (z1 + z2) := by
  have g1 : GenT (Fin a1) (Fin b) (Fin c) (Fin s1) (Fin x ⊕ Fin s2) (Fin y1) (Fin z1) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      finSumFinEquiv.symm (Equiv.refl _) (Equiv.refl _) h1).gen
  have g2 : GenT (Fin a2) (Fin b) (Fin c) (Fin s2) (Fin x ⊕ Fin s1) (Fin y2) (Fin z2) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      finSumFinEquiv.symm (Equiv.refl _) (Equiv.refl _) h2).gen
  exact FillsT.congr finSumFinEquiv (Equiv.refl _) (Equiv.refl _) finSumFinEquiv (Equiv.refl _)
    finSumFinEquiv finSumFinEquiv (splitT g1 g2)

theorem Fills.splitB {a b1 b2 c s1 s2 x1 x2 y z1 z2 : ℕ}
    (h1 : Fills a b1 c s1 x1 (y + s2) z1) (h2 : Fills a b2 c s2 x2 (y + s1) z2) :
    Fills a (b1 + b2) c (s1 + s2) (x1 + x2) y (z1 + z2) :=
  (Fills.splitA h1.swap12 h2.swap12).swap12

theorem Fills.splitC {a b c1 c2 s1 s2 x1 x2 y1 y2 z : ℕ}
    (h1 : Fills a b c1 s1 x1 y1 (z + s2)) (h2 : Fills a b c2 s2 x2 y2 (z + s1)) :
    Fills a b (c1 + c2) (s1 + s2) (x1 + x2) (y1 + y2) z :=
  (Fills.splitA h1.swap13 h2.swap13).swap13

section DiagSplit

abbrev DPt (Nss Nsr Nrs Nrr D1 D2 : Type) := Nss ⊕ Nsr ⊕ Nrs ⊕ Nrr ⊕ D1 ⊕ D2
private def qss {Nss Nsr Nrs Nrr D1 D2 : Type} (n : Nss) : DPt Nss Nsr Nrs Nrr D1 D2 := Sum.inl n
private def qsr {Nss Nsr Nrs Nrr D1 D2 : Type} (n : Nsr) : DPt Nss Nsr Nrs Nrr D1 D2 := Sum.inr (Sum.inl n)
private def qrs {Nss Nsr Nrs Nrr D1 D2 : Type} (n : Nrs) : DPt Nss Nsr Nrs Nrr D1 D2 := Sum.inr (Sum.inr (Sum.inl n))
private def qrr {Nss Nsr Nrs Nrr D1 D2 : Type} (n : Nrr) : DPt Nss Nsr Nrs Nrr D1 D2 := Sum.inr (Sum.inr (Sum.inr (Sum.inl n)))
private def qd1 {Nss Nsr Nrs Nrr D1 D2 : Type} (n : D1) : DPt Nss Nsr Nrs Nrr D1 D2 :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))
private def qd2 {Nss Nsr Nrs Nrr D1 D2 : Type} (n : D2) : DPt Nss Nsr Nrs Nrr D1 D2 :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr n))))

private def uS {Nss Nsr Nrs Nrr D1 D2 : Type} : DPt Nss Nsr Nrs Nrr D1 D2 → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true)))))
private def uR {Nss Nsr Nrs Nrr D1 D2 : Type} : DPt Nss Nsr Nrs Nrr D1 D2 → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (Sum.elim (fun _ => true)
    (Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (fun _ => true)))))
private def wS {Nss Nsr Nrs Nrr D1 D2 : Type} : DPt Nss Nsr Nrs Nrr D1 D2 → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (Sum.elim (fun _ => true)
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false)))))
private def wR {Nss Nsr Nrs Nrr D1 D2 : Type} : DPt Nss Nsr Nrs Nrr D1 D2 → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (fun _ => true)))))

private def dmask {αs αr β γs γr Nss Nsr Nrs Nrr D1 D2 : Type}
    (g : Conf (αs ⊕ αr) β (γs ⊕ γr) (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty) :
    Conf (αs ⊕ αr) β (γs ⊕ γr) (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty := fun pc =>
  Sum.elim
    (fun q => Sum.elim
      (Sum.elim (fun i => if uS q then g (Sum.inl q, Sum.inl (Sum.inl i)) else 0)
        (fun i => if uR q then g (Sum.inl q, Sum.inl (Sum.inr i)) else 0))
      (Sum.elim (fun j => g (Sum.inl q, Sum.inr (Sum.inl j)))
        (Sum.elim (fun k => if wS q then g (Sum.inl q, Sum.inr (Sum.inr (Sum.inl k))) else 0)
          (fun k => if wR q then g (Sum.inl q, Sum.inr (Sum.inr (Sum.inr k))) else 0))) pc.2)
    (fun _ => 0) pc.1

private lemma diagT {αs αr β γs γr Nss Nsr Nrs Nrr D1 D2 : Type}
    [Fintype αs] [Fintype αr] [Fintype β] [Fintype γs] [Fintype γr]
    [DecidableEq αs] [DecidableEq αr] [DecidableEq β] [DecidableEq γs] [DecidableEq γr]
    (hss : GenT αs β γs Nss Nrs Empty Nsr)
    (hsr : GenT αs β γr (Nsr ⊕ D2) (Nrr ⊕ D1) Empty Nss)
    (hrs : GenT αr β γs (Nrs ⊕ D1) Nss Empty (Nrr ⊕ D2))
    (hrr : GenT αr β γr Nrr (Nsr ⊕ D2) Empty (Nrs ⊕ D1)) :
    FillsT (αs ⊕ αr) β (γs ⊕ γr) (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty := by
  obtain ⟨Pss, hPss, fss⟩ := hss
  obtain ⟨Psr, hPsr, fsr⟩ := hsr
  obtain ⟨Prs, hPrs, frs⟩ := hrs
  obtain ⟨Prr, hPrr, frr⟩ := hrr
  let pss : Pt Nss Nrs Empty Nsr → Pt (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty :=
    Sum.elim (fun n => Sum.inl (qss n)) (Sum.elim (fun n => Sum.inl (qrs n))
      (Sum.elim (fun e => e.elim) (fun n => Sum.inl (qsr n))))
  let psr : Pt (Nsr ⊕ D2) (Nrr ⊕ D1) Empty Nss → Pt (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty :=
    Sum.elim (Sum.elim (fun n => Sum.inl (qsr n)) (fun d => Sum.inl (qd2 d)))
      (Sum.elim (Sum.elim (fun n => Sum.inl (qrr n)) (fun d => Sum.inl (qd1 d)))
        (Sum.elim (fun e => e.elim) (fun n => Sum.inl (qss n))))
  let prs : Pt (Nrs ⊕ D1) Nss Empty (Nrr ⊕ D2) → Pt (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty :=
    Sum.elim (Sum.elim (fun n => Sum.inl (qrs n)) (fun d => Sum.inl (qd1 d)))
      (Sum.elim (fun n => Sum.inl (qss n))
        (Sum.elim (fun e => e.elim) (Sum.elim (fun n => Sum.inl (qrr n)) (fun d => Sum.inl (qd2 d)))))
  let prr : Pt Nrr (Nsr ⊕ D2) Empty (Nrs ⊕ D1) → Pt (DPt Nss Nsr Nrs Nrr D1 D2) Empty Empty Empty :=
    Sum.elim (fun n => Sum.inl (qrr n))
      (Sum.elim (Sum.elim (fun n => Sum.inl (qsr n)) (fun d => Sum.inl (qd2 d)))
        (Sum.elim (fun e => e.elim) (Sum.elim (fun n => Sum.inl (qrs n)) (fun d => Sum.inl (qd1 d)))))
  have pss_inj : Function.Injective pss := by
    rintro (n | n | e | n) (n' | n' | e' | n') h <;>
      first | exact e.elim | exact e'.elim | (simp [pss, qss, qsr, qrs] at h <;> simp [h])
  have psr_inj : Function.Injective psr := by
    rintro ((n | n) | (n | n) | e | n) ((n' | n') | (n' | n') | e' | n') h <;>
      first | exact e.elim | exact e'.elim | (simp [psr, qss, qsr, qrr, qd1, qd2] at h <;> simp [h])
  have prs_inj : Function.Injective prs := by
    rintro ((n | n) | n | e | (n | n)) ((n' | n') | n' | e' | (n' | n')) h <;>
      first | exact e.elim | exact e'.elim | (simp [prs, qss, qrs, qrr, qd1, qd2] at h <;> simp [h])
  have prr_inj : Function.Injective prr := by
    rintro (n | (n | n) | e | (n | n)) (n' | (n' | n') | e' | (n' | n')) h <;>
      first | exact e.elim | exact e'.elim | (simp [prr, qsr, qrs, qrr, qd1, qd2] at h <;> simp [h])
  let kss : Coord αs β γs → Coord (αs ⊕ αr) β (γs ⊕ γr) := Sum.map Sum.inl (Sum.map id Sum.inl)
  let ksr : Coord αs β γr → Coord (αs ⊕ αr) β (γs ⊕ γr) := Sum.map Sum.inl (Sum.map id Sum.inr)
  let krs : Coord αr β γs → Coord (αs ⊕ αr) β (γs ⊕ γr) := Sum.map Sum.inr (Sum.map id Sum.inl)
  let krr : Coord αr β γr → Coord (αs ⊕ αr) β (γs ⊕ γr) := Sum.map Sum.inr (Sum.map id Sum.inr)
  let ess := Prod.map pss kss
  let esr := Prod.map psr ksr
  let ers := Prod.map prs krs
  let err := Prod.map prr krr
  have hess : Function.Injective ess := pss_inj.prodMap (Sum.inl_injective.sumMap (Function.injective_id.sumMap Sum.inl_injective))
  have hesr : Function.Injective esr := psr_inj.prodMap (Sum.inl_injective.sumMap (Function.injective_id.sumMap Sum.inr_injective))
  have hers : Function.Injective ers := prs_inj.prodMap (Sum.inr_injective.sumMap (Function.injective_id.sumMap Sum.inl_injective))
  have herr : Function.Injective err := prr_inj.prodMap (Sum.inr_injective.sumMap (Function.injective_id.sumMap Sum.inr_injective))
  have hQ : (rename ess Pss * rename esr Psr) * (rename ers Prs * rename err Prr) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero ((map_ne_zero_iff _ (rename_injective ess hess)).mpr hPss)
        ((map_ne_zero_iff _ (rename_injective esr hesr)).mpr hPsr))
      (mul_ne_zero ((map_ne_zero_iff _ (rename_injective ers hers)).mpr hPrs)
        ((map_ne_zero_iff _ (rename_injective err herr)).mpr hPrr))
  obtain ⟨g, hg⟩ := exists_eval_ne_zero hQ
  rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hg
  have sss := fss (g ∘ ess) (left_ne_zero_of_mul (left_ne_zero_of_mul hg))
  have ssr := fsr (g ∘ esr) (right_ne_zero_of_mul (left_ne_zero_of_mul hg))
  have srs := frs (g ∘ ers) (left_ne_zero_of_mul (right_ne_zero_of_mul hg))
  have srr := frr (g ∘ err) (right_ne_zero_of_mul (right_ne_zero_of_mul hg))
  let c := dmask g
  let ιss : (αs × β × γs → ℂ) →ₗ[ℂ] ((αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) := extCL.comp extL
  let ιsr : (αs × β × γr → ℂ) →ₗ[ℂ] ((αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) := extCR.comp extL
  let ιrs : (αr × β × γs → ℂ) →ₗ[ℂ] ((αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) := extCL.comp extR
  let ιrr : (αr × β × γr → ℂ) →ₗ[ℂ] ((αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) := extCR.comp extR
  refine ⟨c, eq_top_of_single _ ?_⟩
  have Hrr : ∀ f, ιrr f ∈ SpanC c := by
    apply map_mem_of_span ιrr (SpanC c) (g ∘ err) srr
    rintro (⟨n | (n | d), i⟩ | ⟨n | e, j⟩ | ⟨n | (n | d), k⟩)
    · have : ιrr (gens (g ∘ err) (Sum.inl (Sum.inl n, i))) = gens c (Sum.inl (Sum.inl (qrr n), Sum.inr i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCR, pt1, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrr (gens (g ∘ err) (Sum.inl (Sum.inr (Sum.inl n), i))) = gens c (Sum.inl (Sum.inl (qsr n), Sum.inr i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCR, pt1, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrr (gens (g ∘ err) (Sum.inl (Sum.inr (Sum.inr d), i))) = gens c (Sum.inl (Sum.inl (qd2 d), Sum.inr i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCR, pt1, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrr (gens (g ∘ err) (Sum.inr (Sum.inl (Sum.inl n, j)))) = gens c (Sum.inr (Sum.inl (Sum.inl (qrr n), j))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extR, extCR, pt2, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · exact e.elim
    · have : ιrr (gens (g ∘ err) (Sum.inr (Sum.inr (Sum.inl n, k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qrr n), Sum.inr k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCR, pt3, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrr (gens (g ∘ err) (Sum.inr (Sum.inr (Sum.inr (Sum.inl n), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qrs n), Sum.inr k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCR, pt3, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrr (gens (g ∘ err) (Sum.inr (Sum.inr (Sum.inr (Sum.inr d), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qd1 d), Sum.inr k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCR, pt3, c, dmask, err, prr, krr, qsr, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  have Hss : ∀ f, ιss f ∈ SpanC c := by
    apply map_mem_of_span ιss (SpanC c) (g ∘ ess) sss
    rintro (⟨n | n, i⟩ | ⟨n | e, j⟩ | ⟨n | n, k⟩)
    · have : ιss (gens (g ∘ ess) (Sum.inl (Sum.inl n, i))) = gens c (Sum.inl (Sum.inl (qss n), Sum.inl i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCL, pt1, c, dmask, ess, pss, kss, qss, qsr, qrs, uS, uR, wS, wR, ιss]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιss (gens (g ∘ ess) (Sum.inl (Sum.inr n, i))) = gens c (Sum.inl (Sum.inl (qrs n), Sum.inl i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCL, pt1, c, dmask, ess, pss, kss, qss, qsr, qrs, uS, uR, wS, wR, ιss]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιss (gens (g ∘ ess) (Sum.inr (Sum.inl (Sum.inl n, j)))) = gens c (Sum.inr (Sum.inl (Sum.inl (qss n), j))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extL, extCL, pt2, c, dmask, ess, pss, kss, qss, qsr, qrs, uS, uR, wS, wR, ιss]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · exact e.elim
    · have : ιss (gens (g ∘ ess) (Sum.inr (Sum.inr (Sum.inl n, k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qss n), Sum.inl k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extCL, pt3, c, dmask, ess, pss, kss, qss, qsr, qrs, uS, uR, wS, wR, ιss]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιss (gens (g ∘ ess) (Sum.inr (Sum.inr (Sum.inr n, k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qsr n), Sum.inl k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extCL, pt3, c, dmask, ess, pss, kss, qss, qsr, qrs, uS, uR, wS, wR, ιss]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  have Hrs : ∀ f, ιrs f ∈ SpanC c := by
    apply map_mem_of_span ιrs (SpanC c) (g ∘ ers) srs
    rintro (⟨(n | d) | n, i⟩ | ⟨(n | d) | e, j⟩ | ⟨(n | d) | (n | d), k⟩)
    · have : ιrs (gens (g ∘ ers) (Sum.inl (Sum.inl (Sum.inl n), i))) = gens c (Sum.inl (Sum.inl (qrs n), Sum.inr i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCL, pt1, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inl (Sum.inl (Sum.inr d), i))) =
          gens c (Sum.inl (Sum.inl (qd1 d), Sum.inr i)) -
          ιrr (gen1 (fun j => g (Sum.inl (qd1 d), Sum.inr (Sum.inl j))) (fun k => g (Sum.inl (qd1 d), Sum.inr (Sum.inr (Sum.inr k)))) i) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCL, extCR, pt1, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs, ιrr]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hrr _)
    · have : ιrs (gens (g ∘ ers) (Sum.inl (Sum.inr n, i))) = gens c (Sum.inl (Sum.inl (qss n), Sum.inr i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extR, extCL, pt1, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inl (Sum.inl (Sum.inl n), j)))) = gens c (Sum.inr (Sum.inl (Sum.inl (qrs n), j))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extR, extCL, pt2, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inl (Sum.inl (Sum.inr d), j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inl (qd1 d), j))) -
          ιrr (gen2 (fun i => g (Sum.inl (qd1 d), Sum.inl (Sum.inr i))) (fun k => g (Sum.inl (qd1 d), Sum.inr (Sum.inr (Sum.inr k)))) j) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extR, extCL, extCR, pt2, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs, ιrr]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hrr _)
    · exact e.elim
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inr (Sum.inl (Sum.inl n), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qrs n), Sum.inl k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCL, pt3, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inr (Sum.inl (Sum.inr d), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qd1 d), Sum.inl k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCL, pt3, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inr (Sum.inr (Sum.inl n), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qrr n), Sum.inl k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extR, extCL, pt3, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιrs]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιrs (gens (g ∘ ers) (Sum.inr (Sum.inr (Sum.inr (Sum.inr d), k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inl (qd2 d), Sum.inl k))) -
          ιss (gen3 (fun i => g (Sum.inl (qd2 d), Sum.inl (Sum.inl i))) (fun j => g (Sum.inl (qd2 d), Sum.inr (Sum.inl j))) k) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extR, extCL, pt3, c, dmask, ers, prs, krs, qss, qrs, qrr, qd1, qd2, uS, uR, wS, wR, ιss, ιrs]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hss _)
  have Hsr : ∀ f, ιsr f ∈ SpanC c := by
    apply map_mem_of_span ιsr (SpanC c) (g ∘ esr) ssr
    rintro (⟨(n | d) | (n | d), i⟩ | ⟨(n | d) | e, j⟩ | ⟨(n | d) | n, k⟩)
    · have : ιsr (gens (g ∘ esr) (Sum.inl (Sum.inl (Sum.inl n), i))) = gens c (Sum.inl (Sum.inl (qsr n), Sum.inl i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCR, pt1, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιsr (gens (g ∘ esr) (Sum.inl (Sum.inl (Sum.inr d), i))) = gens c (Sum.inl (Sum.inl (qd2 d), Sum.inl i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCR, pt1, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιsr (gens (g ∘ esr) (Sum.inl (Sum.inr (Sum.inl n), i))) = gens c (Sum.inl (Sum.inl (qrr n), Sum.inl i)) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCR, pt1, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιsr (gens (g ∘ esr) (Sum.inl (Sum.inr (Sum.inr d), i))) =
          gens c (Sum.inl (Sum.inl (qd1 d), Sum.inl i)) -
          ιss (gen1 (fun j => g (Sum.inl (qd1 d), Sum.inr (Sum.inl j))) (fun k => g (Sum.inl (qd1 d), Sum.inr (Sum.inr (Sum.inl k)))) i) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen1, vvec, wvec, extL, extCL, extCR, pt1, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιss, ιsr]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hss _)
    · have : ιsr (gens (g ∘ esr) (Sum.inr (Sum.inl (Sum.inl (Sum.inl n), j)))) = gens c (Sum.inr (Sum.inl (Sum.inl (qsr n), j))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extL, extCR, pt2, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιsr (gens (g ∘ esr) (Sum.inr (Sum.inl (Sum.inl (Sum.inr d), j)))) =
          gens c (Sum.inr (Sum.inl (Sum.inl (qd2 d), j))) -
          ιrr (gen2 (fun i => g (Sum.inl (qd2 d), Sum.inl (Sum.inr i))) (fun k => g (Sum.inl (qd2 d), Sum.inr (Sum.inr (Sum.inr k)))) j) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen2, uvec, wvec, extL, extR, extCR, pt2, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr, ιrr]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hrr _)
    · exact e.elim
    · have : ιsr (gens (g ∘ esr) (Sum.inr (Sum.inr (Sum.inl (Sum.inl n), k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qsr n), Sum.inr k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extCR, pt3, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
    · have : ιsr (gens (g ∘ esr) (Sum.inr (Sum.inr (Sum.inl (Sum.inr d), k)))) =
          gens c (Sum.inr (Sum.inr (Sum.inl (qd2 d), Sum.inr k))) -
          ιrr (gen3 (fun i => g (Sum.inl (qd2 d), Sum.inl (Sum.inr i))) (fun j => g (Sum.inl (qd2 d), Sum.inr (Sum.inl j))) k) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extR, extCR, pt3, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr, ιrr]
      rw [this]; exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Hrr _)
    · have : ιsr (gens (g ∘ esr) (Sum.inr (Sum.inr (Sum.inr n, k)))) = gens c (Sum.inr (Sum.inr (Sum.inl (qss n), Sum.inr k))) := by
        funext ⟨a, b, l⟩; rcases a with a | a <;> rcases l with l | l <;>
          simp [gens, gen3, uvec, vvec, extL, extCR, pt3, c, dmask, esr, psr, ksr, qss, qsr, qrr, qd1, qd2, uS, uR, wS, wR, ιsr]
      rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  rintro ⟨a | a, b, l | l⟩
  · have : (Pi.single (Sum.inl a, b, Sum.inl l) 1 : (αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) = ιss (Pi.single (a, b, l) 1) := by
      funext ⟨a', b', l'⟩; rcases a' with a' | a' <;> rcases l' with l' | l' <;> simp [ιss, extL, extCL, Pi.single_apply]
    rw [this]; exact Hss _
  · have : (Pi.single (Sum.inl a, b, Sum.inr l) 1 : (αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) = ιsr (Pi.single (a, b, l) 1) := by
      funext ⟨a', b', l'⟩; rcases a' with a' | a' <;> rcases l' with l' | l' <;> simp [ιsr, extL, extCR, Pi.single_apply]
    rw [this]; exact Hsr _
  · have : (Pi.single (Sum.inr a, b, Sum.inl l) 1 : (αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) = ιrs (Pi.single (a, b, l) 1) := by
      funext ⟨a', b', l'⟩; rcases a' with a' | a' <;> rcases l' with l' | l' <;> simp [ιrs, extR, extCL, Pi.single_apply]
    rw [this]; exact Hrs _
  · have : (Pi.single (Sum.inr a, b, Sum.inr l) 1 : (αs ⊕ αr) × β × (γs ⊕ γr) → ℂ) = ιrr (Pi.single (a, b, l) 1) := by
      funext ⟨a', b', l'⟩; rcases a' with a' | a' <;> rcases l' with l' | l' <;> simp [ιrr, extR, extCR, Pi.single_apply]
    rw [this]; exact Hrr _

theorem Fills.diag {as ar b cs cr nss nsr nrs nrr d1 d2 : ℕ}
    (hss : Fills as b cs nss nrs 0 nsr) (hsr : Fills as b cr (nsr + d2) (nrr + d1) 0 nss)
    (hrs : Fills ar b cs (nrs + d1) nss 0 (nrr + d2))
    (hrr : Fills ar b cr nrr (nsr + d2) 0 (nrs + d1)) :
    Fills (as + ar) b (cs + cr) (nss + (nsr + (nrs + (nrr + (d1 + d2))))) 0 0 0 := by
  have e0 : Fin 0 ≃ Empty := finZeroEquiv
  have gss : GenT (Fin as) (Fin b) (Fin cs) (Fin nss) (Fin nrs) Empty (Fin nsr) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) e0
      (Equiv.refl _) hss).gen
  have gsr : GenT (Fin as) (Fin b) (Fin cr) (Fin nsr ⊕ Fin d2) (Fin nrr ⊕ Fin d1) Empty (Fin nss) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) finSumFinEquiv.symm
      finSumFinEquiv.symm e0 (Equiv.refl _) hsr).gen
  have grs : GenT (Fin ar) (Fin b) (Fin cs) (Fin nrs ⊕ Fin d1) (Fin nss) Empty (Fin nrr ⊕ Fin d2) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) finSumFinEquiv.symm (Equiv.refl _)
      e0 finSumFinEquiv.symm hrs).gen
  have grr : GenT (Fin ar) (Fin b) (Fin cr) (Fin nrr) (Fin nsr ⊕ Fin d2) Empty (Fin nrs ⊕ Fin d1) :=
    (FillsT.congr (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) finSumFinEquiv.symm
      e0 finSumFinEquiv.symm hrr).gen
  have eP : DPt (Fin nss) (Fin nsr) (Fin nrs) (Fin nrr) (Fin d1) (Fin d2) ≃
      Fin (nss + (nsr + (nrs + (nrr + (d1 + d2))))) :=
    (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumCongr (Equiv.refl _)
          ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans
            finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv
  exact FillsT.congr finSumFinEquiv (Equiv.refl _) finSumFinEquiv eP e0.symm e0.symm e0.symm
    (diagT gss gsr grs grr)

end DiagSplit

section Atoms

private lemma eq_top_of_pivots {T K : Type} [Fintype T] [DecidableEq T] (N : Submodule ℂ (T → ℂ))
    (gv : K → T → ℂ) (hg : ∀ col, gv col ∈ N) (level : T → ℕ) (pivot : T → K)
    (diag : ∀ t, gv (pivot t) t = 1)
    (below : ∀ t u, u ≠ t → gv (pivot t) u ≠ 0 → level u < level t) : N = ⊤ := by
  apply eq_top_of_single
  intro t
  induction t using (measure level).wf.induction with
  | h t ih =>
    let c := gv (pivot t)
    have hc : c ∈ N := hg _
    have he := Finset.sum_erase_add Finset.univ
      (fun u => c u • (Pi.single u 1 : T → ℂ)) (Finset.mem_univ t)
    rw [← pi_eq_sum_univ', show c t = 1 from diag t, one_smul] at he
    rw [← he] at hc
    refine (N.add_mem_iff_right ?_).mp hc
    apply N.sum_mem
    intro u hu
    by_cases hz : c u = 0
    · simp [hz]
    · exact N.smul_mem _ (ih u (below t u (Finset.ne_of_mem_erase hu) hz))

private def actB {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (m : Pt S E F G × Coord α β γ → Bool) : Col α β γ S E F G → α × β × γ → Bool
  | Sum.inl (p, i) => fun t =>
      decide (t.1 = i) && m (pt1 p, Sum.inr (Sum.inl t.2.1)) && m (pt1 p, Sum.inr (Sum.inr t.2.2))
  | Sum.inr (Sum.inl (p, j)) => fun t =>
      decide (t.2.1 = j) && m (pt2 p, Sum.inl t.1) && m (pt2 p, Sum.inr (Sum.inr t.2.2))
  | Sum.inr (Sum.inr (p, k)) => fun t =>
      decide (t.2.2 = k) && m (pt3 p, Sum.inl t.1) && m (pt3 p, Sum.inr (Sum.inl t.2.1))

private lemma gens_bool {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (m : Pt S E F G × Coord α β γ → Bool) (col : Col α β γ S E F G) (t : α × β × γ) :
    gens (fun pc => if m pc then (1 : ℂ) else 0) col t = if actB m col t then 1 else 0 := by
  rcases col with ⟨p, i⟩ | ⟨p, j⟩ | ⟨p, k⟩ <;> simp only [gens, gen1, gen2, gen3, uvec, vvec, wvec, actB] <;> split_ifs <;> simp_all

private lemma fills_of_pivots {α β γ S E F G : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α] [Fintype β] [Fintype γ]
    (m : Pt S E F G × Coord α β γ → Bool) (level : α × β × γ → ℕ)
    (pivot : α × β × γ → Col α β γ S E F G)
    (h : ∀ t, actB m (pivot t) t = true ∧
      ∀ u, u ≠ t → actB m (pivot t) u = true → level u < level t) :
    FillsT α β γ S E F G := by
  refine ⟨fun pc => if m pc then 1 else 0,
    eq_top_of_pivots _ (gens _) (fun col => Submodule.subset_span ⟨col, rfl⟩) level pivot ?_ ?_⟩
  · intro t; rw [gens_bool, (h t).1]; rfl
  · intro t u hut hne
    rw [gens_bool] at hne
    refine (h t).2 u hut ?_
    by_contra hb; simp [hb] at hne

private def wMask : Pt (Fin 0) (Fin 3) (Fin 0) (Fin 3) × Coord (Fin 2) (Fin 3) (Fin 2) → Bool := fun pc =>
  Sum.elim (fun p : Fin 0 => p.elim0)
    (Sum.elim
      (fun l : Fin 3 => Sum.elim (fun _ => false)
        (Sum.elim (fun j : Fin 3 => ([7, 2, 6].getD l.val 0).testBit j.val)
          (fun k : Fin 2 => ([1, 3, 2].getD l.val 0).testBit k.val)))
      (Sum.elim (fun p : Fin 0 => p.elim0)
        (fun l : Fin 3 => Sum.elim (fun i : Fin 2 => ([2, 1, 3].getD l.val 0).testBit i.val)
          (Sum.elim (fun j : Fin 3 => ([5, 4, 1].getD l.val 0).testBit j.val)
            (fun _ => false)))))
    pc.1 pc.2

private def wCell (t : Fin 2 × Fin 3 × Fin 2) : ℕ := (t.1.val * 3 + t.2.1.val) * 2 + t.2.2.val
private def wLevel (t : Fin 2 × Fin 3 × Fin 2) : ℕ := [4, 11, 2, 1, 3, 0, 5, 10, 7, 8, 6, 9].getD (wCell t) 0
private def wPivot (t : Fin 2 × Fin 3 × Fin 2) :
    Col (Fin 2) (Fin 3) (Fin 2) (Fin 0) (Fin 3) (Fin 0) (Fin 3) :=
  let g := [0, 11, 2, 4, 8, 9, 10, 7, 1, 3, 6, 5].getD (wCell t) 0
  if g < 6 then Sum.inl (Sum.inr (Fin.ofNat 3 (g / 2)), Fin.ofNat 2 g)
  else Sum.inr (Sum.inr (Sum.inr (Fin.ofNat 3 ((g - 6) / 2)), Fin.ofNat 2 g))

theorem fills_W : Fills 2 3 2 0 3 0 3 :=
  fills_of_pivots wMask wLevel wPivot (by decide +kernel)

private def unitConf (a b s x y z : ℕ) :
    Conf (Fin a) (Fin b) (Fin 1) (Fin s) (Fin x) (Fin y) (Fin z) := fun pc =>
  Sum.elim
    (fun p : Fin s => Sum.elim (fun i : Fin a => if i.val = p.val then (1 : ℂ) else 0)
        (Sum.elim (fun j : Fin b => if j.val = p.val then (1 : ℂ) else 0) (fun _ => 1)))
    (Sum.elim
      (fun q : Fin x => Sum.elim (fun _ => 0)
        (Sum.elim (fun j : Fin b => if j.val = s + q.val then (1 : ℂ) else 0) (fun _ => 1)))
      (Sum.elim
        (fun q : Fin y => Sum.elim (fun i : Fin a => if i.val = s + q.val then (1 : ℂ) else 0)
          (Sum.elim (fun _ => 0) (fun _ => 1)))
        (fun q : Fin z => Sum.elim
          (fun i : Fin a => if i.val = s + y + q.val / (b - s - x) then (1 : ℂ) else 0)
          (Sum.elim (fun j : Fin b => if j.val = s + x + q.val % (b - s - x) then (1 : ℂ) else 0)
            (fun _ => 1)))))
    pc.1 pc.2

theorem Fills.unitC {a b s x y z : ℕ} (h : (a - s - y) * (b - s - x) ≤ z) :
    Fills a b 1 s x y z := by
  refine ⟨unitConf a b s x y z, eq_top_of_single _ ?_⟩
  rintro ⟨i, j, k⟩
  by_cases h1 : i.val < s
  · have : (Pi.single (i, j, k) 1 : Fin a × Fin b × Fin 1 → ℂ) =
        gens (unitConf a b s x y z) (Sum.inr (Sum.inl (Sum.inl ⟨i.val, h1⟩, j))) := by
      funext ⟨i', j', k'⟩; obtain rfl : k' = k := Subsingleton.elim _ _
      by_cases hi : i'.val = i.val <;> by_cases hj : j'.val = j.val <;>
        simp [gens, gen2, uvec, wvec, pt2, unitConf, Pi.single_apply, hi, hj, Fin.ext_iff]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  by_cases h2 : i.val < s + y
  · have hq : i.val - s < y := by omega
    have : (Pi.single (i, j, k) 1 : Fin a × Fin b × Fin 1 → ℂ) =
        gens (unitConf a b s x y z) (Sum.inr (Sum.inl (Sum.inr ⟨i.val - s, hq⟩, j))) := by
      funext ⟨i', j', k'⟩; obtain rfl : k' = k := Subsingleton.elim _ _
      have hs : s + (i.val - s) = i.val := by omega
      by_cases hi : i'.val = i.val <;> by_cases hj : j'.val = j.val <;>
        simp [gens, gen2, uvec, wvec, pt2, unitConf, Pi.single_apply, hi, hj, Fin.ext_iff, hs]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  by_cases h3 : j.val < s
  · have : (Pi.single (i, j, k) 1 : Fin a × Fin b × Fin 1 → ℂ) =
        gens (unitConf a b s x y z) (Sum.inl (Sum.inl ⟨j.val, h3⟩, i)) := by
      funext ⟨i', j', k'⟩; obtain rfl : k' = k := Subsingleton.elim _ _
      by_cases hi : i'.val = i.val <;> by_cases hj : j'.val = j.val <;>
        simp [gens, gen1, vvec, wvec, pt1, unitConf, Pi.single_apply, hi, hj, Fin.ext_iff]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  by_cases h4 : j.val < s + x
  · have hq : j.val - s < x := by omega
    have : (Pi.single (i, j, k) 1 : Fin a × Fin b × Fin 1 → ℂ) =
        gens (unitConf a b s x y z) (Sum.inl (Sum.inr ⟨j.val - s, hq⟩, i)) := by
      funext ⟨i', j', k'⟩; obtain rfl : k' = k := Subsingleton.elim _ _
      have hs : s + (j.val - s) = j.val := by omega
      by_cases hi : i'.val = i.val <;> by_cases hj : j'.val = j.val <;>
        simp [gens, gen1, vvec, wvec, pt1, unitConf, Pi.single_apply, hi, hj, Fin.ext_iff, hs]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  · have hw : 0 < b - s - x := by have := j.isLt; omega
    have hjw : j.val - s - x < b - s - x := by have := j.isLt; omega
    have hia : i.val - s - y < a - s - y := by have := i.isLt; omega
    have hq : (j.val - s - x) + (i.val - s - y) * (b - s - x) < z := by
      have h5 : (i.val - s - y + 1) * (b - s - x) ≤ (a - s - y) * (b - s - x) :=
        Nat.mul_le_mul_right _ hia
      have h6 : (i.val - s - y + 1) * (b - s - x) =
          (i.val - s - y) * (b - s - x) + (b - s - x) := by ring
      omega
    have hdiv : ((j.val - s - x) + (i.val - s - y) * (b - s - x)) / (b - s - x) = i.val - s - y := by
      rw [Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hjw, Nat.zero_add]
    have hmod : ((j.val - s - x) + (i.val - s - y) * (b - s - x)) % (b - s - x) = j.val - s - x := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjw]
    have : (Pi.single (i, j, k) 1 : Fin a × Fin b × Fin 1 → ℂ) =
        gens (unitConf a b s x y z) (Sum.inr (Sum.inr (Sum.inr
          ⟨(j.val - s - x) + (i.val - s - y) * (b - s - x), hq⟩, k))) := by
      funext ⟨i', j', k'⟩; obtain rfl : k' = k := Subsingleton.elim _ _
      have hsi : s + y + (i.val - s - y) = i.val := by omega
      have hsj : s + x + (j.val - s - x) = j.val := by omega
      by_cases hi : i'.val = i.val <;> by_cases hj : j'.val = j.val <;>
        simp [gens, gen3, uvec, vvec, pt3, unitConf, Pi.single_apply, hi, hj, Fin.ext_iff, hdiv, hmod, hsi, hsj]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩

theorem Fills.unitB {a c s x y z : ℕ} (h : (a - s - z) * (c - s - x) ≤ y) :
    Fills a 1 c s x y z :=
  (Fills.unitC (a := a) (b := c) (s := s) (x := x) (y := z) (z := y) h).swap23

theorem Fills.unitA {b c s x y z : ℕ} (h : (c - s - y) * (b - s - z) ≤ x) :
    Fills 1 b c s x y z :=
  (Fills.unitC (a := c) (b := b) (s := s) (x := z) (y := y) (z := x) h).swap13

theorem Fills.zeroA {b c s x y z : ℕ} : Fills 0 b c s x y z :=
  ⟨fun _ => 0, eq_top_of_single _ fun t => t.1.elim0⟩

theorem Fills.peelB {a bp b c s xp x y zp z : ℕ} (hp : Fills a bp c 0 xp (y + s) zp)
    (hb : Fills a b c s x y z) (k : ℕ) :
    Fills a (k * bp + b) c s (k * xp + x) y (k * zp + z) := by
  induction k with
  | zero => exact hb.cast rfl (by simp) rfl rfl (by simp) rfl (by simp)
  | succ k ih =>
    exact (Fills.splitB hp (ih.cast rfl rfl rfl rfl rfl (Nat.add_zero y).symm rfl)).cast
      rfl (by ring) rfl (by simp) (by ring) rfl (by ring)

theorem Fills.peelA {ap a b c s x yp y zp z : ℕ} (hp : Fills ap b c 0 (x + s) yp zp)
    (hb : Fills a b c s x y z) (k : ℕ) :
    Fills (k * ap + a) b c s x (k * yp + y) (k * zp + z) := by
  induction k with
  | zero => exact hb.cast (by simp) rfl rfl rfl rfl (by simp) (by simp)
  | succ k ih =>
    exact (Fills.splitA hp (ih.cast rfl rfl rfl rfl (Nat.add_zero x).symm rfl rfl)).cast
      (by ring) rfl rfl (by simp) rfl (by ring) (by ring)

theorem Fills.repA {ap b c σ xb zp : ℕ} (hblock : Fills ap b c σ xb 0 zp) :
    ∀ k x : ℕ, x + k * σ = xb + σ → Fills (k * ap) b c (k * σ) x 0 (k * zp) := by
  intro k
  induction k with
  | zero => intro x _; exact Fills.zeroA.cast (by simp) rfl rfl rfl rfl rfl rfl
  | succ k ih =>
    intro x hx
    have h1 : Fills ap b c σ (x + k * σ) 0 zp :=
      hblock.cast rfl rfl rfl rfl (by rw [Nat.add_mul, Nat.one_mul] at hx; omega) rfl rfl
    have h2 := ih (x + σ) (by rw [Nat.add_mul, Nat.one_mul] at hx; omega)
    exact (Fills.splitA h1 h2).cast (by ring) rfl rfl (by ring) rfl rfl (by ring)

theorem Fills.repC {a b cp σ xp zb : ℕ} (hblock : Fills a b cp σ xp 0 zb) (k z : ℕ)
    (hz : z + k * σ = zb + σ) : Fills a b (k * cp) (k * σ) (k * xp) 0 z :=
  (Fills.repA hblock.swap13 k z hz).swap13

end Atoms

section DerEngine

inductive Der : Type
  | U : Der
  | W : Der
  | P : ℕ → ℕ → ℕ → ℕ → ℕ → Der → Der → Der

def checkUnit (a b c s x y z : ℕ) : Bool :=
  (c == 1 && decide ((a - s - y) * (b - s - x) ≤ z)) ||
  (b == 1 && decide ((a - s - z) * (c - s - x) ≤ y)) ||
  (a == 1 && decide ((c - s - y) * (b - s - z) ≤ x))

def checkW (a b c x y z : ℕ) : Bool :=
  (a == 2 && b == 3 && c == 2 && decide (3 ≤ x) && decide (3 ≤ z)) ||
  (a == 3 && b == 2 && c == 2 && decide (3 ≤ y) && decide (3 ≤ z)) ||
  (a == 2 && b == 2 && c == 3 && decide (3 ≤ x) && decide (3 ≤ y))

def check : Der → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | Der.U, a, b, c, s, x, y, z => checkUnit a b c s x y z
  | Der.W, a, b, c, _, x, y, z => checkW a b c x y z
  | Der.P ax k s1 l1 l2 d1 d2, a, b, c, s, x, y, z =>
    if ax = 0 then
      decide (k ≤ a) && decide (s1 ≤ s) && decide (l1 ≤ y) && decide (l2 ≤ z) &&
        check d1 k b c s1 (x + (s - s1)) l1 l2 &&
        check d2 (a - k) b c (s - s1) (x + s1) (y - l1) (z - l2)
    else if ax = 1 then
      decide (k ≤ b) && decide (s1 ≤ s) && decide (l1 ≤ x) && decide (l2 ≤ z) &&
        check d1 a k c s1 l1 (y + (s - s1)) l2 &&
        check d2 a (b - k) c (s - s1) (x - l1) (y + s1) (z - l2)
    else
      decide (k ≤ c) && decide (s1 ≤ s) && decide (l1 ≤ x) && decide (l2 ≤ y) &&
        check d1 a b k s1 l1 l2 (z + (s - s1)) &&
        check d2 a b (c - k) (s - s1) (x - l1) (y - l2) (z + s1)

theorem check_sound : ∀ (d : Der) (a b c s x y z : ℕ),
    check d a b c s x y z = true → Fills a b c s x y z := by
  intro d
  induction d with
  | U =>
    intro a b c s x y z h
    simp only [check, checkUnit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩
    · exact Fills.unitC h
    · exact Fills.unitB h
    · exact Fills.unitA h
  | W =>
    intro a b c s x y z h
    simp only [check, checkW, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hx⟩, hz⟩ | ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hy⟩, hz⟩) |
      ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hx⟩, hy⟩
    · exact fills_W.mono (Nat.zero_le _) hx (Nat.zero_le _) hz
    · exact fills_W.swap12.mono (Nat.zero_le _) (Nat.zero_le _) hy hz
    · exact fills_W.swap23.mono (Nat.zero_le _) hx hy (Nat.zero_le _)
  | P ax k s1 l1 l2 d1 d2 ih1 ih2 =>
    intro a b c s x y z h
    simp only [check] at h
    split_ifs at h with h0 h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hk, hs⟩, hl1⟩, hl2⟩, hc1⟩, hc2⟩ := h
      exact (Fills.splitA (ih1 _ _ _ _ _ _ _ hc1) (ih2 _ _ _ _ _ _ _ hc2)).cast
        (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hk, hs⟩, hl1⟩, hl2⟩, hc1⟩, hc2⟩ := h
      exact (Fills.splitB (ih1 _ _ _ _ _ _ _ hc1) (ih2 _ _ _ _ _ _ _ hc2)).cast
        rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hk, hs⟩, hl1⟩, hl2⟩, hc1⟩, hc2⟩ := h
      exact (Fills.splitC (ih1 _ _ _ _ _ _ _ hc1) (ih2 _ _ _ _ _ _ _ hc2)).cast
        rfl rfl (by omega) (by omega) (by omega) (by omega) rfl

end DerEngine

theorem fills_iff_spans {a b c r : ℕ} : Fills a b c r 0 0 0 ↔ Spans a b c r := by
  constructor
  · rintro ⟨conf, hconf⟩
    refine ⟨fun t => uvec conf (Sum.inl t), fun t => vvec conf (Sum.inl t),
      fun t => wvec conf (Sum.inl t), ?_⟩
    intro T
    let f : Fin a × Fin b × Fin c → ℂ := fun z => T z.1 z.2.1 z.2.2
    have hf : f ∈ SpanC conf := by rw [hconf]; trivial
    obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
    refine ⟨fun t i => coeff (Sum.inl (Sum.inl t, i)),
      fun t j => coeff (Sum.inr (Sum.inl (Sum.inl t, j))),
      fun t k => coeff (Sum.inr (Sum.inr (Sum.inl t, k))), ?_⟩
    intro i j k
    have hval := congrFun hcoeff (i, j, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f] at hval
    rw [← hval, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : (∑ p : Fin r ⊕ Fin 0, ∑ i' : Fin a, coeff (Sum.inl (p, i')) *
        gens conf (Sum.inl (p, i')) (i, j, k)) =
        ∑ t : Fin r, coeff (Sum.inl (Sum.inl t, i)) *
          (vvec conf (Sum.inl t) j * wvec conf (Sum.inl t) k) := by
      rw [Fintype.sum_sum_type]
      simp [gens, gen1, pt1, mul_ite, Finset.sum_ite_eq]
    have h2 : (∑ p : Fin r ⊕ Fin 0, ∑ j' : Fin b, coeff (Sum.inr (Sum.inl (p, j'))) *
        gens conf (Sum.inr (Sum.inl (p, j'))) (i, j, k)) =
        ∑ t : Fin r, uvec conf (Sum.inl t) i *
          (coeff (Sum.inr (Sum.inl (Sum.inl t, j))) * wvec conf (Sum.inl t) k) := by
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_empty, add_zero, gens, gen2, pt2, Sum.elim_inl, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl; intro t _; ring
    have h3 : (∑ p : Fin r ⊕ Fin 0, ∑ k' : Fin c, coeff (Sum.inr (Sum.inr (p, k'))) *
        gens conf (Sum.inr (Sum.inr (p, k'))) (i, j, k)) =
        ∑ t : Fin r, uvec conf (Sum.inl t) i *
          (vvec conf (Sum.inl t) j * coeff (Sum.inr (Sum.inr (Sum.inl t, k)))) := by
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_empty, add_zero, gens, gen3, pt3, Sum.elim_inl, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _; ring
  · rintro ⟨x, y, z, hspan⟩
    let conf : Conf (Fin a) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) (Fin 0) := fun pc =>
      match pc.1, pc.2 with
      | Sum.inl t, Sum.inl i => x t i
      | Sum.inl t, Sum.inr (Sum.inl j) => y t j
      | Sum.inl t, Sum.inr (Sum.inr k) => z t k
      | Sum.inr _, _ => 0
    refine ⟨conf, ?_⟩
    rw [eq_top_iff]
    intro f _
    obtain ⟨u, v, w, huvw⟩ := hspan (fun i j k => f (i, j, k))
    have hf : f = ∑ t : Fin r,
        ((∑ i : Fin a, u t i • gens conf (Sum.inl (Sum.inl t, i))) +
         (∑ j : Fin b, v t j • gens conf (Sum.inr (Sum.inl (Sum.inl t, j)))) +
         (∑ k : Fin c, w t k • gens conf (Sum.inr (Sum.inr (Sum.inl t, k))))) := by
      funext ⟨i, j, k⟩
      rw [huvw i j k]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        gens, gen1, gen2, gen3, uvec, vvec, wvec, pt1, pt2, pt3, conf,
        Sum.elim_inl, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl; intro t _; ring
    rw [hf]
    refine Submodule.sum_mem _ fun t _ => Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end FillsEngine

def predicted (n : ℕ) : ℕ := n ^ 3 ⌈/⌉ (3 * n - 2)

private theorem c7_1 : Fills 7 7 3 8 0 0 11 :=
  check_sound (Der.P 1 3 3 0 5 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 3 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.W))) (Der.P 0 3 2 1 3 (Der.P 1 2 1 2 1 (Der.P 2 1 0 1 1 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 2 1 1 (Der.P 0 2 1 2 0 (Der.P 2 1 0 1 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem c7_2 : Fills 7 7 4 11 0 0 8 :=
  check_sound (Der.P 1 3 5 0 3 (Der.P 0 3 2 3 1 (Der.P 2 2 1 2 1 (Der.P 1 1 0 1 1 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 2 1 1 (Der.P 0 2 1 0 2 (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 3 (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 3 2 2 (Der.P 2 2 2 2 0 (Der.P 1 2 1 1 2 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 2 2 0 (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem c7_3 : Fills 7 7 7 19 0 0 0 :=
  (Fills.splitC (z := 0) (c7_1.cast rfl rfl rfl rfl rfl rfl (by omega)) (c7_2.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem c8_4 : Fills 8 4 4 6 0 6 6 :=
  check_sound (Der.P 0 4 3 3 3 (Der.P 2 2 2 2 0 (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 2 2 0 (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem c8_5 : Fills 8 4 4 6 0 6 6 :=
  check_sound (Der.P 0 4 3 3 3 (Der.P 2 2 2 2 0 (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 2 2 0 (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem c8_6 : Fills 8 8 4 12 0 0 12 :=
  (Fills.splitB (y := 0) (c8_4.cast rfl rfl rfl rfl rfl (by omega) rfl) (c8_5.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem c8_7 : Fills 8 4 4 6 0 6 6 :=
  check_sound (Der.P 0 4 3 3 3 (Der.P 2 2 2 2 0 (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 2 2 0 (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem c8_8 : Fills 8 4 4 6 0 6 6 :=
  check_sound (Der.P 0 4 3 3 3 (Der.P 2 2 2 2 0 (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 2 2 0 (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem c8_9 : Fills 8 8 4 12 0 0 12 :=
  (Fills.splitB (y := 0) (c8_7.cast rfl rfl rfl rfl rfl (by omega) rfl) (c8_8.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem c8_10 : Fills 8 8 8 24 0 0 0 :=
  (Fills.splitC (z := 0) (c8_6.cast rfl rfl rfl rfl rfl rfl (by omega)) (c8_9.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl

section families

/-- Bars of cross section nine by nine carrying twenty-seven tangent points. -/
theorem bar_all (hB9 : Fills 9 9 9 27 2 0 4) (hB10 : Fills 9 10 9 27 5 0 7)
    (hB11 : Fills 9 11 9 27 8 0 10) (hZP : Fills 9 3 9 0 9 27 9) (m : ℕ) :
    Fills 9 (m + 9) 9 27 (3 * m + 2) 0 (3 * m + 4) := by
  have hp : Fills 9 3 9 0 9 (0 + 27) 9 := hZP
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ m = 3 * k + r :=
    ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 3).symm⟩
  interval_cases r
  · exact (Fills.peelB hp hB9 k).cast rfl (by omega) rfl rfl (by omega) rfl (by omega)
  · exact (Fills.peelB hp hB10 k).cast rfl (by omega) rfl rfl (by omega) rfl (by omega)
  · exact (Fills.peelB hp hB11 k).cast rfl (by omega) rfl rfl (by omega) rfl (by omega)

/-- The cube of side `9 * (k + 1) + rem`: both the first and the third side are cut into a
block of size `rem` and a block of size `9 * (k + 1)`, with `k + 1` straddling points of
each kind. The four cells are then cut into slabs, bars and finitely many kinds of cells. -/
theorem cube_uniform (hbar : ∀ m, Fills 9 (m + 9) 9 27 (3 * m + 2) 0 (3 * m + 4))
    (hZ29 : Fills 9 9 9 0 27 29 25) (rem sr t : ℕ) (ht : t + 1 = 3 * rem)
    (hSpHead : Fills 9 (rem + 9) 9 29 (3 * rem) 0 (3 * rem))
    (hSRBase : Fills rem (rem + 9) 9 (3 * rem) 30 0 sr)
    (hSRPlate : Fills rem 9 9 0 27 (3 * rem) (3 * rem))
    (hZCss : Fills rem 9 rem 0 t sr t)
    (hQSS : Fills rem (rem + 9) rem sr t 0 t) (k : ℕ) :
    Fills (9 * k + 9 + rem) (9 * k + 9 + rem) (9 * k + 9 + rem)
      (27 * (k + 1) * (k + 1) + 6 * (k + 1) * rem + 2 * (k + 1) + sr) 0 0 0 := by
  have hSp : Fills 9 (9 * k + 9 + rem) 9 29 (3 * rem + k * 27) 0 (k * 25 + 3 * rem) :=
    (Fills.peelB (hZ29.cast rfl rfl rfl rfl rfl (Nat.zero_add 29).symm rfl) hSpHead k).cast
      rfl (by omega) rfl rfl (by ring) rfl rfl
  have hBar : Fills 9 (9 * k + 9 + rem) 9 27 (27 * k + 3 * rem + 2) 0 (27 * k + 3 * rem + 4) :=
    (hbar (9 * k + rem)).cast rfl (by omega) rfl rfl (by ring) rfl (by ring)
  have hReg : Fills (k * 9) (9 * k + 9 + rem) 9 (k * 27) (3 * rem + 29) 0
      (k * (27 * k + 3 * rem + 4)) :=
    Fills.repA hBar k (3 * rem + 29) (by ring)
  have hSlab : Fills (9 * (k + 1)) (9 * k + 9 + rem) 9 (27 * (k + 1) + 2) (3 * rem) 0
      (27 * k * k + 29 * k + 3 * k * rem + 3 * rem) :=
    (Fills.splitA hSp hReg).cast (by ring) rfl rfl (by ring) rfl rfl (by ring)
  have hrr : Fills (9 * (k + 1)) (9 * k + 9 + rem) (9 * (k + 1)) ((k + 1) * (27 * (k + 1) + 2))
      (3 * (k + 1) * rem) 0 (3 * (k + 1) * rem) :=
    (Fills.repC hSlab (k + 1) (3 * (k + 1) * rem) (by ring)).cast
      rfl rfl (by ring) rfl (by ring) rfl rfl
  have hSR : Fills rem (9 * k + 9 + rem) 9 (3 * rem) (27 * k + 30) 0 (k * (3 * rem) + sr) :=
    (Fills.peelB (hSRPlate.cast rfl rfl rfl rfl rfl (Nat.zero_add _).symm rfl) hSRBase k).cast
      rfl (by omega) rfl rfl (by ring) rfl rfl
  have hsr : Fills rem (9 * k + 9 + rem) (9 * (k + 1)) (3 * (k + 1) * rem)
      ((k + 1) * (27 * k + 30)) 0 sr :=
    (Fills.repC hSR (k + 1) sr (by ring)).cast rfl rfl (by ring) (by ring) rfl rfl rfl
  have hss : Fills rem (9 * k + 9 + rem) rem sr ((k + 1) * t) 0 ((k + 1) * t) :=
    (Fills.peelB (hZCss.cast rfl rfl rfl rfl rfl (Nat.zero_add sr).symm rfl) hQSS k).cast
      rfl (by omega) rfl rfl (by ring) rfl (by ring)
  have h2 : (k + 1) * t + (k + 1) = 3 * (k + 1) * rem := by
    rw [show 3 * (k + 1) * rem = (k + 1) * (3 * rem) by ring, ← ht]
    ring
  have h3 : (k + 1) * (27 * (k + 1) + 2) + (k + 1) = (k + 1) * (27 * k + 30) := by ring
  have key := Fills.diag (as := rem) (ar := 9 * (k + 1)) (b := 9 * k + 9 + rem) (cs := rem)
    (cr := 9 * (k + 1)) (nss := sr) (nsr := (k + 1) * t) (nrs := (k + 1) * t)
    (nrr := (k + 1) * (27 * (k + 1) + 2)) (d1 := k + 1) (d2 := k + 1) hss
    (hsr.cast rfl rfl rfl h2.symm h3.symm rfl rfl)
    (hsr.swap13.cast rfl rfl rfl h2.symm rfl rfl h3.symm)
    (hrr.cast rfl rfl rfl rfl h2.symm rfl h2.symm)
  refine key.cast (by omega) rfl (by omega) ?_ rfl rfl rfl
  have h4 : (k + 1) * (27 * (k + 1) + 2) = 27 * (k + 1) * (k + 1) + 2 * (k + 1) := by ring
  have h5 : 6 * (k + 1) * rem = 2 * (3 * (k + 1) * rem) := by ring
  omega

/-- Cubes of side congruent to one modulo nine: slabs of thickness nine and one slab of
thickness ten, each cut by peeling off two bars at a time. -/
theorem cube_one (hbar : ∀ m, Fills 9 (m + 9) 9 27 (3 * m + 2) 0 (3 * m + 4))
    (hS9 : Fills 10 10 9 32 0 0 4) (hZB : Fills 10 9 9 0 27 32 28)
    (hP9 : Fills 9 9 9 0 27 27 27) (hA10 : Fills 9 10 10 30 6 0 4)
    (hZ10 : Fills 10 9 10 0 30 36 28) (hP10 : Fills 9 9 10 0 30 30 27)
    (hC10 : Fills 10 10 10 36 0 0 0) (j : ℕ) :
    Fills (9 * j + 19) (9 * j + 19) (9 * j + 19)
      (27 * (j + 1) * (j + 1) + 62 * (j + 1) + 36) 0 0 0 := by
  have zeroBar : ∀ i, Fills (9 * i + 10) 9 9 0 27 (27 * i + 32) (27 * i + 28) := fun i =>
    (Fills.peelA (hP9.cast rfl rfl rfl rfl (Nat.add_zero 27).symm rfl rfl) hZB i).cast
      (by omega) rfl rfl rfl rfl (by omega) (by omega)
  have slab9 : ∀ i, Fills (9 * i + 10) (9 * i + 10) 9 (27 * i + 32) 0 0
      (27 * i * i + 35 * i + 4) := by
    intro i
    induction i with
    | zero => exact hS9
    | succ i ih =>
      have hB : Fills 9 (9 * i + 19) 9 27 (0 + (27 * i + 32)) 0 (27 * i + 34) :=
        (hbar (9 * i + 10)).cast rfl rfl rfl rfl (by omega) rfl (by omega)
      have hR : Fills (9 * i + 10) (9 * i + 19) 9 (27 * i + 32) (0 + 27) 0
          (27 * i + 28 + (27 * i * i + 35 * i + 4)) :=
        (Fills.splitB ((zeroBar i).cast rfl rfl rfl rfl rfl (Nat.zero_add _).symm rfl)
          (ih.cast rfl rfl rfl rfl rfl (Nat.zero_add 0).symm rfl)).cast
          rfl (by omega) rfl (by omega) (by omega) rfl rfl
      exact (Fills.splitA hB hR).cast (by omega) (by omega) rfl (by omega) rfl rfl (by ring)
  have aBar : ∀ i, Fills 9 (9 * i + 10) 10 30 (30 * i + 6) 0 (27 * i + 4) := fun i =>
    (Fills.peelB (hP10.cast rfl rfl rfl rfl rfl (Nat.zero_add 30).symm rfl) hA10 i).cast
      rfl (by omega) rfl rfl (by omega) rfl (by omega)
  have zBar : ∀ i, Fills (9 * i + 10) 9 10 0 30 (30 * i + 36) (27 * i + 28) := fun i =>
    (Fills.peelA (hP10.cast rfl rfl rfl rfl (Nat.add_zero 30).symm rfl rfl) hZ10 i).cast
      (by omega) rfl rfl rfl rfl (by omega) (by omega)
  have slab10 : ∀ i, Fills (9 * i + 10) (9 * i + 10) 10 (30 * i + 36) 0 0
      (27 * i * i + 32 * i) := by
    intro i
    induction i with
    | zero => exact hC10
    | succ i ih =>
      have hA : Fills 9 (9 * i + 19) 10 30 (0 + (30 * i + 36)) 0 (27 * i + 31) :=
        (aBar (i + 1)).cast rfl (by omega) rfl rfl (by omega) rfl (by omega)
      have hR : Fills (9 * i + 10) (9 * i + 19) 10 (30 * i + 36) (0 + 30) 0
          (27 * i + 28 + (27 * i * i + 32 * i)) :=
        (Fills.splitB ((zBar i).cast rfl rfl rfl rfl rfl (Nat.zero_add _).symm rfl)
          (ih.cast rfl rfl rfl rfl rfl (Nat.zero_add 0).symm rfl)).cast
          rfl (by omega) rfl (by omega) (by omega) rfl rfl
      exact (Fills.splitA hA hR).cast (by omega) (by omega) rfl (by omega) rfl rfl (by ring)
  have hstack : Fills (9 * j + 19) (9 * j + 19) ((j + 1) * 9) ((j + 1) * (27 * (j + 1) + 32))
      ((j + 1) * 0) 0 (0 + (30 * (j + 1) + 36)) :=
    Fills.repC ((slab9 (j + 1)).cast (by omega) (by omega) rfl rfl rfl rfl rfl) (j + 1) _
      (by ring)
  have hbase : Fills (9 * j + 19) (9 * j + 19) 10 (30 * (j + 1) + 36) 0 0
      (0 + (j + 1) * (27 * (j + 1) + 32)) :=
    (slab10 (j + 1)).cast (by omega) (by omega) rfl rfl rfl rfl (by ring)
  exact (Fills.splitC hstack hbase).cast rfl rfl (by omega) (by ring) (by simp) rfl rfl

end families





section cells

open Der

def dBar9 : Der :=
  P 0 4 13 0 0 (P 2 3 3 9 0 (P 1 3 1 1 6 (P 2 2 0 1 2 (P 1 2 0 1 4 (P 0 2 0 1 2 (P 2 1 0 0 1 U U)
  (P 2 1 0 0 1 U U)) U) U) (P 1 3 0 6 1 (P 0 3 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) (P 0 2 1
  1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) (P 2 2 0 3 0 W U)))) (P 1 3 3 3 1 (P 2 3 1
  1 5 (P 1 2 1 1 1 (P 0 3 1 3 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) U) (P 0 2 1 1
  1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U)
  U) U))) (P 1 3 3 3 1 (P 2 3 1 1 5 (P 1 2 1 1 1 (P 0 3 1 3 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0
  1 U U) U) U) U) U) (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) (P 2 2 1 1 1
  (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U))) (P 2 2 1 0 3 (P 0 2 0 2 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U)
  U) (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U)) (P 2 2 1 0 3 (P 0 2 0 2 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U)
  U) (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U)) (P 0 3 1 0 3 (P 0 2 0 0 3 W U) U)))))) (P 2 3 3 9 0 (P 1 3
  1 3 5 (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 0 3
  0 W U)) (P 1 3 1 3 5 (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U)
  U) (P 2 2 0 3 0 W U)) (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U)
  U) U) (P 2 2 0 3 0 W U)))) (P 1 3 4 3 1 (P 2 3 1 3 3 (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1
  2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U)) (P 0 3 3 2
  0 (P 1 2 2 0 0 (P 0 2 2 1 0 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P
  2 1 0 1 0 U U) U) U))) (P 2 3 3 0 4 (P 0 3 3 1 6 (P 1 2 1 0 2 (P 2 2 0 0 3 W U) (P 1 2 1 0 2 (P
  2 2 0 0 3 W U) (P 2 2 0 0 3 W U))) (P 1 3 0 3 1 (P 1 2 0 3 0 W U) (P 1 2 0 0 2 (P 2 2 0 0 2 (P 2
  1 0 0 1 U U) U) U))) (P 1 3 1 3 4 (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0
  1 U U) U) U) U) (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U)) (P 0 3 3 0 2 (P 2 2 2 0 0 (P
  0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 0 3 0 W U))))))

theorem cBar9 : Fills 9 9 9 27 2 0 4 :=
  check_sound dBar9 _ _ _ _ _ _ _ (by decide +kernel)

def dBar10 : Der :=
  P 1 3 9 1 1 (P 2 3 3 0 7 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 3 0 4 2 (P 0 2 0 2
  2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P
  1 1 0 0 1 U U) U) U) U))) (P 0 3 3 4 0 (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0
  1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U)) (P 0 3
  0 5 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1
  1 0 0 1 U U) U) U) U)) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) (P 2 2 1 1
  1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) (P 0 2 0 0 3 W U)))))) (P 2 2 3 4 0 (P 0 3 1
  0 7 (P 1 3 0 3 3 (P 0 2 0 0 3 W U) (P 1 2 0 2 2 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) (P 0 2 1 0 1
  (P 0 1 0 0 1 U U) U))) (P 1 3 1 2 6 (P 0 3 0 1 3 (P 0 2 0 0 3 W U) (P 0 2 0 0 3 W U)) (P 0 3 0 1
  4 (P 1 2 0 2 2 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U)) (P 1 2 0 2 2
  (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U))))) (P 0 3 5 3 3 (P 2 3 2 3
  2 (P 1 3 0 2 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 1 2 1 1 1 (P
  2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) (P 2 2 0 0 3 W U))) (P 1 3 2 2 2 (P 2 2 1 1 1 (P
  1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U)
  U)) (P 1 3 1 5 1 (P 0 2 1 1 1 (P 2 3 1 3 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U)
  U) U))) (P 2 3 4 1 4 (P 1 3 3 0 3 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 2 0 0 (P
  0 2 2 1 0 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U)) (P 0 3 0 3 6 (P 1 3 0 2 4 (P 1 2 0 2 2 (P 2 2
  0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) U) (P 1 3 0 1 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U)
  U))) (P 1 3 2 2 5 (P 0 3 1 5 1 (P 1 2 1 1 1 (P 2 3 1 1 3 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0
  U U) U) U) U) U) (P 2 3 0 3 1 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) U)) (P 0 3 1 3 3 (P 2 3 1 5 1 (P
  0 2 1 1 1 (P 1 3 1 3 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U) U) U) (P 2 2 1 3 0
  (P 1 2 0 2 2 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U)) (P 1 3 1 0 3
  (P 1 2 0 0 3 W U) U)))))))

theorem cBar10 : Fills 9 10 9 27 5 0 7 :=
  check_sound dBar10 _ _ _ _ _ _ _ (by decide +kernel)

def dBar11 : Der :=
  P 1 3 9 1 1 (P 2 3 3 0 7 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 3 0 4 2 (P 0 2 0 2
  2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P
  1 1 0 0 1 U U) U) U) U))) (P 0 3 3 4 0 (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0
  1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U)) (P 0 3
  0 5 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1
  1 0 0 1 U U) U) U) U)) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) (P 2 2 1 1
  1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) (P 0 2 0 0 3 W U)))))) (P 2 3 5 4 3 (P 0 3 2
  0 9 (P 1 3 0 3 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) (P 1 3 0 3 4
  (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) (P 2 2 1 1 0 (P 0 2 1 0 1 (P 0
  1 0 0 1 U U) U) U))) (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P
  2 2 0 3 0 W U) U)) (P 0 3 1 3 2 (P 1 3 0 3 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0
  U U) U) U) U) (P 0 2 0 3 0 W U)) (P 1 3 0 3 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1
  0 U U) U) U) U) (P 2 2 1 1 0 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U))))) (P 0 3 4 3 4 (P 1 3 0 5 3
  (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0
  1 U U) U) U) U)) (P 2 3 1 3 3 (P 1 3 0 2 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U
  U) U) U) U) (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U)) (P 1 3 3 2 0 (P 0 2 2 0 0 (P 1 2
  2 1 0 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U) (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U)
  U)))) (P 1 3 3 3 4 (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 2
  2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U)) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0
  1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U)
  U))) (P 2 3 3 2 3 (P 0 3 1 0 8 (P 1 3 0 2 6 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) (P 2 2 1 1 0 (P 0
  2 1 0 1 (P 0 1 0 0 1 U U) U) U)) (P 1 3 0 3 1 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 2 1 0 (P
  2 2 1 0 1 (P 2 1 0 0 1 U U) U) U))) (P 0 3 1 0 8 (P 1 3 0 2 6 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U)
  (P 2 2 1 1 0 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U)) (P 1 3 0 3 1 (P 0 2 0 3 1 (P 1 2 0 3 0 W U)
  U) (P 0 2 2 1 0 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)))))))

theorem cBar11 : Fills 9 11 9 27 8 0 10 :=
  check_sound dBar11 _ _ _ _ _ _ _ (by decide +kernel)

def dZP99 : Der :=
  P 0 3 0 9 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0
  3 W U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U))) (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3
  0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U)) (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0
  W U) U) (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2
  0 3 1 (P 1 2 0 3 0 W U) U))))

theorem cZP99 : Fills 9 3 9 0 9 27 9 :=
  check_sound dZP99 _ _ _ _ _ _ _ (by decide +kernel)

def dZ29 : Der :=
  P 0 3 0 10 8 (P 1 3 0 8 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 0 3 3 (P 2 2 0 3
  1 (P 0 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U))) (P 2
  3 0 7 3 (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P
  2 1 0 0 1 U U) U) U) U)) (P 1 3 0 7 2 (P 2 3 0 4 3 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1
  0 0 1 U U) U) U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U)) (P 2 3 0
  3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U)
  U) U) U))))) (P 1 3 0 10 5 (P 2 3 0 3 7 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0
  2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U)) (P 0 3 0 7 2 (P 2 3 0 3 4 (P 0 2 0 2 2
  (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2
  1 0 0 1 U U) U) U) U)) (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1
  (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U)))) (P 2 3 0 6 6 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3
  (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U))) (P 2 3 0 6 6 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P
  2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U)
  U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U))) (P 1 3 0 2 7 (P 0 3 0 3 4 (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0
  2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U)
  U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P
  2 1 0 1 0 U U) U) U) U))))))

theorem cZ29 : Fills 9 9 9 0 27 29 25 :=
  check_sound dZ29 _ _ _ _ _ _ _ (by decide +kernel)

def dSpHead2 : Der :=
  P 1 3 3 6 6 (P 0 3 0 9 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 3 0 3 3 (P 2 2 0 1
  3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U))) (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3
  1 (P 1 2 0 3 0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U)) (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1
  (P 1 2 0 3 0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U) (P 1 2 2 0 0 (P 0 2 2 1 0 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U))))) (P 1 4 13 0 0 (P 0 3
  3 9 0 (P 2 3 1 6 1 (P 0 2 0 1 2 (P 2 2 0 4 1 (P 1 2 0 2 1 (P 0 1 0 0 1 U U) (P 0 1 0 0 1 U U))
  U) U) (P 2 3 0 1 6 (P 1 3 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) (P 1 2 1 1 1 (P 0 2 1 1 1
  (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 0 3 0 W U)))) (P 2 3 3 1 3 (P 0 3 1 1 5 (P 2 2 1 1 1
  (P 1 3 1 1 3 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) U) U) (P 1 2 1 1 1 (P 0 2 1 1 1
  (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U))) (P 2 3
  3 1 3 (P 0 3 1 1 5 (P 2 2 1 1 1 (P 1 3 1 1 3 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U)
  U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 1 1 1 (P 2 2 1 0 1
  (P 2 1 0 0 1 U U) U) U))) (P 0 2 1 0 3 (P 1 2 0 2 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) (P 2 2 1 1
  0 (P 2 1 0 1 0 U U) U)) (P 0 2 1 0 3 (P 1 2 0 2 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) (P 2 2 1 1 0
  (P 2 1 0 1 0 U U) U)) (P 1 3 1 3 0 (P 1 2 0 3 0 W U) U)))))) (P 0 3 3 9 0 (P 2 3 1 6 1 (P 0 2 0
  1 2 (P 2 2 0 4 1 (P 1 2 0 2 1 (P 0 1 0 0 1 U U) (P 0 1 0 0 1 U U)) U) U) (P 2 3 0 1 6 (P 1 3 0 1
  2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U)
  U) U) (P 0 2 0 3 0 W U)))) (P 2 3 3 1 3 (P 0 3 1 1 5 (P 2 2 1 1 1 (P 1 3 1 1 3 (P 1 2 1 1 1 (P 0
  2 1 0 1 (P 0 1 0 0 1 U U) U) U) U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U)
  U) U) (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U))) (P 2 3 3 1 3 (P 0 3 1 1 5 (P 2 2 1 1 1
  (P 1 3 1 1 3 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) U) U) (P 1 2 1 1 1 (P 0 2 1 1 1
  (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U))) (P 0 2
  1 0 3 (P 1 2 0 2 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U)) (P 0 2 1
  0 3 (P 1 2 0 2 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U)) (P 1 3 1 3
  0 (P 1 2 0 3 0 W U) U)))))))

theorem cSpHead2 : Fills 9 11 9 29 6 0 6 :=
  check_sound dSpHead2 _ _ _ _ _ _ _ (by decide +kernel)

def dSRBase2 : Der :=
  P 1 3 2 9 0 (P 2 3 1 3 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) (P 2 3 0 3 2 (P 2 2 0
  1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U))) (P
  2 3 1 7 1 (P 1 3 0 3 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) (P 1 3 1 3 1 (P 1 2 1 1
  1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U))) (P 1 3 1 6 1 (P 2 3 0
  3 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U
  U) U) U)) (P 2 3 1 4 1 (P 1 3 1 3 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) (P 2 2 0 1
  1 (P 2 1 0 1 0 U U) U)) (P 1 3 1 3 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) (P 2 2 0
  1 1 (P 2 1 0 1 0 U U) U)))))

theorem cSRBase2 : Fills 2 11 9 6 30 0 2 :=
  check_sound dSRBase2 _ _ _ _ _ _ _ (by decide +kernel)

def dSRPlate2 : Der :=
  P 1 3 0 9 2 (P 2 3 0 3 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) (P 2 3 0 3 2 (P 2 2 0
  1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U))) (P
  2 3 0 6 2 (P 1 3 0 3 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) (P 1 2 0 1 2 (P 2 2 0 1
  1 (P 2 1 0 1 0 U U) U) U)) (P 2 3 0 6 2 (P 1 3 0 3 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U)
  U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U)) (P 1 3 0 3 2 (P 1 2 0 1 2 (P 2 2 0 1 1
  (P 2 1 0 1 0 U U) U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U))))

theorem cSRPlate2 : Fills 2 9 9 0 27 6 6 :=
  check_sound dSRPlate2 _ _ _ _ _ _ _ (by decide +kernel)

def dZCss2 : Der :=
  P 1 3 0 2 2 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) (P 1 3 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) (P
  1 2 0 1 1 (P 1 1 0 0 1 U U) U))

theorem cZCss2 : Fills 2 9 2 0 5 2 5 :=
  check_sound dZCss2 _ _ _ _ _ _ _ (by decide +kernel)

def dQSS2 : Der :=
  P 1 3 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) (P 1 3 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) (P
  1 3 1 2 1 (P 1 2 1 1 1 (P 1 1 0 0 1 U U) U) (P 1 1 0 0 1 U U)))

theorem cQSS2 : Fills 2 11 2 2 5 0 5 :=
  check_sound dQSS2 _ _ _ _ _ _ _ (by decide +kernel)

def dSpHead3 : Der :=
  P 1 3 7 3 2 (P 0 3 3 7 0 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 3 0 2 4 (P 2 2 0 2
  2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P
  1 1 0 1 0 U U) U) U) U))) (P 2 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1
  1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U)) (P 0 3 0 5 3 (P 2 3 0 3 3 (P 2 2 0 1 3
  (P 1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U)) (P 2 3 0
  2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0
  (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U))))) (P 1 3 7 2 3 (P 2 3 3 0 7 (P 0 3 0 3 3 (P 0 2 0 3 1
  (P 1 2 0 3 0 W U) U) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U)
  U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0 3 3
  (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U)
  U)) (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2
  0 1 1 (P 1 1 0 1 0 U U) U) U) U)) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1
  0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))))) (P 2 3 6 1
  3 (P 0 3 3 0 4 (P 1 3 0 2 4 (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P
  0 2 2 0 0 (P 1 2 2 1 0 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U)) (P 0 3 0 3 5 (P 1 3 0 3 3 (P 1 2
  0 1 3 (P 2 2 0 0 3 W U) U) (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U)) (P
  1 3 0 2 4 (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 0 2 2 0 0 (P 1 2
  2 1 0 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U)))) (P 0 3 3 4 3 (P 1 3 0 5 3 (P 2 3 0 3 3 (P 2 2 0
  3 1 (P 0 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U)) (P 2
  3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 1 2 2 0 0 (P 2 2 2
  0 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U))) (P 1 2 1 3 3 (P 2 3 0 2 6 (P 0 3 0 3 2 (P 0 2 0 1
  2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U)) (P 0 3
  0 3 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U
  U) U) U))) (P 2 2 2 1 2 (P 0 2 1 0 3 (P 1 2 0 1 2 (P 2 1 0 1 0 U U) (P 2 1 0 1 0 U U)) (P 0 2 0
  1 3 (P 1 2 0 1 2 (P 2 1 0 1 0 U U) (P 0 1 0 0 1 U U)) (P 1 3 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U
  U) U) U))) (P 0 2 1 2 2 (P 2 2 0 3 1 (P 1 2 0 2 1 (P 0 1 0 0 1 U U) (P 2 1 0 1 0 U U)) (P 1 3 1
  1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U)) (P 2 2 0 3 2 (P 0 2 0 1 3 (P 1 2 0 1 2 (P 2 1 0 1 0 U
  U) (P 0 1 0 0 1 U U)) (P 1 2 0 1 2 (P 2 1 0 1 0 U U) (P 0 1 0 0 1 U U))) (P 1 3 1 0 4 (P 0 2 0 2
  2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U)) U))))))))

theorem cSpHead3 : Fills 9 12 9 29 9 0 9 :=
  check_sound dSpHead3 _ _ _ _ _ _ _ (by decide +kernel)

def dSRBase3 : Der :=
  P 1 3 3 8 0 (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2
  3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2
  1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U))) (P 2 3 3 7 0 (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3
  0 W U) U) (P 1 3 0 4 2 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 2 2
  2 0 0 (P 1 2 2 0 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) U))) (P 1 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0
  3 1 (P 0 2 0 0 3 W U) U) (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U)) (P 2 3 0 5 3 (P 1 3 0 3 3 (P 1 2 0 3
  1 (P 0 2 0 3 0 W U) U) (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U)) (P 1 3
  0 4 2 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 2 2 2 0 0 (P 1 2 2 0
  1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) U)))))

theorem cSRBase3 : Fills 3 12 9 9 30 0 4 :=
  check_sound dSRBase3 _ _ _ _ _ _ _ (by decide +kernel)

def dSRPlate3 : Der :=
  P 1 3 0 9 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0
  3 W U) U) (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U))) (P 2 3 0 6 3 (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3
  0 W U) U) (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U)) (P 2 3 0 6 3 (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3 0
  W U) U) (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U)) (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U) (P 1 2
  0 3 1 (P 0 2 0 3 0 W U) U))))

theorem cSRPlate3 : Fills 3 9 9 0 27 9 9 :=
  check_sound dSRPlate3 _ _ _ _ _ _ _ (by decide +kernel)

def dZCss3 : Der :=
  P 1 3 0 3 3 (P 1 2 0 2 2 (P 0 2 0 3 1 (P 2 2 0 1 2 (P 1 1 0 1 0 U U) U) U) U) (P 1 3 0 2 3 (P 2
  2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0
  1 1 (P 2 1 0 1 0 U U) U) U) U))

theorem cZCss3 : Fills 3 9 3 0 8 4 8 :=
  check_sound dZCss3 _ _ _ _ _ _ _ (by decide +kernel)

def dQSS3 : Der :=
  P 1 3 1 2 2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 3 1 2 2 (P 1
  2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 3 1 2 2 (P 1 2 1 1 1 (P 0 2 1
  1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1
  U U) U) U) U)))

theorem cQSS3 : Fills 3 12 3 4 8 0 8 :=
  check_sound dQSS3 _ _ _ _ _ _ _ (by decide +kernel)

def dSpHead4 : Der :=
  P 1 3 7 2 3 (P 2 3 3 0 7 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 3 0 4 2 (P 0 2 0 2
  2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P
  1 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1
  1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)) (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3 1
  (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U)) (P 0 3 0
  4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1
  (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))))) (P 1 3 7 3 2 (P 0 3 3 7 0 (P 2 3 0 3 3 (P 2 2 0 1 3
  (P 1 2 0 0 3 W U) U) (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U)
  U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U))) (P 2 3 1 2 6 (P 0 3 0 3 3
  (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)
  U)) (P 0 3 0 5 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2
  0 1 1 (P 1 1 0 0 1 U U) U) U) U)) (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0
  1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U))))) (P 0 3 5 5
  2 (P 2 3 2 4 2 (P 1 3 0 2 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P
  1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1
  0 U U) U) U))) (P 1 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 0 3 1 (P 0 2 0
  0 3 W U) U)) (P 2 3 1 5 1 (P 0 2 1 1 1 (P 1 3 1 3 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U)
  U) U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) (P 2 2 1 1 1 (P 0 2 1
  1 0 (P 0 1 0 1 0 U U) U) U))))) (P 2 3 4 4 2 (P 1 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0
  W U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U)) (P 0 3 0 3 3 (P 1 3 0
  3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) U) (P 1 3 3 0 2 (P 2 2 2 0 0 (P 1 2 2 0 1 (P 0 2 1 0 1 (P
  0 1 0 0 1 U U) U) U) U) U))) (P 1 3 4 3 2 (P 0 3 1 5 2 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W
  U) U) (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U)) (P 2 3 0 2 4 (P 2 2 0 2
  2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P
  1 1 0 1 0 U U) U) U) U))) (P 2 2 1 1 4 (P 0 3 0 2 5 (P 1 3 0 2 3 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0
  1 0 0 1 U U) U) U) U) (P 1 3 1 0 3 (P 1 2 0 0 3 W U) U)) (P 0 2 1 2 2 (P 2 2 0 3 1 (P 1 2 0 2 1
  (P 0 1 0 0 1 U U) (P 2 1 0 1 0 U U)) (P 1 3 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U)) (P 2 2 0
  2 3 (P 1 2 0 1 3 (P 0 2 0 1 2 (P 2 1 0 0 1 U U) (P 1 1 0 0 1 U U)) (P 0 2 0 1 2 (P 2 1 0 0 1 U
  U) (P 1 1 0 0 1 U U))) (P 0 2 0 1 3 (P 1 2 0 1 2 (P 2 1 0 1 0 U U) (P 0 1 0 0 1 U U)) (P 1 2 0 1
  2 (P 2 1 0 1 0 U U) (P 0 1 0 0 1 U U))))))))))

theorem cSpHead4 : Fills 9 13 9 29 12 0 12 :=
  check_sound dSpHead4 _ _ _ _ _ _ _ (by decide +kernel)

def dSRBase4 : Der :=
  P 1 3 3 6 2 (P 2 3 1 2 3 (P 0 3 1 3 2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U)
  U) U) U) U) (P 2 3 1 2 3 (P 0 3 1 3 2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U)
  U) U) U) U) (P 0 3 1 3 2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) U)))
  (P 1 3 2 8 2 (P 2 3 0 3 4 (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U)
  U) U) U) U) (P 2 3 1 1 5 (P 1 2 1 1 1 (P 0 3 1 3 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U)
  U) U) U) U) (P 0 3 0 1 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) U))) (P 2 3 3 5 1 (P 1 3 2 2 2 (P 0 2
  1 1 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U
  U) U) U)) (P 1 3 1 1 5 (P 2 2 1 1 1 (P 0 3 1 1 3 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U)
  U) U) U) U)) (P 1 3 2 5 2 (P 2 3 1 1 5 (P 1 2 1 1 1 (P 0 3 1 3 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2
  1 0 0 1 U U) U) U) U) U) (P 0 3 0 1 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) U)) (P 2 3 1 3 3 (P 1 3
  1 1 5 (P 2 2 1 1 1 (P 0 3 1 1 3 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U) U) U) (P 1
  3 1 1 5 (P 2 2 1 1 1 (P 0 3 1 1 3 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U) U) U)))))

theorem cSRBase4 : Fills 4 13 9 12 30 0 7 :=
  check_sound dSRBase4 _ _ _ _ _ _ _ (by decide +kernel)

def dSRPlate4 : Der :=
  P 1 3 0 9 4 (P 2 3 0 3 4 (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U)
  U) U) U) U) (P 2 3 0 3 4 (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U)
  U) U) U) U) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) U)))
  (P 2 3 0 6 4 (P 1 3 0 3 4 (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U)
  U) U) U) U) (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) U))
  (P 2 3 0 6 4 (P 1 3 0 3 4 (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U)
  U) U) U) U) (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) U))
  (P 1 3 0 3 4 (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) U)
  (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) U))))

theorem cSRPlate4 : Fills 4 9 9 0 27 12 12 :=
  check_sound dSRPlate4 _ _ _ _ _ _ _ (by decide +kernel)

def dZCss4 : Der :=
  P 1 3 0 4 4 (P 0 3 0 5 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) U) U) (P 1 3 0 3 4 (P 2
  3 0 3 4 (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) U) U) (P
  0 3 0 4 3 (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) U) U))

theorem cZCss4 : Fills 4 9 4 0 11 7 11 :=
  check_sound dZCss4 _ _ _ _ _ _ _ (by decide +kernel)

def dQSS4 : Der :=
  P 1 3 2 3 3 (P 0 3 1 4 2 (P 2 3 1 2 3 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U)
  U) U) U) U) U) (P 1 3 2 2 2 (P 0 3 1 5 1 (P 1 2 1 1 1 (P 2 3 1 1 3 (P 2 2 1 1 1 (P 0 2 1 1 0 (P
  0 1 0 1 0 U U) U) U) U) U) U) (P 1 3 1 3 3 (P 0 3 1 4 2 (P 2 3 1 3 2 (P 0 2 1 1 1 (P 2 2 1 1 1
  (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U) U) U) (P 1 2 1 1 2 (P 2 2 0 1 3 (P 0 2 0 2 1 (P 1 1 0 0
  1 U U) (P 2 1 0 0 1 U U)) (P 0 2 0 2 1 (P 1 1 0 0 1 U U) (P 1 1 0 0 1 U U))) (P 0 2 0 3 1 (P 2 2
  0 1 2 (P 1 1 0 1 0 U U) (P 0 1 0 1 0 U U)) (P 2 2 0 1 2 (P 1 1 0 1 0 U U) (P 1 1 0 1 0 U U))))))

theorem cQSS4 : Fills 4 13 4 7 11 0 11 :=
  check_sound dQSS4 _ _ _ _ _ _ _ (by decide +kernel)

def dSpHead5 : Der :=
  P 1 3 6 4 3 (P 0 3 2 8 1 (P 2 3 1 3 2 (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U)
  U) U) U) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0
  (P 0 1 0 1 0 U U) U) U) U))) (P 2 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2
  1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U)) (P 0 3 0 5 3 (P 2 3 0 3 3 (P 2 2 0 1
  3 (P 1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U)) (P 2 3
  0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1
  0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U))))) (P 1 3 6 3 4 (P 2 3 2 1 8 (P 0 3 1 2 3 (P 2 2 1 1
  1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0
  3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U)
  U) U) U)) (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 2 2 0 1 2
  (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U)) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P
  2 1 0 1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))))) (P
  2 3 6 3 3 (P 0 3 2 0 9 (P 1 3 0 3 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U)
  U) U) (P 1 3 0 3 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) (P 2 2 1 1
  0 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U))) (P 1 3 3 0 4 (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P
  1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) (P 1 2 2 0 0 (P 0 2 2 1 0 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U)
  U) U)) (P 0 3 0 3 4 (P 1 3 0 4 2 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U)
  U) (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U)) (P 1 3 0 3 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P
  2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 0 2 0 3 0 W U))))) (P 0 3 4 3 4 (P 1 3 0 5 3 (P 2 3 0 3
  3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U)
  U) U)) (P 2 3 1 3 3 (P 1 3 0 2 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U)
  U) (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U)) (P 1 3 3 2 0 (P 0 2 2 0 0 (P 1 2 2 1 0 (P
  2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U) (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U)))) (P 1 2
  1 3 3 (P 2 3 0 2 6 (P 0 3 0 3 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 0 1 2
  (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U)) (P 0 3 0 3 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U)
  U) U) (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U))) (P 1 2 1 3 3 (P 2 3 0 2 6 (P 0 3 0 3 2
  (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U)
  U)) (P 0 3 0 3 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 1 1 1 (P 2 2 1 0 1 (P
  2 1 0 0 1 U U) U) U))) (P 2 2 2 1 2 (P 0 2 1 0 3 (P 1 2 0 1 2 (P 2 1 0 1 0 U U) (P 2 1 0 1 0 U
  U)) (P 0 2 0 1 3 (P 1 2 0 1 2 (P 2 1 0 1 0 U U) (P 0 1 0 0 1 U U)) (P 1 3 1 1 1 (P 1 2 1 0 1 (P
  1 1 0 0 1 U U) U) U))) (P 0 2 1 2 2 (P 2 2 0 3 1 (P 1 2 0 2 1 (P 0 1 0 0 1 U U) (P 2 1 0 1 0 U
  U)) (P 1 3 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U)) (P 2 2 0 3 2 (P 0 2 0 1 3 (P 1 2 0 1 2 (P
  2 1 0 1 0 U U) (P 0 1 0 0 1 U U)) (P 1 2 0 1 2 (P 2 1 0 1 0 U U) (P 0 1 0 0 1 U U))) (P 1 3 1 0
  4 (P 0 2 0 2 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U)) U)))))))))

theorem cSpHead5 : Fills 9 14 9 29 15 0 15 :=
  check_sound dSpHead5 _ _ _ _ _ _ _ (by decide +kernel)

def dSRBase5 : Der :=
  P 1 3 3 9 1 (P 2 3 1 3 4 (P 0 3 0 3 2 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U)
  U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U)) (P 2 3 1 3 4 (P 0 3 0 3 2 (P 1 2 0 2
  2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U
  U) U) U)) (P 0 3 0 3 2 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2
  1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U)))) (P 1 3 3 9 1 (P 2 3 1 3 4 (P 0 3 0 3 2 (P 1 2 0 2
  2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U
  U) U) U)) (P 2 3 1 3 4 (P 0 3 0 3 2 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U)
  U) U) (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U)) (P 0 3 0 3 2 (P 1 2 0 2 2 (P 0 2 0 1 2
  (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U)))) (P
  2 3 3 4 2 (P 1 3 1 3 3 (P 0 3 0 3 2 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U)
  U) U) (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U)) (P 1 3 1 0 8 (P 0 3 0 2 6 (P 2 2 0 1 1
  (P 2 1 0 1 0 U U) U) (P 2 2 1 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U)) (P 0 3 1 3 1 (P 0 2 1 1
  1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U)))) (P 1 3 3 3 3 (P 2 3
  1 3 2 (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 0 3
  0 W U)) (P 0 3 0 4 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 1 2 1
  0 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U))) (P 2 2 1 2 2 (P 1 3 0 1 8 (P 0 3 0 1 6 (P 2 1 0 0 1 U
  U) (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U)) (P 0 3 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) (P 0 1 0 0
  1 U U))) (P 1 3 2 1 5 (P 0 3 2 3 2 (P 2 2 1 1 1 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U)
  U) (P 1 2 0 0 3 W U)) (P 2 3 0 3 1 (P 2 2 0 3 0 W U) U)) (P 0 3 0 5 2 (P 2 3 0 2 3 (P 2 2 0 2 1
  (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 2 3 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U)))))))

theorem cSRBase5 : Fills 5 14 9 15 30 0 10 :=
  check_sound dSRBase5 _ _ _ _ _ _ _ (by decide +kernel)

def dSRPlate5 : Der :=
  P 1 3 0 9 5 (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 0 1 2 (P 1 2 0 1
  1 (P 1 1 0 1 0 U U) U) U)) (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 0
  1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U)) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2
  0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U)))) (P 2 3 0 6 5 (P 1 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 1
  3 (P 2 2 0 3 0 W U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U)) (P 0 3 0 3 3 (P 0 2 0
  1 3 (P 2 2 0 3 0 W U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U))) (P 2 3 0 6 5 (P 1 3
  0 3 5 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U)
  U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U
  U) U) U))) (P 1 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 0 1 2 (P 2 2 0 1 1
  (P 2 1 0 1 0 U U) U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 0 1 2 (P 2 2 0 1
  1 (P 2 1 0 1 0 U U) U) U)))))

theorem cSRPlate5 : Fills 5 9 9 0 27 15 15 :=
  check_sound dSRPlate5 _ _ _ _ _ _ _ (by decide +kernel)

def dZCss5 : Der :=
  P 1 3 0 5 5 (P 0 3 0 6 3 (P 2 3 0 3 4 (P 1 2 0 2 2 (P 2 2 0 1 3 (P 0 2 0 2 1 (P 1 1 0 0 1 U U)
  U) U) U) (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U)) (P 2 3 0 3 2 (P 2 2 0 1 2 (P 1 2 0 1
  1 (P 1 1 0 1 0 U U) U) U) (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U))) (P 1 3 0 4 5 (P 2 3 0 3 5 (P 0 3 0
  3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U)) (P 0 3
  0 3 3 (P 1 2 0 0 3 W U) (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U))) (P 0 3 0 5 3 (P 2 3 0 3 3 (P 2 2 0 1
  3 (P 1 2 0 0 3 W U) U) (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U)) (P 2 3 0 3 3 (P 1 2 0
  3 0 W U) (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U))))

theorem cZCss5 : Fills 5 9 5 0 14 10 14 :=
  check_sound dZCss5 _ _ _ _ _ _ _ (by decide +kernel)

def dQSS5 : Der :=
  P 1 3 2 3 3 (P 0 3 1 5 2 (P 2 3 1 2 3 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U)
  U) U) U) (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U)) (P 2 3 1 3 1 (P 2 2 1 1 1 (P 1 2 1 1
  0 (P 1 1 0 1 0 U U) U) U) (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U))) (P 1 3 2 3 3 (P 0 3 1 5 2 (P 2 3 1
  2 3 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U) (P 1 2 0 2 1 (P 0 2 0 1 1
  (P 0 1 0 0 1 U U) U) U)) (P 2 3 1 3 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) (P 1 2 0
  1 1 (P 1 1 0 1 0 U U) U))) (P 1 3 2 3 3 (P 0 3 1 5 2 (P 2 3 1 2 3 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0
  2 1 1 0 (P 0 1 0 1 0 U U) U) U) U) (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U)) (P 2 3 1 3
  1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U))) (P 1 3 2
  3 3 (P 0 3 1 5 2 (P 2 3 1 2 3 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)
  (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U)) (P 2 3 1 3 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1
  0 1 0 U U) U) U) (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U))) (P 0 3 1 5 1 (P 2 3 1 1 3 (P 2 2 1 1 1 (P 0
  2 1 1 0 (P 0 1 0 1 0 U U) U) U) (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U)) (P 2 3 1 2 2 (P 2 2 1 1 1 (P
  2 1 0 0 1 U U) U) (P 2 1 0 0 1 U U))))))

theorem cQSS5 : Fills 5 14 5 10 14 0 14 :=
  check_sound dQSS5 _ _ _ _ _ _ _ (by decide +kernel)

def dSpHead6 : Der :=
  P 1 3 6 3 4 (P 2 3 2 1 8 (P 0 3 1 2 3 (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U)
  U) U) U) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1
  (P 2 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2
  1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)) (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3
  1 (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U)) (P 0 3
  0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0
  1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))))) (P 1 3 6 4 3 (P 0 3 2 8 1 (P 2 3 1 3 2 (P 0 2 1 1
  1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W
  U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U))) (P 2 3 1 2 6 (P 0 3 0
  3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U)
  U) U) U)) (P 0 3 0 5 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1
  (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U)) (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P
  0 1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U))))) (P
  1 3 7 3 2 (P 0 3 3 7 0 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 3 0 2 4 (P 2 2 0 2 2
  (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1
  1 0 1 0 U U) U) U) U))) (P 2 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1 1
  (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U)) (P 0 3 0 5 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P
  1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U)) (P 2 3 0 2
  4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P
  1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U))))) (P 2 3 4 2 6 (P 0 3 1 2 6 (P 1 3 0 3 3 (P 1 2 0 3 1 (P
  0 2 0 3 0 W U) U) (P 2 2 1 1 1 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) U)) (P 1 3 0 3
  5 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0
  1 0 U U) U) U) U)) (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U)
  U) (P 1 2 2 0 0 (P 0 2 2 1 0 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U)))) (P 0 3 3 4 3 (P 1 3 0 5
  3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0
  0 1 U U) U) U) U)) (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U)
  U) (P 1 2 2 0 0 (P 2 2 2 0 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U))) (P 2 2 1 3 3 (P 0 3 0 2 6
  (P 1 3 0 2 3 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1
  0 0 1 U U) U) U)) (P 1 3 0 2 3 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) (P 1 2 1 1 1 (P
  0 2 1 0 1 (P 0 1 0 0 1 U U) U) U))) (P 0 3 1 2 7 (P 1 3 0 1 6 (P 2 3 0 1 2 (P 2 2 0 1 1 (P 2 1 0
  1 0 U U) U) U) (P 0 2 0 2 1 (P 1 2 0 4 1 (P 2 2 0 2 1 (P 0 1 0 1 0 U U) (P 0 1 0 1 0 U U)) U)
  U)) (P 1 2 0 2 2 (P 2 3 0 2 3 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 1 2 0 2 2
  (P 2 3 0 2 3 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 2 2 0 2 2 (P 0 2 0 1 1 (P 0
  1 0 0 1 U U) U) (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U))))))))))

theorem cSpHead6 : Fills 9 15 9 29 18 0 18 :=
  check_sound dSpHead6 _ _ _ _ _ _ _ (by decide +kernel)

def dSRBase6 : Der :=
  P 1 3 3 7 3 (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3
  0 W U) U)) (P 0 3 0 5 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1
  (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U)) (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P
  0 1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U)))) (P
  1 3 3 7 3 (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3 0
  W U) U)) (P 0 3 0 5 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1
  (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U)) (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P
  0 1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U)))) (P
  2 3 3 6 3 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0
  W U) U)) (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U)) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P
  1 1 0 0 1 U U) U) U) U)))) (P 1 3 3 3 4 (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U)
  U) (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U)) (P 0 3 0 4 2 (P 0 2 0 2 2
  (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1
  1 0 0 1 U U) U) U) U))) (P 2 2 1 3 3 (P 0 3 0 2 6 (P 1 3 0 2 3 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1
  0 0 1 U U) U) U) (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U)) (P 1 3 0 2 3 (P 1 2 0 2 1 (P
  0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U))) (P 0 2 2 1
  2 (P 1 2 1 3 0 (P 2 2 0 2 1 (P 0 1 0 1 0 U U) (P 0 1 0 1 0 U U)) (P 1 2 0 3 1 (P 2 2 0 2 1 (P 0
  1 0 1 0 U U) (P 1 1 0 1 0 U U)) (P 2 3 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U))) (P 1 2 1 2 2
  (P 0 2 0 3 1 (P 2 2 0 1 2 (P 1 1 0 1 0 U U) (P 0 1 0 1 0 U U)) (P 2 3 1 1 1 (P 2 2 1 0 1 (P 2 1
  0 0 1 U U) U) U)) (P 0 2 0 3 2 (P 1 2 0 3 1 (P 2 2 0 2 1 (P 0 1 0 1 0 U U) (P 1 1 0 1 0 U U)) (P
  2 2 0 2 1 (P 0 1 0 1 0 U U) (P 1 1 0 1 0 U U))) (P 2 3 1 4 0 (P 1 2 0 2 2 (P 2 2 0 1 1 (P 2 1 0
  0 1 U U) U) (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U)) U))))))))

theorem cSRBase6 : Fills 6 15 9 18 30 0 14 :=
  check_sound dSRBase6 _ _ _ _ _ _ _ (by decide +kernel)

def dSRPlate6 : Der :=
  P 1 3 0 9 6 (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3
  0 W U) U)) (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3 0
  W U) U)) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U)))) (P
  2 3 0 6 6 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0
  W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U))) (P 2
  3 0 6 6 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U))) (P 1 3
  0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)) (P 0 3 0
  3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)))))

theorem cSRPlate6 : Fills 6 9 9 0 27 18 18 :=
  check_sound dSRPlate6 _ _ _ _ _ _ _ (by decide +kernel)

def dZCss6 : Der :=
  P 1 3 0 6 6 (P 0 3 0 7 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 0 2 2 (P 2 2 0 1
  3 (P 0 2 0 2 1 (P 1 1 0 0 1 U U) U) U) U)) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2
  0 2 2 (P 2 2 0 1 3 (P 0 2 0 2 1 (P 1 1 0 0 1 U U) U) U) U))) (P 1 3 0 5 6 (P 2 3 0 2 8 (P 0 3 0
  4 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 2 2 0 2 2 (P 1 2 0 2 1
  (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U)) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0
  3 1 (P 1 2 0 3 0 W U) U))) (P 0 3 0 8 2 (P 2 3 0 3 4 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2
  1 0 1 0 U U) U) U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U)) (P 2 3
  0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U))))

theorem cZCss6 : Fills 6 9 6 0 17 14 17 :=
  check_sound dZCss6 _ _ _ _ _ _ _ (by decide +kernel)

def dQSS6 : Der :=
  P 1 3 3 3 3 (P 0 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3 (P 1 2 0 0
  3 W U) U)) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 2 0 0 (P 2 2 2 0 1 (P 0 2 1 1 0
  (P 0 1 0 1 0 U U) U) U) U))) (P 1 3 3 3 3 (P 0 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W
  U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U)) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 2
  0 0 (P 2 2 2 0 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U))) (P 1 3 3 4 4 (P 0 3 1 5 2 (P 2 3 0 3
  3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U)
  U) U)) (P 2 3 1 2 3 (P 2 2 1 1 2 (P 1 2 1 0 2 (P 0 2 1 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 1 2
  2 (P 1 2 1 1 2 (P 0 2 1 1 1 (P 0 1 0 0 1 U U) U) U) U))) (P 1 3 2 4 4 (P 0 3 1 6 2 (P 2 3 0 3 3
  (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U)
  U)) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1
  0 1 0 U U) U) U) U))) (P 0 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3
  (P 1 2 0 0 3 W U) U)) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 2 0 0 (P 2 2 2 0 1
  (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U))))))

theorem cQSS6 : Fills 6 15 6 14 17 0 17 :=
  check_sound dQSS6 _ _ _ _ _ _ _ (by decide +kernel)

def dSpHead7 : Der :=
  P 1 3 5 4 5 (P 2 3 2 1 8 (P 0 3 1 2 3 (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U)
  U) U) U) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1
  (P 2 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2
  1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)) (P 2 3 1 2 5 (P 0 3 0 3 3 (P 0 2 0 3
  1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U)) (P 0 3
  0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U)
  U) U) U))))) (P 1 3 6 4 3 (P 0 3 2 8 1 (P 2 3 1 3 2 (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1
  1 0 1 0 U U) U) U) U) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1
  (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U))) (P 2 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U)) (P 0 3 0 5 3 (P 2 3 0 3
  3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U)
  U) U)) (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 0 2 2 0
  0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U))))) (P 1 3 7 2 3 (P 2 3 3 0 7 (P 0 3 0 3
  3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0
  1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))) (P 0 3 1 6
  2 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0
  1 0 U U) U) U) U)) (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 2
  2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U)) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0
  1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U)
  U))))) (P 0 3 4 7 2 (P 2 3 2 5 2 (P 1 3 0 3 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1
  0 U U) U) U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 1 1 1 (P 2
  2 1 0 1 (P 2 1 0 0 1 U U) U) U))) (P 1 3 0 7 2 (P 2 3 0 4 3 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1
  1 (P 2 1 0 0 1 U U) U) U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U))
  (P 2 3 1 5 1 (P 0 2 1 1 1 (P 1 3 1 3 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U) U)
  (P 1 3 0 1 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) U)))) (P 2 3 2 4 5 (P 1 3 0 2 7 (P 0 3 0 3 4 (P 1
  2 0 2 2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0
  1 1 (P 0 1 0 0 1 U U) U) U) U)) (P 0 3 1 1 5 (P 2 2 1 1 1 (P 1 3 1 1 3 (P 1 2 1 1 1 (P 0 2 1 0 1
  (P 0 1 0 0 1 U U) U) U) U) U) (P 1 3 0 3 1 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) U))) (P 1 3 1 5 6
  (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1
  1 (P 1 1 0 1 0 U U) U) U) U)) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 1 (P 0 2
  1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))) (P 0 3 2 5 1 (P 2 3 0 5 3 (P 1 3 0 3 3 (P 1 2 0
  1 3 (P 2 2 0 0 3 W U) U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 0
  2 0 3 0 W U))) (P 2 2 1 3 0 (P 1 2 0 2 2 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) (P 0 2 1 0 1 (P 0 1 0
  0 1 U U) U)) (P 2 2 0 2 2 (P 1 3 0 2 3 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 1
  2 0 2 2 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U))))))))))

theorem cSpHead7 : Fills 9 16 9 29 21 0 21 :=
  check_sound dSpHead7 _ _ _ _ _ _ _ (by decide +kernel)

def dSRBase7 : Der :=
  P 1 3 4 5 4 (P 2 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 3 1 3 2 (P 1 2 1 1
  1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) U)) (P 0 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0 1
  3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U)) (P 2 3 0 3 3 (P 0 3 0 3 3 (P 0 2 0 3 1
  (P 1 2 0 3 0 W U) U) U) (P 0 3 3 2 0 (P 1 2 2 0 0 (P 0 2 2 1 0 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U)
  U) U) U)))) (P 1 3 4 5 4 (P 2 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 3 1 3
  2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) U)) (P 0 3 0 6 3 (P 2 3 0 3
  3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U)) (P 2 3 0 3 3 (P 0 3 0 3 3
  (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) U) (P 0 3 3 2 0 (P 1 2 2 0 0 (P 0 2 2 1 0 (P 2 2 1 0 1 (P 2 1
  0 0 1 U U) U) U) U) U)))) (P 1 3 4 5 4 (P 2 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U)
  U) (P 0 3 1 3 2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) U)) (P 0 3 0 6
  3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U)) (P 2 3 0 3 3
  (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) U) (P 0 3 3 2 0 (P 1 2 2 0 0 (P 0 2 2 1 0 (P 2 2
  1 0 1 (P 2 1 0 0 1 U U) U) U) U) U)))) (P 2 3 3 5 4 (P 0 3 1 1 8 (P 1 3 0 4 3 (P 2 2 0 2 2 (P 0
  2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 1 1 1 (P 1 3 1 1 3 (P 1 2 1 1 1 (P 0 2 1
  0 1 (P 0 1 0 0 1 U U) U) U) U) U)) (P 1 3 0 3 3 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)
  U) (P 1 2 0 2 2 (P 0 3 0 3 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 0 3 1 3 0
  (P 0 2 0 3 0 W U) U)))) (P 0 3 3 3 4 (P 1 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U)
  (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U)) (P 2 3 1 5 1 (P 0 2 1 1 1 (P 1 3 1 3 1 (P 1 2 1 1 1 (P 2 2 1
  1 0 (P 2 1 0 1 0 U U) U) U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U)
  (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U)))) (P 1 3 1 7 2 (P 2 3 0 6 1 (P 0 3 0 1 2 (P 0
  2 0 1 1 (P 0 1 0 1 0 U U) U) U) (P 1 2 0 1 2 (P 2 2 0 1 4 (P 0 2 0 2 1 (P 1 1 0 0 1 U U) (P 1 1
  0 0 1 U U)) U) U)) (P 2 3 1 3 3 (P 1 3 1 1 5 (P 2 2 1 1 1 (P 0 3 1 1 3 (P 0 2 1 1 1 (P 1 2 1 0 1
  (P 1 1 0 0 1 U U) U) U) U) U) U) (P 1 3 1 1 5 (P 2 2 1 1 1 (P 0 3 1 1 3 (P 0 2 1 1 1 (P 1 2 1 0
  1 (P 1 1 0 0 1 U U) U) U) U) U) U)))))))

theorem cSRBase7 : Fills 7 16 9 21 30 0 19 :=
  check_sound dSRBase7 _ _ _ _ _ _ _ (by decide +kernel)

def dSRPlate7 : Der :=
  P 1 3 0 9 7 (P 2 3 0 3 7 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 3 0 4 2 (P 0 2 0 2
  2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) U)) (P 0 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0 1
  3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U)) (P 2 3 0 3 4 (P 0 3 0 4 2 (P 0 2 0 2 2
  (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) U) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2
  (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) U)))) (P 2 3 0 6 7 (P 0 3 0 3 6 (P 1 3 0 3 3 (P 1 2 0 1
  3 (P 2 2 0 0 3 W U) U) (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U)) (P 1 3 0 3 4 (P 0 3 0 2 4 (P 0 2 0 2 2
  (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) U) (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2
  (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) U))) (P 0 3 0 6 6 (P 2 3 0 6 3 (P 1 3 0 3 3 (P 1 2 0 3 1
  (P 0 2 0 3 0 W U) U) (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U)) (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3 0 W
  U) U) (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U))) (P 2 3 0 6 4 (P 1 3 0 3 4 (P 0 3 0 2 4 (P 0 2 0 2 2 (P
  2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) U) (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1
  2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) U)) (P 1 3 0 3 4 (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1
  2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) U) (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1
  0 1 0 U U) U) U) U) U)))))

theorem cSRPlate7 : Fills 7 9 9 0 27 21 21 :=
  check_sound dSRPlate7 _ _ _ _ _ _ _ (by decide +kernel)

def dZCss7 : Der :=
  P 1 3 0 7 7 (P 0 3 0 8 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 0 3 3 (P 2 2 0 3
  1 (P 0 2 0 0 3 W U) U) U)) (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) U) (P 2 3
  0 3 4 (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) U) U))) (P
  0 3 0 9 5 (P 2 3 0 5 4 (P 1 3 0 3 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U)
  U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U)) (P 1 3 0 5 2 (P 2 3 0 4
  3 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) U) (P 2 3 0 3 3 (P 2 2 0 3 1
  (P 0 2 0 0 3 W U) U) U))) (P 2 3 0 6 4 (P 1 3 0 3 4 (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1
  2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) U) (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1
  0 1 0 U U) U) U) U) U)) (P 1 2 0 2 3 (P 2 2 0 1 3 (P 0 2 0 2 1 (P 1 1 0 0 1 U U) (P 2 1 0 0 1 U
  U)) (P 0 2 0 2 1 (P 1 1 0 0 1 U U) (P 2 1 0 0 1 U U))) (P 1 2 0 3 2 (P 0 2 0 3 1 (P 2 2 0 1 2 (P
  1 1 0 1 0 U U) (P 0 1 0 1 0 U U)) (P 2 2 0 1 2 (P 1 1 0 1 0 U U) (P 0 1 0 1 0 U U))) (P 2 2 0 1
  3 (P 0 2 0 2 1 (P 1 1 0 0 1 U U) (P 2 1 0 0 1 U U)) (P 0 2 0 2 1 (P 1 1 0 0 1 U U) (P 2 1 0 0 1
  U U)))))))

theorem cZCss7 : Fills 7 9 7 0 20 19 20 :=
  check_sound dZCss7 _ _ _ _ _ _ _ (by decide +kernel)

def dQSS7 : Der :=
  P 1 3 4 4 4 (P 0 3 2 6 2 (P 2 3 1 3 3 (P 2 2 1 2 2 (P 0 2 1 1 2 (P 1 2 1 1 1 (P 1 1 0 0 1 U U)
  U) U) U) (P 2 3 1 2 2 (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U) U)) (P 2
  3 1 3 4 (P 0 3 1 3 2 (P 0 2 1 2 1 (P 1 2 1 2 0 (P 2 2 1 1 1 (P 1 1 0 1 0 U U) U) U) U) U) (P 2 3
  1 1 5 (P 1 2 1 1 1 (P 0 3 1 3 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) U) U))) (P
  1 3 3 4 4 (P 0 3 1 7 2 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 1 3 2 (P 0 2 1 1 1
  (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U) U)) (P 2 3 1 2 4 (P 0 3 1 2 3 (P 2 2 1 1 1
  (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U) U) (P 2 3 1 1 5 (P 1 2 1 1 1 (P 0 3 1 3 1
  (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) U) U))) (P 1 3 4 3 4 (P 2 3 2 1 6 (P 0 3 1
  3 2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) (P 0 3 1 3 2 (P 1 2 1 1 1
  (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) U)) (P 0 3 1 4 3 (P 2 3 1 2 3 (P 2 2 1 1 2
  (P 1 2 1 0 2 (P 0 2 1 1 1 (P 1 1 0 0 1 U U) U) U) U) U) (P 0 3 1 5 1 (P 1 2 1 1 1 (P 2 3 1 1 3
  (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U) U) U))) (P 1 3 3 4 4 (P 0 3 1 7 2 (P 2 3 0
  3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 1 3 2 (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1
  0 1 0 U U) U) U) U) U)) (P 2 3 1 2 4 (P 0 3 1 2 3 (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1
  0 0 1 U U) U) U) U) U) (P 2 3 1 1 5 (P 1 2 1 1 1 (P 0 3 1 3 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0
  0 1 U U) U) U) U) U) U))) (P 0 3 2 6 2 (P 2 3 1 3 3 (P 1 3 1 2 2 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0
  2 1 1 0 (P 0 1 0 1 0 U U) U) U) U) U) (P 2 3 1 5 1 (P 0 2 1 1 1 (P 1 3 1 3 1 (P 1 2 1 1 1 (P 2 2
  1 1 0 (P 2 1 0 1 0 U U) U) U) U) U) U)) (P 2 3 1 3 4 (P 1 3 0 3 3 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2
  2 0 3 0 W U) U) U) U) (P 1 2 0 2 3 (P 2 2 0 1 3 (P 0 2 0 2 1 (P 1 1 0 0 1 U U) (P 2 1 0 0 1 U
  U)) (P 0 2 0 2 1 (P 1 1 0 0 1 U U) (P 2 1 0 0 1 U U))) (P 0 3 1 4 0 (P 2 2 0 2 2 (P 0 2 0 1 1 (P
  0 1 0 0 1 U U) U) (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U)) U)))))))

theorem cQSS7 : Fills 7 16 7 19 20 0 20 :=
  check_sound dQSS7 _ _ _ _ _ _ _ (by decide +kernel)

def dSpHead8 : Der :=
  P 1 3 5 4 5 (P 2 3 2 1 8 (P 0 3 1 2 3 (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U)
  U) U) U) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1
  (P 2 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2
  1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)) (P 2 3 1 2 5 (P 0 3 0 3 3 (P 0 2 0 3
  1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U)) (P 0 3
  0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U)
  U) U) U))))) (P 1 3 5 5 4 (P 0 3 2 8 1 (P 2 3 1 3 2 (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1
  1 0 1 0 U U) U) U) U) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1
  (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U))) (P 2 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U)) (P 0 3 1 5 2 (P 2 3 0 3
  3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U)
  U) U)) (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P
  1 1 0 1 0 U U) U) U) U))))) (P 1 3 7 2 3 (P 2 3 3 0 7 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W
  U) U) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0
  0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0 3 3 (P 2 2 0 3 1
  (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)) (P 2 3 0
  3 5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1
  0 1 0 U U) U) U) U)) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U)
  U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))))) (P 0 3 4 8 2 (P 2 3 1 7
  3 (P 1 3 0 3 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 1 3 0 3 2 (P
  0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1
  0 0 1 U U) U) U))) (P 1 3 1 6 1 (P 2 3 0 3 4 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0
  U U) U) U) U) (P 1 2 1 2 0 (P 0 2 0 3 0 W U) U)) (P 2 3 1 4 3 (P 1 3 0 3 2 (P 0 2 0 2 2 (P 1 2 0
  1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U))
  (P 1 3 0 3 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 0 2 1 1 1 (P 2
  2 1 0 1 (P 2 1 0 0 1 U U) U) U))))) (P 2 3 3 5 3 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0
  3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)) (P 0 3 1 0 8 (P 1 3 0 2 6 (P 2 2 0 1 1 (P 2 1 0 0
  1 U U) U) (P 2 2 1 1 0 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U)) (P 1 3 0 3 1 (P 0 2 0 3 1 (P 1 2 0
  3 0 W U) U) (P 0 2 2 1 0 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)))) (P 1 2 2 3 2 (P 0 2 1 4 0 (P 2
  2 0 1 2 (P 1 1 0 1 0 U U) (P 2 2 0 2 1 (P 0 1 0 1 0 U U) (P 0 1 0 1 0 U U))) (P 2 2 0 2 1 (P 0 3
  0 1 2 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) (P 2 2 0 1 3 (P 0 2 0 2 1 (P 1 1 0 0 1 U U) (P 2 1 0
  0 1 U U)) (P 0 3 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U)))) (P 2 3 0 5 6 (P 1 3 0 2 8 (P 0 3
  0 3 4 (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 1 2 0 2 2 (P 2 2 0 2
  1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2
  0 1 3 (P 2 2 0 3 0 W U) U))) (P 0 3 0 2 7 (P 1 3 0 3 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P
  1 1 0 1 0 U U) U) U) U) (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U)) (P 1
  3 0 2 4 (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 0 2 2 0 0 (P 1 2 2
  1 0 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U)))))))))

theorem cSpHead8 : Fills 9 17 9 29 24 0 24 :=
  check_sound dSpHead8 _ _ _ _ _ _ _ (by decide +kernel)

def dSRBase8 : Der :=
  P 1 3 4 6 4 (P 2 3 1 3 5 (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U)
  U) U) U) (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 1
  1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U))) (P 0 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W
  U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U)) (P 2 3 1 0 8 (P 0 3 0 6 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U
  U) U) (P 1 2 1 0 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)) (P 0 3 0 1 3 (P 2 2 0 3 1 (P 0 2 0 0 3
  W U) U) (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U))))) (P 1 3 4 6 4 (P 2 3 1 3 5 (P 0 3 0
  2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 0 3 0 2 3 (P 2 2 0 2 2
  (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U)
  U) U))) (P 0 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W
  U) U)) (P 2 3 1 0 8 (P 0 3 0 6 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) (P 1 2 1 0 1 (P 2 2 1 0 1 (P
  2 1 0 0 1 U U) U) U)) (P 0 3 0 1 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 2 1 0 (P 1 2 1 1 0
  (P 1 1 0 1 0 U U) U) U))))) (P 1 3 4 6 4 (P 2 3 1 3 5 (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P
  1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1
  0 0 1 U U) U) U) U) (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U))) (P 0 3 0 6 3 (P 2 3 0 3
  3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U)) (P 2 3 1 0 8 (P 0 3 0 6 2
  (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) (P 1 2 1 0 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)) (P 0 3 0 1
  3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U))))) (P 2 3
  4 4 4 (P 1 3 1 3 5 (P 0 3 0 3 2 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U)
  U) (P 0 3 0 3 2 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2 1 1 1
  (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U))) (P 0 3 1 3 4 (P 1 3 0 2 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0
  2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U)) (P 0 3 2 0
  7 (P 1 3 0 1 6 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) (P 2 2 1 1 0 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U)
  U)) (P 1 3 0 3 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) (P 2 2 0 1 1 (P 2 1 0 1 0 U
  U) U))))) (P 1 3 3 3 6 (P 0 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3
  (P 1 2 0 0 3 W U) U)) (P 2 3 1 3 2 (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0
  0 1 U U) U) U) U) (P 2 2 0 3 0 W U)) (P 0 3 0 4 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1
  0 0 1 U U) U) U) U) (P 1 2 1 0 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)))) (P 0 3 2 6 2 (P 2 3 1 4
  3 (P 1 3 0 3 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 0 2 1 1 1 (P
  2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)) (P 1 3 0 3 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0
  1 0 U U) U) U) U) (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U))) (P 2 2 1 2 2 (P 0 3 0 1 8
  (P 1 3 0 1 6 (P 2 1 0 1 0 U U) (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U)) (P 1 3 1 1 1 (P 1 2 1 0 1 (P 1
  1 0 0 1 U U) U) (P 1 1 0 0 1 U U))) (P 0 3 2 1 5 (P 1 3 2 3 2 (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1
  0 1 (P 1 1 0 0 1 U U) U) U) (P 0 2 0 0 3 W U)) (P 2 3 0 1 3 (P 2 2 0 0 3 W U) U)) (P 1 3 0 5 2
  (P 2 3 0 3 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) (P 2 3 0 2 1 (P 2 2 0 1 1 (P 2
  1 0 0 1 U U) U) U)))))))))

theorem cSRBase8 : Fills 8 17 9 24 30 0 24 :=
  check_sound dSRBase8 _ _ _ _ _ _ _ (by decide +kernel)

def dSRPlate8 : Der :=
  P 1 3 0 9 8 (P 2 3 0 3 8 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 3 0 3 3 (P 0 2 0 3
  1 (P 1 2 0 3 0 W U) U) (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U))) (P 0 3 0 6 3 (P 2 3 0
  3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U)) (P 2 3 0 3 5 (P 0 3 0 3
  3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U)) (P 0 3 0
  3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U))))) (P 2
  3 0 6 8 (P 0 3 0 3 6 (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) (P 1 2 0 1 3 (P 2 2 0 0 3 W
  U) U)) (P 1 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P
  2 1 0 1 0 U U) U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 0 1 2 (P 2 2 0 1 1
  (P 2 1 0 1 0 U U) U) U)))) (P 0 3 0 6 6 (P 2 3 0 6 3 (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3 0 W U)
  U) (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U)) (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U) (P 1 2 0 3
  1 (P 0 2 0 3 0 W U) U))) (P 2 3 0 6 5 (P 1 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U)
  U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U))) (P 1 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 1 3
  (P 2 2 0 3 0 W U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U)) (P 0 3 0 3 3 (P 0 2 0 1
  3 (P 2 2 0 3 0 W U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U))))))

theorem cSRPlate8 : Fills 8 9 9 0 27 24 24 :=
  check_sound dSRPlate8 _ _ _ _ _ _ _ (by decide +kernel)

def dZCss8 : Der :=
  P 1 3 0 8 8 (P 0 3 0 9 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 0 3 4 (P 1 2 0 2
  2 (P 2 2 0 1 3 (P 0 2 0 2 1 (P 1 1 0 0 1 U U) U) U) U) (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U
  U) U) U))) (P 2 3 0 3 6 (P 0 3 0 4 3 (P 1 2 0 2 2 (P 0 2 0 3 1 (P 2 2 0 1 2 (P 1 1 0 1 0 U U) U)
  U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U)) (P 2 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3 1
  (P 1 2 0 3 0 W U) U) (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U)) (P 0 3 0 2 3 (P 0 2 0 2
  1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U))))) (P 0 2 0 7 3 (P 2 2
  0 3 2 (P 1 3 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U)) (P 1 2 0
  4 1 (P 2 2 0 1 2 (P 1 1 0 1 0 U U) (P 2 2 0 2 1 (P 0 1 0 1 0 U U) (P 1 1 0 1 0 U U))) (P 2 3 0 5
  2 (P 1 3 0 3 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 1 3 0 3 1 (P 1 2 0 3 0 W
  U) U)))) (P 2 3 0 6 6 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3
  (P 2 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U))) (P 1 3 0 2 9 (P 0 3 0 8 3 (P 2 3 0 1 5 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 1 2 0 0 3 W
  U)) (P 2 3 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) (P 2 1 0 1 0 U U))) (P 2 1 0 0 5 U (P 0 2 0 2
  1 (P 1 2 0 4 1 (P 2 2 0 2 1 (P 0 1 0 1 0 U U) (P 0 1 0 1 0 U U)) U) (P 0 2 0 2 1 (P 1 2 0 4 1 (P
  2 2 0 2 1 (P 0 1 0 1 0 U U) (P 0 1 0 1 0 U U)) U) (P 1 2 0 4 1 (P 2 2 0 2 1 (P 0 1 0 1 0 U U) (P
  0 1 0 1 0 U U)) U)))))))

theorem cZCss8 : Fills 8 9 8 0 23 24 23 :=
  check_sound dZCss8 _ _ _ _ _ _ _ (by decide +kernel)

def dQSS8 : Der :=
  P 1 3 4 4 4 (P 0 3 1 5 3 (P 2 3 0 3 2 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U)
  U) U) U) (P 2 3 0 3 2 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) (P 0 2 1
  1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U))) (P 2 3 1 3 4 (P 0 3 0 3 2 (P 1 2 0 2 2 (P 0 2 0 1 2
  (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U)) (P 2
  3 2 0 7 (P 0 3 0 6 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) (P 1 2 1 0 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U
  U) U) U)) (P 0 3 0 2 3 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) (P 1 2 0 1 1 (P 1 1 0 0
  1 U U) U))))) (P 1 3 4 4 4 (P 0 3 1 5 3 (P 2 3 0 3 2 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1
  1 0 1 0 U U) U) U) U) (P 2 3 0 3 2 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U)
  U) U) (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U))) (P 2 3 1 3 4 (P 0 3 0 3 2 (P 1 2 0 2 2
  (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U)
  U) U)) (P 2 3 2 0 7 (P 0 3 0 6 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) (P 1 2 1 0 1 (P 2 2 1 0 1 (P
  2 1 0 0 1 U U) U) U)) (P 0 3 0 2 3 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) (P 1 2 0 1
  1 (P 1 1 0 0 1 U U) U))))) (P 1 3 4 4 4 (P 0 3 1 5 3 (P 2 3 0 3 2 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1
  2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) (P 2 3 0 3 2 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0
  1 0 U U) U) U) U) (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U))) (P 2 3 1 3 4 (P 0 3 0 3 2
  (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2
  1 0 1 0 U U) U) U)) (P 2 3 2 0 7 (P 0 3 0 6 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) (P 1 2 1 0 1 (P
  2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)) (P 0 3 0 2 3 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U)
  U) (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U))))) (P 1 3 4 4 4 (P 0 3 1 5 3 (P 2 3 0 3 2 (P 0 2 0 2 2 (P
  2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) (P 2 3 0 3 2 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2
  0 1 1 (P 1 1 0 1 0 U U) U) U) U) (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U))) (P 2 3 1 3
  4 (P 0 3 0 3 2 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2 1 1 1 (P
  2 2 1 1 0 (P 2 1 0 1 0 U U) U) U)) (P 2 3 2 0 7 (P 0 3 0 6 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U)
  (P 1 2 1 0 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)) (P 0 3 0 2 3 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1
  0 0 1 U U) U) U) (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U))))) (P 0 3 3 6 3 (P 2 3 1 4 2 (P 1 3 1 2 3 (P
  2 2 1 1 1 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) U) (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1
  0 1 0 U U) U) U)) (P 2 3 1 5 2 (P 1 3 1 3 3 (P 2 2 1 2 1 (P 0 2 1 0 2 (P 1 2 1 1 1 (P 0 1 0 0 1
  U U) U) U) U) (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U)) (P 1 3 1 2 3 (P 1 2 1 1 2 (P 0
  2 1 1 1 (P 0 1 0 0 1 U U) U) U) (P 0 2 0 2 1 (P 1 1 0 0 1 U U) U)))) (P 2 3 2 4 4 (P 0 3 1 2 4
  (P 1 3 1 3 2 (P 0 2 1 1 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U) (P 0 2 0 1 2 (P 2
  2 0 1 1 (P 2 1 0 0 1 U U) U) U)) (P 1 3 1 3 2 (P 1 2 1 2 1 (P 2 2 1 1 1 (P 2 1 0 1 0 U U) U) U)
  (P 2 2 0 1 2 (P 1 1 0 1 0 U U) U))) (P 2 3 2 3 4 (P 1 3 1 2 4 (P 0 3 1 3 2 (P 1 2 1 1 1 (P 0 2 1
  1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U))
  (P 0 3 1 3 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 2 2 0 1 1 (P 2 1 0 0 1 U U)
  U))) (P 0 3 1 1 4 (P 1 3 1 1 3 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) (P 0 2 0 1 1 (P
  0 1 0 0 1 U U) U)) (P 1 3 0 2 3 (P 1 2 0 1 2 (P 2 1 0 1 0 U U) U) (P 0 1 0 0 1 U U)))))))))

theorem cQSS8 : Fills 8 17 8 24 23 0 23 :=
  check_sound dQSS8 _ _ _ _ _ _ _ (by decide +kernel)

def dSpHead9 : Der :=
  P 1 3 5 4 5 (P 2 3 2 1 8 (P 0 3 1 2 3 (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U)
  U) U) U) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1
  (P 2 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2
  1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)) (P 2 3 1 2 5 (P 0 3 0 3 3 (P 0 2 0 3
  1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U)) (P 0 3
  0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U)
  U) U) U))))) (P 1 3 5 5 4 (P 0 3 2 8 1 (P 2 3 1 3 2 (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1
  1 0 1 0 U U) U) U) U) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1
  (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U))) (P 2 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U)) (P 0 3 1 5 2 (P 2 3 0 3
  3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U)
  U) U)) (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P
  1 1 0 1 0 U U) U) U) U))))) (P 1 3 6 3 4 (P 2 3 2 1 8 (P 0 3 1 2 3 (P 2 2 1 1 1 (P 0 2 1 1 1 (P
  1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1 1
  (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0 3 3 (P 2 2 0 3 1 (P
  0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)) (P 2 3 0 3
  5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0
  1 0 U U) U) U) U)) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U)
  U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))))) (P 1 3 3 5 7 (P 2 3 0 3
  8 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U)
  (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U))) (P 0 3 0 7 3 (P 2 3 0 3 3 (P
  2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U)
  U)) (P 2 3 0 2 7 (P 0 3 0 4 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U)
  (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U)) (P 0 3 0 4 2 (P 0 2 0 2 2 (P
  1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1
  0 0 1 U U) U) U) U))))) (P 0 3 3 6 3 (P 2 3 0 6 3 (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U)
  (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U)) (P 2 3 0 6 3 (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U)
  (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U)) (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) (P 0 2 2 0 0
  (P 1 2 2 1 0 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U)))) (P 2 3 1 5 6 (P 1 3 0 3 5 (P 0 3 0 3 3
  (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U)
  U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1
  0 0 1 U U) U) U) U))) (P 0 3 3 3 3 (P 1 3 0 6 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U)
  (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U)) (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 0 2 2 0 0
  (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U))) (P 1 3 0 7 2 (P 2 3 0 4 3 (P 1 2 0 2 2 (P
  0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1
  0 1 0 U U) U) U) U)) (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U)
  U) (P 1 2 2 0 0 (P 2 2 2 0 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)))))))))

theorem cSpHead9 : Fills 9 18 9 29 27 0 27 :=
  check_sound dSpHead9 _ _ _ _ _ _ _ (by decide +kernel)

def dSRBase9 : Der :=
  P 1 3 0 7 11 (P 2 3 0 2 10 (P 0 3 0 3 4 (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U)
  U) U) U) (P 0 3 0 4 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 1 2 0
  2 2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U))) (P 0 3 0 5 4 (P 2 3 0 2 3 (P 1 2 0 2
  2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P
  1 1 0 1 0 U U) U) U) U)) (P 2 3 0 2 7 (P 0 3 0 4 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1
  0 0 1 U U) U) U) U) (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U)) (P 0 3 0
  3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U)
  U) U) U))))) (P 1 3 9 0 2 (P 2 3 3 0 6 (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1
  1 0 1 0 U U) U) U) U) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U)
  U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))) (P 0 3 3 3 1 (P 2 2 1
  1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P
  1 1 0 0 1 U U) U) U) (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U))) (P 2 3 0 3 5 (P 0 3 0 3
  3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U)
  U) U)) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0
  0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))))) (P 1 3 0 8 10 (P 2 3 0 3 8 (P 0 3 0 3
  3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 2 2
  (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U))) (P 0 3 0 7 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P
  0 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U)) (P 2 3 0 2
  7 (P 0 3 0 4 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 1 2 0 2 2 (P
  2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U)) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U)
  U) (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U))))) (P 0 3 9 0 0 (P 1 3 3 8
  0 (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 3 0 2 4 (P
  2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2
  1 1 0 (P 1 1 0 1 0 U U) U) U) U))) (P 2 3 3 5 0 (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U)
  (P 0 2 2 0 0 (P 1 2 2 1 0 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U)) (P 2 3 0 6 3 (P 1 3 0 3 3 (P
  1 2 0 3 1 (P 0 2 0 3 0 W U) U) (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U)) (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2
  2 0 0 3 W U) U) (P 0 2 2 0 0 (P 1 2 2 1 0 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U))))) (P 1 3 3 7
  3 (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U))
  (P 0 3 0 5 3 (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1
  1 (P 1 1 0 0 1 U U) U) U) U)) (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U
  U) U) U) U) (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U)))) (P 2 3 3 4 4 (P
  0 3 0 3 5 (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1
  (P 2 1 0 0 1 U U) U) U) U)) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 1
  2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 0 3 0 W U)))) (P 0 3 0 4 6 (P 2
  3 0 8 2 (P 1 3 0 4 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 0
  2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U)) (P 1 3 0 4 3 (P 2 2 0 2 2 (P 0 2 0 2 1
  (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U)
  U) U) U))) (P 1 3 0 9 1 (P 2 3 0 3 5 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 1 1 (P 0 1 0 0 1
  U U) U)) (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 1 2 2
  0 0 (P 2 2 2 0 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)))))))))

theorem cSRBase9 : Fills 9 18 9 27 30 0 30 :=
  check_sound dSRBase9 _ _ _ _ _ _ _ (by decide +kernel)

def dSRPlate9 : Der :=
  P 0 3 0 9 9 (P 1 3 0 9 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 0 3 3 (P 2 2 0 3
  1 (P 0 2 0 0 3 W U) U) (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U))) (P 2 3 0 6 3 (P 1 3 0 3 3 (P 1 2 0 3
  1 (P 0 2 0 3 0 W U) U) (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U)) (P 2 3 0 6 3 (P 1 3 0 3 3 (P 1 2 0 3 1
  (P 0 2 0 3 0 W U) U) (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U)) (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3 0 W
  U) U) (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U))))) (P 1 3 0 9 6 (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1
  (P 1 2 0 3 0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U)) (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1
  (P 1 2 0 3 0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W
  U) U) (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U)))) (P 2 3 0 6 6 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3
  (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U))) (P 2 3 0 6 6 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P
  2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U)
  U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U))) (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U)
  U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1
  3 (P 2 2 0 3 0 W U) U))))))

theorem cSRPlate9 : Fills 9 9 9 0 27 27 27 :=
  check_sound dSRPlate9 _ _ _ _ _ _ _ (by decide +kernel)

def dZCss9 : Der :=
  P 1 3 0 9 9 (P 0 3 0 10 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 0 3 3 (P 2 2 0 3
  1 (P 0 2 0 0 3 W U) U) (P 1 2 0 2 2 (P 2 2 0 1 3 (P 0 2 0 2 1 (P 1 1 0 0 1 U U) U) U) U))) (P 2
  3 0 3 7 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 0 2 2 (P 0 2 0 3 1 (P 2 2 0 1 2 (P
  1 1 0 1 0 U U) U) U) U)) (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 3
  1 (P 1 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 0 2 2 (P 0 2 0 3 1
  (P 2 2 0 1 2 (P 1 1 0 1 0 U U) U) U) U))))) (P 0 3 0 11 5 (P 2 3 0 5 4 (P 1 3 0 3 2 (P 0 2 0 2 2
  (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0
  1 0 0 1 U U) U) U) U)) (P 1 3 0 7 2 (P 2 3 0 4 3 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0
  0 1 U U) U) U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U)) (P 2 3 0 3
  3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U)
  U) U)))) (P 2 3 0 6 6 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3
  (P 2 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U))) (P 2 3 0 6 6 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P
  2 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U)
  U))) (P 1 3 0 2 7 (P 0 3 0 3 4 (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U)
  (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P
  2 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U))))))

theorem cZCss9 : Fills 9 9 9 0 26 30 26 :=
  check_sound dZCss9 _ _ _ _ _ _ _ (by decide +kernel)

def dQSS9 : Der :=
  P 1 3 5 4 5 (P 2 3 2 1 8 (P 0 3 1 2 3 (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U)
  U) U) U) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1
  (P 2 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2
  1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)) (P 2 3 1 2 5 (P 0 3 0 3 3 (P 0 2 0 3
  1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U)) (P 0 3
  0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 2 (P 1 2 1 0 2 (P 0 2 1 1 1 (P 1 1 0 0 1 U U)
  U) U) U))))) (P 1 3 5 5 4 (P 0 3 2 8 1 (P 2 3 1 3 2 (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1
  1 0 1 0 U U) U) U) U) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1
  (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U))) (P 2 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U)) (P 0 3 1 5 2 (P 2 3 0 3
  3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U)
  U) U)) (P 2 3 0 3 3 (P 2 2 0 1 3 (P 1 2 0 0 3 W U) U) (P 0 2 1 2 1 (P 1 2 1 2 0 (P 2 2 1 1 1 (P
  1 1 0 1 0 U U) U) U) U))))) (P 1 3 5 4 5 (P 2 3 2 1 8 (P 0 3 1 2 3 (P 2 2 1 1 1 (P 0 2 1 1 1 (P
  1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 1 2 1 1 1
  (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0 3 3 (P 2 2 0 3 1 (P
  0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)) (P 2 3 1 2
  5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0
  0 1 U U) U) U) U)) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 2 (P 1 2 1 0 2 (P 0
  2 1 1 1 (P 1 1 0 0 1 U U) U) U) U))))) (P 1 3 6 3 4 (P 2 3 2 1 8 (P 0 3 1 2 3 (P 2 2 1 1 1 (P 0
  2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)
  (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U))) (P 0 3 1 6 2 (P 2 3 0 3 3 (P
  2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U)
  U)) (P 2 3 1 2 5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2
  1 0 1 (P 1 1 0 0 1 U U) U) U) U)) (P 0 3 1 3 2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0
  1 U U) U) U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))))) (P 0 3 3 8
  2 (P 2 3 0 5 4 (P 1 3 0 3 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P
  2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U)) (P 1 3 0 7 2 (P 2 3 0 4 3 (P 1 2
  0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1
  1 (P 2 1 0 1 0 U U) U) U) U)) (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U
  U) U) U) U) (P 1 2 2 0 0 (P 2 2 2 0 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U)))) (P 2 3 3 3 4 (P
  1 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1
  (P 2 1 0 1 0 U U) U) U) U)) (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U
  U) U) U) U) (P 1 2 2 0 0 (P 0 2 2 1 0 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U))) (P 0 2 1 3 3 (P
  2 3 0 6 2 (P 1 3 0 3 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) (P 1 2 0 1 2 (P 2 2 0 1
  1 (P 2 1 0 1 0 U U) U) U)) (P 1 3 0 3 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) (P 1 2
  1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U))) (P 2 3 1 7 2 (P 1 3 0 6 1 (P 0 3 0 2 1 (P 0 2 0 1 1
  (P 0 1 0 0 1 U U) U) U) (P 2 2 0 1 2 (P 1 2 0 1 4 (P 0 2 0 1 2 (P 2 1 0 0 1 U U) (P 2 1 0 0 1 U
  U)) U) U)) (P 1 2 0 2 2 (P 0 3 0 3 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 1 2
  0 2 2 (P 0 3 0 3 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 0 2 0 2 2 (P 2 2 0 1
  1 (P 2 1 0 1 0 U U) U) (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U)))))))))))

theorem cQSS9 : Fills 9 18 9 30 26 0 26 :=
  check_sound dQSS9 _ _ _ _ _ _ _ (by decide +kernel)

def dSlab9Base : Der :=
  P 0 5 16 0 2 (P 1 3 4 6 1 (P 2 3 1 3 3 (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1
  1 0 0 1 U U) U) U) U) (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U)) (P 2 3 1 0 8 (P 0 3 0 6
  2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) (P 1 2 1 0 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)) (P 0 3 0
  1 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U)))) (P 2
  3 4 1 3 (P 1 3 2 0 4 (P 0 3 0 4 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U)
  U) (P 1 2 1 0 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)) (P 0 3 2 2 3 (P 1 2 1 1 1 (P 2 2 1 1 1 (P
  0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) (P 2 2 0 0 3 W U)) (P 1 3 0 3 1 (P 1 2 0 3 0 W U) U))) (P 1 3
  4 3 2 (P 2 3 1 3 2 (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U)
  U) (P 2 2 0 3 0 W U)) (P 0 3 3 2 0 (P 1 2 2 0 0 (P 0 2 2 1 0 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U)
  U) U) (P 2 2 0 3 0 W U))) (P 2 3 1 4 3 (P 0 3 0 3 3 (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U)
  U) U) (P 1 2 0 2 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U))) (P 0 3
  2 2 1 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 0 3 0 W U)) (P 1 2 0
  2 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U))))))) (P 1 3 4 6 1 (P 2
  3 1 3 3 (P 0 3 0 2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 1
  1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U)) (P 2 3 1 0 8 (P 0 3 0 6 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U
  U) U) (P 1 2 1 0 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)) (P 0 3 0 1 3 (P 2 2 0 3 1 (P 0 2 0 0 3
  W U) U) (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U)))) (P 2 3 4 1 3 (P 1 3 2 0 4 (P 0 3 0
  4 3 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 1 2 1 0 1 (P 2 2 1 0 1
  (P 2 1 0 0 1 U U) U) U)) (P 0 3 2 2 3 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U)
  U) U) (P 2 2 0 0 3 W U)) (P 1 3 0 3 1 (P 1 2 0 3 0 W U) U))) (P 1 3 4 3 2 (P 2 3 1 3 2 (P 0 3 0
  2 3 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 2 2 0 3 0 W U)) (P 0 3
  3 2 0 (P 1 2 2 0 0 (P 0 2 2 1 0 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) (P 2 2 0 3 0 W U))) (P 2
  3 1 4 3 (P 0 3 0 3 3 (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) U) (P 1 2 0 2 2 (P 2 2 0 1 1
  (P 2 1 0 0 1 U U) U) (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U))) (P 0 3 2 2 1 (P 1 2 1 1 1 (P 0 2 1 1 1
  (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 0 3 0 W U)) (P 1 2 0 2 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U
  U) U) (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U)))))))

theorem cSlab9Base : Fills 10 10 9 32 0 0 4 :=
  check_sound dSlab9Base _ _ _ _ _ _ _ (by decide +kernel)

def dZeroBarBase : Der :=
  P 0 3 0 10 8 (P 1 3 0 8 3 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 0 3 3 (P 2 2 0 3
  1 (P 0 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U))) (P 2
  3 0 7 3 (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P
  2 1 0 0 1 U U) U) U) U)) (P 1 3 0 7 2 (P 2 3 0 4 3 (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1
  0 0 1 U U) U) U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U)) (P 2 3 0
  3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U)
  U) U) U))))) (P 1 3 0 6 9 (P 2 3 0 3 5 (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1
  1 0 1 0 U U) U) U) U) (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) U)) (P 0 3 0 9 3 (P 2 3 0 2
  4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) (P 2 2 0 1 3 (P 1 2 0 0 3 W
  U) U)) (P 2 3 0 0 6 (P 0 3 0 6 3 (P 1 2 0 0 2 (P 2 2 0 0 4 (P 0 2 0 2 2 (P 1 1 0 0 1 U U) U) U)
  U) U) (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) U)))) (P 2
  3 0 9 5 (P 0 3 0 2 5 (P 1 3 0 3 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) U)
  U) (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U)) (P 1 3 0 3 5 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U)
  U) U) (P 0 3 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U))) (P 0 3 0 7 5 (P 1 3 0 7 2 (P 2 3 0 4 3
  (P 1 2 0 2 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U) (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2
  2 0 1 1 (P 2 1 0 1 0 U U) U) U) U)) (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 2 0 2 2
  (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U))) (P 1 3 0 6 3 (P 2 3 0 3 5 (P 0 3 0 3 3 (P
  0 2 0 1 3 (P 2 2 0 3 0 W U) U) U) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) U)) (P 2 3 0 3
  5 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) U) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U)
  U) U))))))

theorem cZeroBarBase : Fills 10 9 9 0 27 32 28 :=
  check_sound dZeroBarBase _ _ _ _ _ _ _ (by decide +kernel)

def dABar10Base : Der :=
  P 2 3 9 2 0 (P 1 3 3 0 8 (P 0 3 0 2 4 (P 0 2 0 2 2 (P 2 2 0 1 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U)
  U) U) U) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2
  0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))) (P 0 3 2 1 6 (P 1 3 1 2 3 (P 2 2 1 1
  1 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) U) (P 1 3 1 2 3 (P 2 2 1 1 1 (P 1 2 1 1 1 (P
  0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) U) U)) (P 1 3 1 2 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W
  U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U)) (P 0 3 0 3 3 (P 1 3 0 3
  3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) U) (P 1 3 3 0 2 (P 2 2 2 0 0 (P 1 2 2 0 1 (P 0 2 1 0 1 (P 0
  1 0 0 1 U U) U) U) U) U))))) (P 1 3 7 0 4 (P 0 3 2 4 2 (P 2 3 0 3 2 (P 0 2 0 2 2 (P 2 2 0 1 2 (P
  1 2 0 1 1 (P 1 1 0 1 0 U U) U) U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U)
  U) (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U))) (P 2 3 3 0 4 (P 0 3 0 4 2 (P 0 2 0 2 2 (P
  1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0 0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1
  0 0 1 U U) U) U) U)) (P 0 3 1 5 1 (P 1 2 1 1 1 (P 2 3 1 1 3 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1
  0 U U) U) U) U) U) (P 2 3 0 3 1 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) U)))) (P 0 3 6 2 1 (P 1 3 3 5
  0 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 3 2 0 (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1
  1 0 (P 1 1 0 1 0 U U) U) U) U) U)) (P 2 3 2 2 2 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0
  1 0 U U) U) U) (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U)) (P 2 3 1 5 1 (P 0 2 1 1 1 (P 1
  3 1 3 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U) U) U))) (P 2 3 3 4 3 (P 1 3 0 3 6
  (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)) (P 0 3 1 1 5
  (P 2 2 1 1 1 (P 1 3 1 1 3 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) U) U) (P 1 2 1 1 1
  (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U)
  U)))) (P 1 3 2 2 6 (P 0 3 1 4 2 (P 2 3 1 3 2 (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0
  U U) U) U) U) U) (P 2 3 0 3 1 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) U)) (P 0 2 1 1 2 (P 2 2 0 3 1 (P
  1 2 0 2 1 (P 0 1 0 0 1 U U) (P 2 1 0 1 0 U U)) (P 1 2 0 2 1 (P 0 1 0 0 1 U U) (P 0 1 0 0 1 U
  U))) (P 0 2 1 2 1 (P 1 2 0 3 1 (P 2 2 0 2 1 (P 0 1 0 1 0 U U) (P 1 1 0 1 0 U U)) (P 2 2 0 2 1 (P
  0 1 0 1 0 U U) (P 0 1 0 1 0 U U))) (P 2 2 0 3 1 (P 1 2 0 2 1 (P 0 1 0 0 1 U U) (P 2 1 0 1 0 U
  U)) (P 1 2 0 2 1 (P 0 1 0 0 1 U U) (P 0 1 0 0 1 U U)))))))))

theorem cABar10Base : Fills 9 10 10 30 6 0 4 :=
  check_sound dABar10Base _ _ _ _ _ _ _ (by decide +kernel)

def dZBar10Base : Der :=
  P 0 3 0 10 9 (P 2 3 0 9 3 (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U) (P 1 3 0 3 3 (P 1 2 0 3
  1 (P 0 2 0 3 0 W U) U) (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U))) (P 1 3 0 7 3 (P 2 3 0 3 3 (P 2 2 0 3
  1 (P 0 2 0 0 3 W U) U) (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U)
  U) U) U)) (P 2 3 0 6 3 (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U) (P 1 2 0 3 1 (P 0 2 0 3 0
  W U) U)) (P 1 3 0 4 3 (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U)
  U) U) U) (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) U)))))
  (P 2 3 0 9 8 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 3 0 3 3 (P 0 2 0 1
  3 (P 2 2 0 3 0 W U) U) U)) (P 0 3 0 3 6 (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) (P 1 2 0
  1 3 (P 2 2 0 0 3 W U) U)) (P 1 3 0 3 3 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) U) (P 0 3
  0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) U)))) (P 1 2 0 4 5 (P 2 3 0 2 7 (P 0 3 0 3 2 (P 0 2 0 1
  2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) (P 0 3 0 3 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U)
  U) U) U)) (P 0 3 0 5 2 (P 2 3 0 2 3 (P 2 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 2 2
  0 1 3 (P 0 2 0 2 1 (P 1 1 0 0 1 U U) (P 2 1 0 0 1 U U)) (P 0 2 0 2 1 (P 1 1 0 0 1 U U) (P 2 1 0
  0 1 U U))))) (P 2 3 0 7 8 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 3 0 3
  3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) U)) (P 0 3 0 3 4 (P 1 3 0 2 4 (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0
  2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) U) (P 1 2 0 2 2 (P 0 3 0 3 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1
  0 0 1 U U) U) U) U) (P 0 3 0 3 2 (P 0 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 0 1 U U) U) U) U)))) (P 1 3
  0 6 3 (P 0 3 0 6 0 (P 2 3 0 3 6 (P 1 2 0 2 0 (P 0 2 0 4 0 (P 2 2 0 2 2 (P 1 1 0 1 0 U U) U) U)
  U) U) (P 0 3 0 2 3 (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U)
  U) U) U)) (P 0 3 0 4 5 (P 2 2 0 2 2 (P 1 3 0 2 3 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U)
  U) U) (P 1 3 0 2 3 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U)) (P 2 2 0 2 3 (P 1 2 0 1
  3 (P 0 2 0 1 2 (P 2 1 0 0 1 U U) (P 1 1 0 0 1 U U)) (P 0 2 0 1 2 (P 2 1 0 0 1 U U) (P 1 1 0 0 1
  U U))) (P 1 2 0 1 3 (P 0 2 0 1 2 (P 2 1 0 0 1 U U) (P 1 1 0 0 1 U U)) (P 0 2 0 1 2 (P 2 1 0 0 1
  U U) (P 1 1 0 0 1 U U)))))))))

theorem cZBar10Base : Fills 10 9 10 0 30 36 28 :=
  check_sound dZBar10Base _ _ _ _ _ _ _ (by decide +kernel)

def dPlate9910 : Der :=
  P 2 3 0 9 9 (P 0 3 0 3 9 (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) (P 1 3 0 3 3 (P 1 2 0 1
  3 (P 2 2 0 0 3 W U) U) (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U))) (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1
  3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)) (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3
  (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W
  U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U))))) (P 0 3 0 7 9 (P 1 3 0 7 3 (P 2 3 0 3 3 (P 2 2 0 3 1
  (P 0 2 0 0 3 W U) U) (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U)
  U) U)) (P 2 3 0 6 3 (P 1 3 0 3 3 (P 1 2 0 3 1 (P 0 2 0 3 0 W U) U) (P 1 2 0 3 1 (P 0 2 0 3 0 W
  U) U)) (P 1 3 0 4 3 (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U)
  U) U) (P 2 3 0 4 2 (P 2 2 0 2 2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) U)))) (P 1
  3 0 7 6 (P 2 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 3 1 (P 1 2 0 3 0 W
  U) U)) (P 0 3 0 4 3 (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U)
  U) U) (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) U))) (P 2 3
  0 6 6 (P 1 3 0 3 6 (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U)
  U)) (P 0 3 0 3 3 (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) U))) (P 1 3 0
  4 6 (P 0 3 0 4 3 (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U)
  U) (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) U)) (P 0 3 0 4
  3 (P 2 3 0 2 4 (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) U) (P 2 3 0 2 4
  (P 2 2 0 2 2 (P 1 2 0 2 1 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) U) U) U))))))

theorem cPlate9910 : Fills 9 9 10 0 30 30 27 :=
  check_sound dPlate9910 _ _ _ _ _ _ _ (by decide +kernel)

def dCube10 : Der :=
  P 0 3 11 0 0 (P 1 3 3 8 0 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 0 3 3 (P 2 2 0 3
  1 (P 0 2 0 0 3 W U) U) (P 2 3 3 2 0 (P 0 2 2 0 0 (P 2 2 2 1 0 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U)
  U) U) U))) (P 2 3 2 6 1 (P 1 3 1 3 2 (P 0 2 1 1 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U)
  U) U) (P 1 3 1 3 2 (P 0 2 1 1 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U) U)) (P 2 3
  3 4 1 (P 1 3 1 2 2 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U) (P 1 3 1 2
  2 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U) U)) (P 1 3 2 2 2 (P 2 2 1 1
  1 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U)
  U) U)) (P 1 3 1 5 1 (P 0 2 1 1 1 (P 2 3 1 3 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U)
  U) U) U))))) (P 1 3 9 0 0 (P 2 3 3 0 4 (P 0 3 0 3 3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 1
  3 (P 2 2 0 3 0 W U) (P 2 2 2 0 0 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U))) (P 2 3 3 0 4 (P 0 3 0 3
  3 (P 0 2 0 3 1 (P 1 2 0 3 0 W U) U) (P 0 2 0 1 3 (P 2 2 0 3 0 W U) (P 2 2 2 0 0 (P 1 2 1 0 1 (P
  1 1 0 0 1 U U) U) U))) (P 0 3 2 3 2 (P 2 2 1 1 1 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U)
  U) (P 1 2 0 0 3 W U)) (P 2 2 0 2 2 (P 0 3 0 2 3 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U)
  U) U) (P 0 2 0 2 2 (P 1 2 0 1 1 (P 1 1 0 1 0 U U) U) (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U)))))) (P 2
  3 6 2 2 (P 0 3 3 1 3 (P 1 3 1 2 2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U)
  U) (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) (P 0 2 0 3 0 W U))) (P 1 3 2 2
  2 (P 0 2 1 1 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2
  1 0 1 0 U U) U) U)) (P 1 3 1 1 5 (P 2 2 1 1 1 (P 0 3 1 1 3 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0
  1 U U) U) U) U) U) U))) (P 0 3 4 3 3 (P 1 3 2 4 2 (P 2 3 0 2 3 (P 1 2 0 2 2 (P 2 2 0 2 1 (P 0 2
  0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 2 2 1 1 1 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U)
  (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U))) (P 2 3 1 6 1 (P 0 2 0 1 2 (P 2 2 0 4 1 (P 1
  2 0 2 1 (P 0 1 0 0 1 U U) (P 0 1 0 0 1 U U)) U) U) (P 1 2 0 2 2 (P 2 3 0 2 3 (P 2 2 0 2 1 (P 0 2
  0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 2 2 0 2 2 (P 0 2 0 1 1 (P 0 1 0 0 1 U U) U) (P 0 2 1 1 0 (P
  0 1 0 1 0 U U) U))))) (P 1 3 3 5 1 (P 2 3 2 2 2 (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0
  1 0 U U) U) U) (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U)) (P 2 3 1 1 5 (P 1 2 1 1 1 (P 0
  3 1 3 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) U) U)) (P 2 3 1 4 3 (P 0 3 0 3 3 (P
  1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) U) U) (P 0 2 0 2 3 (P 2 2 0 3 1 (P 1 2 0 2 1 (P 0 1
  0 0 1 U U) (P 2 1 0 1 0 U U)) (P 1 2 0 2 1 (P 0 1 0 0 1 U U) (P 2 1 0 1 0 U U))) (P 1 3 1 4 0 (P
  2 2 0 2 2 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U)) U)))))))

theorem cCube10 : Fills 10 10 10 36 0 0 0 :=
  check_sound dCube10 _ _ _ _ _ _ _ (by decide +kernel)

def dCube9 : Der :=
  P 0 3 10 0 0 (P 1 3 3 7 0 (P 2 3 0 3 3 (P 2 2 0 3 1 (P 0 2 0 0 3 W U) U) (P 2 3 0 4 2 (P 2 2 0 2
  2 (P 0 2 0 2 1 (P 1 2 0 1 1 (P 1 1 0 0 1 U U) U) U) U) (P 1 2 2 0 0 (P 2 2 2 0 1 (P 0 2 1 1 0 (P
  0 1 0 1 0 U U) U) U) U))) (P 2 3 2 5 1 (P 1 3 1 3 2 (P 0 2 1 1 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2
  1 0 1 0 U U) U) U) U) (P 2 2 1 1 1 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) U)) (P 2 3
  2 5 1 (P 1 3 1 3 2 (P 0 2 1 1 1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 1 1
  1 (P 1 2 1 1 1 (P 0 2 1 0 1 (P 0 1 0 0 1 U U) U) U) U)) (P 1 3 1 2 2 (P 1 2 1 1 1 (P 2 2 1 1 1
  (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U) (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U)
  U) U) U))))) (P 1 3 7 3 0 (P 2 3 2 1 5 (P 0 3 1 3 2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2
  1 0 0 1 U U) U) U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U)) (P 2 3
  2 1 5 (P 0 3 1 3 2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P 2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) (P 2 2 1 1
  1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U)) (P 0 3 1 2 2 (P 0 2 1 1 1 (P 2 2 1 1 1
  (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U) (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U)
  U) U) U)))) (P 2 3 4 3 2 (P 0 3 1 2 5 (P 1 3 0 3 3 (P 1 2 0 1 3 (P 2 2 0 0 3 W U) U) (P 0 2 1 1
  1 (P 1 2 1 1 1 (P 2 2 1 1 0 (P 2 1 0 1 0 U U) U) U) U)) (P 1 3 0 2 4 (P 1 2 0 2 2 (P 2 2 0 2 1
  (P 0 2 0 1 1 (P 0 1 0 1 0 U U) U) U) U) (P 0 2 2 0 0 (P 1 2 2 1 0 (P 2 2 1 1 0 (P 2 1 0 1 0 U U)
  U) U) U))) (P 1 3 4 3 2 (P 0 3 2 5 1 (P 2 3 1 2 3 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1
  0 1 0 U U) U) U) U) (P 0 2 1 1 1 (P 2 2 1 1 1 (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U)) (P 2 3 1
  2 3 (P 1 2 1 1 1 (P 2 2 1 1 1 (P 0 2 1 1 0 (P 0 1 0 1 0 U U) U) U) U) (P 0 2 1 1 1 (P 2 2 1 1 1
  (P 1 2 1 1 0 (P 1 1 0 1 0 U U) U) U) U))) (P 2 3 2 1 5 (P 0 3 1 3 2 (P 1 2 1 1 1 (P 0 2 1 1 1 (P
  2 2 1 0 1 (P 2 1 0 0 1 U U) U) U) U) (P 2 2 1 1 1 (P 0 2 1 1 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U)
  U) U)) (P 0 3 0 4 2 (P 0 2 0 2 2 (P 1 2 0 1 2 (P 2 2 0 1 1 (P 2 1 0 1 0 U U) U) U) U) (P 2 2 2 0
  0 (P 0 2 2 0 1 (P 1 2 1 0 1 (P 1 1 0 0 1 U U) U) U) U))))))

theorem cCube9 : Fills 9 9 9 30 0 0 0 :=
  check_sound dCube9 _ _ _ _ _ _ _ (by decide +kernel)

end cells





section final

theorem ceilDiv_eq_of {a b s : ℕ} (hb : 0 < b) (h1 : a ≤ s * b) (h2 : s * b < a + b) :
    a ⌈/⌉ b = s := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)

theorem predicted_r2 (k : ℕ) : predicted (9 * k + 9 + 2) =
    27 * (k + 1) * (k + 1) + 6 * (k + 1) * 2 + 2 * (k + 1) + 2 := by
  have hb : 3 * (9 * k + 9 + 2) - 2 = 27 * k + 31 := by omega
  have hid : (27 * (k + 1) * (k + 1) + 6 * (k + 1) * 2 + 2 * (k + 1) + 2) * (27 * k + 31) =
      (9 * k + 9 + 2) ^ 3 + (2 * k + 2) := by ring
  show (9 * k + 9 + 2) ^ 3 ⌈/⌉ (3 * (9 * k + 9 + 2) - 2) = _
  rw [hb]
  exact ceilDiv_eq_of (by omega) (by rw [hid]; omega) (by rw [hid]; omega)

theorem predicted_r3 (k : ℕ) : predicted (9 * k + 9 + 3) =
    27 * (k + 1) * (k + 1) + 6 * (k + 1) * 3 + 2 * (k + 1) + 4 := by
  have hb : 3 * (9 * k + 9 + 3) - 2 = 27 * k + 34 := by omega
  have hid : (27 * (k + 1) * (k + 1) + 6 * (k + 1) * 3 + 2 * (k + 1) + 4) * (27 * k + 34) =
      (9 * k + 9 + 3) ^ 3 + (5 * k + 6) := by ring
  show (9 * k + 9 + 3) ^ 3 ⌈/⌉ (3 * (9 * k + 9 + 3) - 2) = _
  rw [hb]
  exact ceilDiv_eq_of (by omega) (by rw [hid]; omega) (by rw [hid]; omega)

theorem predicted_r4 (k : ℕ) : predicted (9 * k + 9 + 4) =
    27 * (k + 1) * (k + 1) + 6 * (k + 1) * 4 + 2 * (k + 1) + 7 := by
  have hb : 3 * (9 * k + 9 + 4) - 2 = 27 * k + 37 := by omega
  have hid : (27 * (k + 1) * (k + 1) + 6 * (k + 1) * 4 + 2 * (k + 1) + 7) * (27 * k + 37) =
      (9 * k + 9 + 4) ^ 3 + (17 * k + 23) := by ring
  show (9 * k + 9 + 4) ^ 3 ⌈/⌉ (3 * (9 * k + 9 + 4) - 2) = _
  rw [hb]
  exact ceilDiv_eq_of (by omega) (by rw [hid]; omega) (by rw [hid]; omega)

theorem predicted_r5 (k : ℕ) : predicted (9 * k + 9 + 5) =
    27 * (k + 1) * (k + 1) + 6 * (k + 1) * 5 + 2 * (k + 1) + 10 := by
  have hb : 3 * (9 * k + 9 + 5) - 2 = 27 * k + 40 := by omega
  have hid : (27 * (k + 1) * (k + 1) + 6 * (k + 1) * 5 + 2 * (k + 1) + 10) * (27 * k + 40) =
      (9 * k + 9 + 5) ^ 3 + (11 * k + 16) := by ring
  show (9 * k + 9 + 5) ^ 3 ⌈/⌉ (3 * (9 * k + 9 + 5) - 2) = _
  rw [hb]
  exact ceilDiv_eq_of (by omega) (by rw [hid]; omega) (by rw [hid]; omega)

theorem predicted_r6 (k : ℕ) : predicted (9 * k + 9 + 6) =
    27 * (k + 1) * (k + 1) + 6 * (k + 1) * 6 + 2 * (k + 1) + 14 := by
  have hb : 3 * (9 * k + 9 + 6) - 2 = 27 * k + 43 := by omega
  have hid : (27 * (k + 1) * (k + 1) + 6 * (k + 1) * 6 + 2 * (k + 1) + 14) * (27 * k + 43) =
      (9 * k + 9 + 6) ^ 3 + (14 * k + 22) := by ring
  show (9 * k + 9 + 6) ^ 3 ⌈/⌉ (3 * (9 * k + 9 + 6) - 2) = _
  rw [hb]
  exact ceilDiv_eq_of (by omega) (by rw [hid]; omega) (by rw [hid]; omega)

theorem predicted_r7 (k : ℕ) : predicted (9 * k + 9 + 7) =
    27 * (k + 1) * (k + 1) + 6 * (k + 1) * 7 + 2 * (k + 1) + 19 := by
  have hb : 3 * (9 * k + 9 + 7) - 2 = 27 * k + 46 := by omega
  have hid : (27 * (k + 1) * (k + 1) + 6 * (k + 1) * 7 + 2 * (k + 1) + 19) * (27 * k + 46) =
      (9 * k + 9 + 7) ^ 3 + (26 * k + 44) := by ring
  show (9 * k + 9 + 7) ^ 3 ⌈/⌉ (3 * (9 * k + 9 + 7) - 2) = _
  rw [hb]
  exact ceilDiv_eq_of (by omega) (by rw [hid]; omega) (by rw [hid]; omega)

theorem predicted_r8 (k : ℕ) : predicted (9 * k + 9 + 8) =
    27 * (k + 1) * (k + 1) + 6 * (k + 1) * 8 + 2 * (k + 1) + 24 := by
  have hb : 3 * (9 * k + 9 + 8) - 2 = 27 * k + 49 := by omega
  have hid : (27 * (k + 1) * (k + 1) + 6 * (k + 1) * 8 + 2 * (k + 1) + 24) * (27 * k + 49) =
      (9 * k + 9 + 8) ^ 3 + (20 * k + 36) := by ring
  show (9 * k + 9 + 8) ^ 3 ⌈/⌉ (3 * (9 * k + 9 + 8) - 2) = _
  rw [hb]
  exact ceilDiv_eq_of (by omega) (by rw [hid]; omega) (by rw [hid]; omega)

theorem predicted_r9 (k : ℕ) : predicted (9 * k + 9 + 9) =
    27 * (k + 1) * (k + 1) + 6 * (k + 1) * 9 + 2 * (k + 1) + 30 := by
  have hb : 3 * (9 * k + 9 + 9) - 2 = 27 * k + 52 := by omega
  have hid : (27 * (k + 1) * (k + 1) + 6 * (k + 1) * 9 + 2 * (k + 1) + 30) * (27 * k + 52) =
      (9 * k + 9 + 9) ^ 3 + (23 * k + 44) := by ring
  show (9 * k + 9 + 9) ^ 3 ⌈/⌉ (3 * (9 * k + 9 + 9) - 2) = _
  rw [hb]
  exact ceilDiv_eq_of (by omega) (by rw [hid]; omega) (by rw [hid]; omega)

theorem predicted_r1 (j : ℕ) : predicted (9 * j + 19) =
    27 * (j + 1) * (j + 1) + 62 * (j + 1) + 36 := by
  have hb : 3 * (9 * j + 19) - 2 = 27 * j + 55 := by omega
  have hid : (27 * (j + 1) * (j + 1) + 62 * (j + 1) + 36) * (27 * j + 55) =
      (9 * j + 19) ^ 3 + (8 * j + 16) := by ring
  show (9 * j + 19) ^ 3 ⌈/⌉ (3 * (9 * j + 19) - 2) = _
  rw [hb]
  exact ceilDiv_eq_of (by omega) (by rw [hid]; omega) (by rw [hid]; omega)



theorem bar (m : ℕ) : Fills 9 (m + 9) 9 27 (3 * m + 2) 0 (3 * m + 4) :=
  bar_all cBar9 cBar10 cBar11 cZP99 m

theorem fills_ge_nine (n : ℕ) (hn : 9 ≤ n) : Fills n n n (predicted n) 0 0 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 9 ∧ n = 9 * q + r :=
    ⟨n / 9, n % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 9).symm⟩
  interval_cases r
  · obtain rfl | hq : q = 1 ∨ 2 ≤ q := by omega
    · exact cCube9.cast rfl rfl rfl (by decide) rfl rfl rfl
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
      exact (cube_uniform bar cZ29 9 30 26 rfl cSpHead9 cSRBase9 cSRPlate9 cZCss9 cQSS9 k).cast (by omega) (by omega) (by omega)
        (by rw [show 9 * (k + 2) + 0 = 9 * k + 9 + 9 by omega, predicted_r9]) rfl rfl rfl
  · obtain rfl | hq : q = 1 ∨ 2 ≤ q := by omega
    · exact cCube10.cast rfl rfl rfl (by decide) rfl rfl rfl
    · obtain ⟨j, rfl⟩ : ∃ j, q = j + 2 := ⟨q - 2, by omega⟩
      exact (cube_one bar cSlab9Base cZeroBarBase cSRPlate9 cABar10Base cZBar10Base cPlate9910
        cCube10 j).cast (by omega) (by omega) (by omega)
        (by rw [show 9 * (j + 2) + 1 = 9 * j + 19 by omega, predicted_r1]) rfl rfl rfl
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    exact (cube_uniform bar cZ29 2 2 5 rfl cSpHead2 cSRBase2 cSRPlate2 cZCss2 cQSS2 k).cast (by omega) (by omega) (by omega)
      (by rw [show 9 * (k + 1) + 2 = 9 * k + 9 + 2 by omega, predicted_r2]) rfl rfl rfl
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    exact (cube_uniform bar cZ29 3 4 8 rfl cSpHead3 cSRBase3 cSRPlate3 cZCss3 cQSS3 k).cast (by omega) (by omega) (by omega)
      (by rw [show 9 * (k + 1) + 3 = 9 * k + 9 + 3 by omega, predicted_r3]) rfl rfl rfl
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    exact (cube_uniform bar cZ29 4 7 11 rfl cSpHead4 cSRBase4 cSRPlate4 cZCss4 cQSS4 k).cast (by omega) (by omega) (by omega)
      (by rw [show 9 * (k + 1) + 4 = 9 * k + 9 + 4 by omega, predicted_r4]) rfl rfl rfl
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    exact (cube_uniform bar cZ29 5 10 14 rfl cSpHead5 cSRBase5 cSRPlate5 cZCss5 cQSS5 k).cast (by omega) (by omega) (by omega)
      (by rw [show 9 * (k + 1) + 5 = 9 * k + 9 + 5 by omega, predicted_r5]) rfl rfl rfl
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    exact (cube_uniform bar cZ29 6 14 17 rfl cSpHead6 cSRBase6 cSRPlate6 cZCss6 cQSS6 k).cast (by omega) (by omega) (by omega)
      (by rw [show 9 * (k + 1) + 6 = 9 * k + 9 + 6 by omega, predicted_r6]) rfl rfl rfl
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    exact (cube_uniform bar cZ29 7 19 20 rfl cSpHead7 cSRBase7 cSRPlate7 cZCss7 cQSS7 k).cast (by omega) (by omega) (by omega)
      (by rw [show 9 * (k + 1) + 7 = 9 * k + 9 + 7 by omega, predicted_r7]) rfl rfl rfl
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    exact (cube_uniform bar cZ29 8 24 23 rfl cSpHead8 cSRBase8 cSRPlate8 cZCss8 cQSS8 k).cast (by omega) (by omega) (by omega)
      (by rw [show 9 * (k + 1) + 8 = 9 * k + 9 + 8 by omega, predicted_r8]) rfl rfl rfl

theorem fills_ge_seven (m : ℕ) (hm : 7 ≤ m) : Fills m m m (m * m * m ⌈/⌉ (m + m + m - 2)) 0 0 0 := by
  have heq : m * m * m ⌈/⌉ (m + m + m - 2) = predicted m := by
    unfold predicted
    rw [show m * m * m = m ^ 3 by ring, show m + m + m - 2 = 3 * m - 2 by omega]
  rw [heq]
  by_cases h9 : 9 ≤ m
  · exact fills_ge_nine m h9
  · interval_cases m
    · exact c7_3.cast rfl rfl rfl (by decide) rfl rfl rfl
    · exact c8_10.cast rfl rfl rfl (by decide) rfl rfl rfl

end final

end OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hm
  exact OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H1.fills_iff_spans.mp
    (OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H1.fills_ge_seven m hm)
