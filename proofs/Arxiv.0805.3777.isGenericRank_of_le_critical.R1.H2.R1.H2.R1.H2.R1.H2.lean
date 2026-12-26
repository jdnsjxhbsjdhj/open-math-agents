import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Proof of H2: complex tangent spanning for the six eight-slice seeds m in {9, 10, 15, 16, 33, 34}. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H2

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

private theorem m9_1 : Fills 8 4 4 4 0 8 10 :=
  check_sound (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m9_2 : Fills 8 5 4 8 0 4 5 :=
  check_sound (Der.P 0 4 4 0 5 (Der.P 1 2 2 2 1 (Der.P 2 2 1 1 1 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 1 1 1 (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 2 1 0 (Der.P 2 2 0 1 4 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 0 2 1 1 0 (Der.P 1 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 4 (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 0 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m9_3 : Fills 8 9 4 12 0 0 15 :=
  (Fills.splitB (y := 0) (m9_1.cast rfl rfl rfl rfl rfl (by omega) rfl) (m9_2.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m9_4 : Fills 8 4 5 5 0 10 9 :=
  check_sound (Der.P 0 4 2 4 6 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 1 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 2 1 0 (Der.P 0 2 0 3 0 Der.W (Der.P 2 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m9_5 : Fills 8 5 5 10 0 5 3 :=
  check_sound (Der.P 0 4 5 2 2 (Der.P 2 2 2 3 0 (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) (Der.P 2 2 2 1 2 (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 1 2 1 (Der.P 0 2 0 3 0 Der.W (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m9_6 : Fills 8 9 5 15 0 0 12 :=
  (Fills.splitB (y := 0) (m9_4.cast rfl rfl rfl rfl rfl (by omega) rfl) (m9_5.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m9_7 : Fills 8 9 9 27 0 0 0 :=
  (Fills.splitC (z := 0) (m9_3.cast rfl rfl rfl rfl rfl rfl (by omega)) (m9_6.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m10_8 : Fills 2 10 10 8 23 0 0 :=
  check_sound (Der.P 2 5 4 12 0 (Der.P 1 5 2 6 2 (Der.P 2 2 1 2 1 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 1 2 1 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) (Der.P 1 5 2 6 2 (Der.P 2 2 1 2 1 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 1 1 1 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m10_9 : Fills 6 10 4 8 6 0 15 :=
  check_sound (Der.P 1 5 4 2 9 (Der.P 0 3 2 0 7 (Der.P 1 2 2 2 1 (Der.P 2 2 1 1 0 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 1 1 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 1 1 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 2 0 Der.U (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) (Der.P 0 3 2 2 3 (Der.P 1 2 1 1 2 (Der.P 2 2 0 0 3 Der.W (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 1 0 2 0 Der.U (Der.P 2 2 0 4 0 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 1 1 2 (Der.P 2 2 0 0 3 Der.W (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 1 0 2 0 Der.U (Der.P 2 2 0 4 0 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m10_10 : Fills 6 4 6 6 1 9 3 :=
  check_sound (Der.P 2 2 2 1 2 (Der.P 0 2 1 1 1 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 3 2 4 2 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m10_11 : Fills 6 6 6 9 1 6 5 :=
  check_sound (Der.P 2 3 3 0 6 (Der.P 1 3 3 0 2 (Der.P 0 3 3 2 0 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 0 3 6 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))))) (Der.P 1 3 3 0 5 (Der.P 0 3 3 2 0 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.W))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m10_12 : Fills 6 10 6 15 2 0 8 :=
  (Fills.splitB (y := 0) (m10_10.cast rfl rfl rfl rfl rfl (by omega) rfl) (m10_11.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m10_13 : Fills 6 10 10 23 8 0 0 :=
  (Fills.splitC (z := 0) (m10_9.cast rfl rfl rfl rfl rfl rfl (by omega)) (m10_12.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m10_14 : Fills 8 10 10 31 0 0 0 :=
  (Fills.splitA (x := 0) (m10_8.cast rfl rfl rfl rfl (by omega) rfl rfl) (m10_13.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m15_15 : Fills 4 6 6 4 4 6 6 :=
  check_sound (Der.P 2 3 2 2 3 (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_16 : Fills 4 6 6 4 4 6 6 :=
  check_sound (Der.P 2 3 2 2 3 (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_17 : Fills 8 6 6 8 0 12 12 :=
  (Fills.splitA (x := 0) (m15_15.cast rfl rfl rfl rfl (by omega) rfl rfl) (m15_16.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m15_18 : Fills 8 3 6 4 0 16 6 :=
  check_sound (Der.P 0 4 2 8 3 (Der.P 2 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_19 : Fills 4 6 6 4 4 6 6 :=
  check_sound (Der.P 2 3 2 2 3 (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_20 : Fills 4 6 6 4 4 6 6 :=
  check_sound (Der.P 2 3 2 2 3 (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_21 : Fills 8 6 6 8 0 12 12 :=
  (Fills.splitA (x := 0) (m15_19.cast rfl rfl rfl rfl (by omega) rfl rfl) (m15_20.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m15_22 : Fills 8 9 6 12 0 8 18 :=
  (Fills.splitB (y := 8) (m15_18.cast rfl rfl rfl rfl rfl (by omega) rfl) (m15_21.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m15_23 : Fills 8 15 6 20 0 0 30 :=
  (Fills.splitB (y := 0) (m15_17.cast rfl rfl rfl rfl rfl (by omega) rfl) (m15_22.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m15_24 : Fills 4 7 4 2 3 2 15 :=
  check_sound (Der.P 1 3 0 0 9 (Der.P 2 2 0 0 2 (Der.P 0 2 0 0 6 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 6 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 1 0 1 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_25 : Fills 4 7 4 3 2 7 4 :=
  check_sound (Der.P 1 3 1 1 2 (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 0 6 (Der.P 1 2 0 0 2 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_26 : Fills 8 7 4 5 0 9 19 :=
  (Fills.splitA (x := 0) (m15_24.cast rfl rfl rfl rfl (by omega) rfl rfl) (m15_25.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m15_27 : Fills 4 7 5 4 4 4 8 :=
  check_sound (Der.P 1 3 2 3 2 (Der.P 2 2 1 2 1 (Der.P 0 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_28 : Fills 4 7 5 4 4 4 8 :=
  check_sound (Der.P 1 3 2 3 2 (Der.P 2 2 1 2 1 (Der.P 0 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_29 : Fills 8 7 5 8 0 8 16 :=
  (Fills.splitA (x := 0) (m15_27.cast rfl rfl rfl rfl (by omega) rfl rfl) (m15_28.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m15_30 : Fills 8 7 9 13 0 17 11 :=
  (Fills.splitC (z := 11) (m15_26.cast rfl rfl rfl rfl rfl rfl (by omega)) (m15_29.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m15_31 : Fills 8 4 4 4 0 9 9 :=
  check_sound (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_32 : Fills 8 4 4 4 0 9 9 :=
  check_sound (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_33 : Fills 8 8 4 8 0 5 18 :=
  (Fills.splitB (y := 5) (m15_31.cast rfl rfl rfl rfl rfl (by omega) rfl) (m15_32.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m15_34 : Fills 8 4 5 2 0 15 14 :=
  check_sound (Der.P 0 4 0 8 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_35 : Fills 8 4 5 7 0 10 3 :=
  check_sound (Der.P 0 4 4 6 0 (Der.P 2 2 2 1 2 (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 1 1 1 (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 2 3 (Der.P 1 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 2 0 2 (Der.P 0 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 3 0 Der.W (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m15_36 : Fills 8 8 5 9 0 8 17 :=
  (Fills.splitB (y := 8) (m15_34.cast rfl rfl rfl rfl rfl (by omega) rfl) (m15_35.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m15_37 : Fills 8 8 9 17 0 13 9 :=
  (Fills.splitC (z := 9) (m15_33.cast rfl rfl rfl rfl rfl rfl (by omega)) (m15_36.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m15_38 : Fills 8 15 9 30 0 0 20 :=
  (Fills.splitB (y := 0) (m15_30.cast rfl rfl rfl rfl rfl (by omega) rfl) (m15_37.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m15_39 : Fills 8 15 15 50 0 0 0 :=
  (Fills.splitC (z := 0) (m15_23.cast rfl rfl rfl rfl rfl rfl (by omega)) (m15_38.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m16_40 : Fills 8 4 4 4 0 9 9 :=
  check_sound (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_41 : Fills 8 4 4 4 0 9 9 :=
  check_sound (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_42 : Fills 8 8 4 8 0 5 18 :=
  (Fills.splitB (y := 5) (m16_40.cast rfl rfl rfl rfl rfl (by omega) rfl) (m16_41.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m16_43 : Fills 8 4 4 4 0 10 8 :=
  check_sound (Der.P 0 4 2 5 4 (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_44 : Fills 8 4 4 3 0 11 11 :=
  check_sound (Der.P 0 4 2 6 4 (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_45 : Fills 8 8 4 7 0 7 19 :=
  (Fills.splitB (y := 7) (m16_43.cast rfl rfl rfl rfl rfl (by omega) rfl) (m16_44.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m16_46 : Fills 8 8 8 15 0 12 11 :=
  (Fills.splitC (z := 11) (m16_42.cast rfl rfl rfl rfl rfl rfl (by omega)) (m16_45.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m16_47 : Fills 8 8 4 4 0 11 24 :=
  check_sound (Der.P 1 4 2 0 12 (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_48 : Fills 8 8 4 8 0 4 20 :=
  check_sound (Der.P 1 4 4 0 10 (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_49 : Fills 8 8 8 12 0 15 16 :=
  (Fills.splitC (z := 16) (m16_47.cast rfl rfl rfl rfl rfl rfl (by omega)) (m16_48.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m16_50 : Fills 8 16 8 27 0 0 27 :=
  (Fills.splitB (y := 0) (m16_46.cast rfl rfl rfl rfl rfl (by omega) rfl) (m16_49.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m16_51 : Fills 8 4 4 4 0 9 9 :=
  check_sound (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_52 : Fills 8 4 4 4 0 9 9 :=
  check_sound (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_53 : Fills 8 8 4 8 0 5 18 :=
  (Fills.splitB (y := 5) (m16_51.cast rfl rfl rfl rfl rfl (by omega) rfl) (m16_52.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m16_54 : Fills 8 4 4 4 0 10 8 :=
  check_sound (Der.P 0 4 2 5 4 (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_55 : Fills 8 4 4 3 0 11 11 :=
  check_sound (Der.P 0 4 2 6 4 (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_56 : Fills 8 8 4 7 0 7 19 :=
  (Fills.splitB (y := 7) (m16_54.cast rfl rfl rfl rfl rfl (by omega) rfl) (m16_55.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m16_57 : Fills 8 8 8 15 0 12 11 :=
  (Fills.splitC (z := 11) (m16_53.cast rfl rfl rfl rfl rfl rfl (by omega)) (m16_56.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m16_58 : Fills 8 8 4 4 0 11 24 :=
  check_sound (Der.P 1 4 2 0 12 (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_59 : Fills 8 8 4 8 0 4 20 :=
  check_sound (Der.P 1 4 4 0 10 (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m16_60 : Fills 8 8 8 12 0 15 16 :=
  (Fills.splitC (z := 16) (m16_58.cast rfl rfl rfl rfl rfl rfl (by omega)) (m16_59.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m16_61 : Fills 8 16 8 27 0 0 27 :=
  (Fills.splitB (y := 0) (m16_57.cast rfl rfl rfl rfl rfl (by omega) rfl) (m16_60.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m16_62 : Fills 8 16 16 54 0 0 0 :=
  (Fills.splitC (z := 0) (m16_50.cast rfl rfl rfl rfl rfl rfl (by omega)) (m16_61.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_63 : Fills 4 6 6 2 2 9 9 :=
  check_sound (Der.P 2 2 1 0 3 (Der.P 1 3 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 1 1 2 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_64 : Fills 4 6 6 2 2 9 9 :=
  check_sound (Der.P 2 2 1 0 3 (Der.P 1 3 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 1 1 2 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_65 : Fills 8 6 6 4 0 18 18 :=
  (Fills.splitA (x := 0) (m33_63.cast rfl rfl rfl rfl (by omega) rfl rfl) (m33_64.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m33_66 : Fills 8 3 6 2 0 20 9 :=
  check_sound (Der.P 0 4 1 9 5 (Der.P 2 3 0 0 6 (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_67 : Fills 4 6 6 2 2 9 9 :=
  check_sound (Der.P 2 2 1 0 3 (Der.P 1 3 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 1 1 2 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_68 : Fills 4 6 6 2 2 9 9 :=
  check_sound (Der.P 2 2 1 0 3 (Der.P 1 3 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 1 1 2 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_69 : Fills 8 6 6 4 0 18 18 :=
  (Fills.splitA (x := 0) (m33_67.cast rfl rfl rfl rfl (by omega) rfl rfl) (m33_68.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m33_70 : Fills 8 9 6 6 0 16 27 :=
  (Fills.splitB (y := 16) (m33_66.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_69.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_71 : Fills 8 15 6 10 0 12 45 :=
  (Fills.splitB (y := 12) (m33_65.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_70.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_72 : Fills 8 7 4 2 0 14 23 :=
  check_sound (Der.P 0 4 1 5 15 (Der.P 1 3 1 1 5 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 1 0 0 2 Der.U Der.W)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 1 0 0 2 Der.U Der.W)))) (Der.P 1 3 1 0 3 (Der.P 1 1 1 0 0 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_73 : Fills 2 7 5 1 5 4 4 :=
  check_sound (Der.P 1 3 0 0 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 3 0 Der.W (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_74 : Fills 6 7 5 5 1 7 15 :=
  check_sound (Der.P 1 3 2 1 6 (Der.P 0 3 1 5 3 (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 0 3 2 3 5 (Der.P 2 2 2 0 0 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 2 2 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 3 Der.W (Der.P 2 1 1 0 0 Der.U Der.W))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_75 : Fills 8 7 5 6 0 11 19 :=
  (Fills.splitA (x := 0) (m33_73.cast rfl rfl rfl rfl (by omega) rfl rfl) (m33_74.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m33_76 : Fills 8 7 9 8 0 25 17 :=
  (Fills.splitC (z := 17) (m33_72.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_75.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_77 : Fills 8 4 4 2 0 12 13 :=
  check_sound (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 1 0 3 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_78 : Fills 8 4 4 2 0 12 13 :=
  check_sound (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 1 0 3 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_79 : Fills 8 8 4 4 0 10 26 :=
  (Fills.splitB (y := 10) (m33_77.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_78.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_80 : Fills 8 2 5 2 0 17 4 :=
  check_sound (Der.P 0 4 1 6 3 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_81 : Fills 8 6 5 1 0 18 23 :=
  check_sound (Der.P 0 2 1 4 5 (Der.P 1 3 0 0 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 0 0 6 (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 2 1 0 0 3 Der.U (Der.P 1 2 0 0 7 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) Der.W) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_82 : Fills 8 8 5 3 0 16 27 :=
  (Fills.splitB (y := 16) (m33_80.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_81.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_83 : Fills 8 8 9 7 0 26 23 :=
  (Fills.splitC (z := 23) (m33_79.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_82.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_84 : Fills 8 15 9 15 0 18 40 :=
  (Fills.splitB (y := 18) (m33_76.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_83.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_85 : Fills 8 15 15 25 0 30 30 :=
  (Fills.splitC (z := 30) (m33_71.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_84.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_86 : Fills 8 4 7 2 0 23 14 :=
  check_sound (Der.P 0 4 0 12 8 (Der.P 2 3 0 1 5 (Der.P 2 1 0 0 2 Der.U (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 3 0 0 6 (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_87 : Fills 4 5 7 2 4 8 8 :=
  check_sound (Der.P 2 3 1 2 3 (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 1 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_88 : Fills 4 5 7 4 2 11 3 :=
  check_sound (Der.P 2 3 3 2 2 (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_89 : Fills 8 5 7 6 0 19 11 :=
  (Fills.splitA (x := 0) (m33_87.cast rfl rfl rfl rfl (by omega) rfl rfl) (m33_88.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m33_90 : Fills 8 9 7 8 0 17 25 :=
  (Fills.splitB (y := 17) (m33_86.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_89.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_91 : Fills 8 4 8 4 0 26 10 :=
  check_sound (Der.P 2 4 2 0 13 (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_92 : Fills 8 5 2 2 0 4 17 :=
  check_sound (Der.P 0 4 1 1 11 (Der.P 1 2 0 0 6 (Der.P 0 2 0 0 4 (Der.P 2 1 0 0 0 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_93 : Fills 8 5 6 1 0 23 18 :=
  check_sound (Der.P 0 2 1 5 4 (Der.P 2 3 0 0 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 0 6 (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 1 0 0 3 Der.U (Der.P 2 2 0 0 7 (Der.P 0 3 0 4 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) Der.W) (Der.P 0 2 0 3 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_94 : Fills 8 5 8 3 0 27 16 :=
  (Fills.splitC (z := 16) (m33_92.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_93.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_95 : Fills 8 9 8 7 0 23 26 :=
  (Fills.splitB (y := 23) (m33_91.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_94.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_96 : Fills 8 9 15 15 0 40 18 :=
  (Fills.splitC (z := 18) (m33_90.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_95.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_97 : Fills 8 4 7 2 0 23 14 :=
  check_sound (Der.P 0 4 0 12 8 (Der.P 2 3 0 1 5 (Der.P 2 1 0 0 2 Der.U (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 3 0 0 6 (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_98 : Fills 4 5 7 2 4 8 8 :=
  check_sound (Der.P 2 3 1 2 3 (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 1 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_99 : Fills 4 5 7 4 2 11 3 :=
  check_sound (Der.P 2 3 3 2 2 (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_100 : Fills 8 5 7 6 0 19 11 :=
  (Fills.splitA (x := 0) (m33_98.cast rfl rfl rfl rfl (by omega) rfl rfl) (m33_99.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m33_101 : Fills 8 9 7 8 0 17 25 :=
  (Fills.splitB (y := 17) (m33_97.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_100.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_102 : Fills 8 4 8 4 0 26 10 :=
  check_sound (Der.P 2 4 2 0 13 (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_103 : Fills 8 5 2 2 0 4 17 :=
  check_sound (Der.P 0 4 1 1 11 (Der.P 1 2 0 0 6 (Der.P 0 2 0 0 4 (Der.P 2 1 0 0 0 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_104 : Fills 8 5 6 1 0 23 18 :=
  check_sound (Der.P 0 2 1 5 4 (Der.P 2 3 0 0 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 0 6 (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 1 0 0 3 Der.U (Der.P 2 2 0 0 7 (Der.P 0 3 0 4 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) Der.W) (Der.P 0 2 0 3 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_105 : Fills 8 5 8 3 0 27 16 :=
  (Fills.splitC (z := 16) (m33_103.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_104.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_106 : Fills 8 9 8 7 0 23 26 :=
  (Fills.splitB (y := 23) (m33_102.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_105.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_107 : Fills 8 9 15 15 0 40 18 :=
  (Fills.splitC (z := 18) (m33_101.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_106.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_108 : Fills 8 18 15 30 0 25 36 :=
  (Fills.splitB (y := 25) (m33_96.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_107.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_109 : Fills 8 33 15 55 0 0 66 :=
  (Fills.splitB (y := 0) (m33_85.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_108.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_110 : Fills 8 2 4 1 0 14 6 :=
  check_sound (Der.P 0 4 0 6 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_111 : Fills 8 6 4 1 0 14 23 :=
  check_sound (Der.P 0 2 1 3 5 (Der.P 1 3 0 0 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 6 (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 2 0 0 7 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) Der.W) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_112 : Fills 8 8 4 2 0 13 29 :=
  (Fills.splitB (y := 13) (m33_110.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_111.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_113 : Fills 8 2 4 1 0 14 6 :=
  check_sound (Der.P 0 4 0 6 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_114 : Fills 8 6 4 1 0 14 23 :=
  check_sound (Der.P 0 2 1 3 5 (Der.P 1 3 0 0 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 6 (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 2 0 0 7 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) Der.W) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_115 : Fills 8 8 4 2 0 13 29 :=
  (Fills.splitB (y := 13) (m33_113.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_114.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_116 : Fills 8 8 8 4 0 26 27 :=
  (Fills.splitC (z := 27) (m33_112.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_115.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_117 : Fills 8 8 4 4 0 11 24 :=
  check_sound (Der.P 1 4 2 0 12 (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_118 : Fills 8 8 4 4 0 11 24 :=
  check_sound (Der.P 1 4 2 0 12 (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_119 : Fills 8 8 8 8 0 22 20 :=
  (Fills.splitC (z := 20) (m33_117.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_118.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_120 : Fills 8 16 8 12 0 18 47 :=
  (Fills.splitB (y := 18) (m33_116.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_119.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_121 : Fills 8 4 5 3 0 15 11 :=
  check_sound (Der.P 0 4 2 6 6 (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_122 : Fills 8 4 5 3 0 15 11 :=
  check_sound (Der.P 0 4 2 6 6 (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_123 : Fills 8 8 5 6 0 12 22 :=
  (Fills.splitB (y := 12) (m33_121.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_122.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_124 : Fills 8 4 5 3 0 15 11 :=
  check_sound (Der.P 0 4 2 6 6 (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_125 : Fills 8 4 5 3 0 15 11 :=
  check_sound (Der.P 0 4 2 6 6 (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_126 : Fills 8 8 5 6 0 12 22 :=
  (Fills.splitB (y := 12) (m33_124.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_125.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_127 : Fills 8 8 10 12 0 24 16 :=
  (Fills.splitC (z := 16) (m33_123.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_126.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_128 : Fills 8 2 4 1 0 14 6 :=
  check_sound (Der.P 0 4 0 6 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_129 : Fills 8 6 4 1 0 14 23 :=
  check_sound (Der.P 0 2 1 3 5 (Der.P 1 3 0 0 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 6 (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 2 0 0 7 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) Der.W) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_130 : Fills 8 8 4 2 0 13 29 :=
  (Fills.splitB (y := 13) (m33_128.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_129.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_131 : Fills 8 4 6 2 0 19 14 :=
  check_sound (Der.P 0 4 1 11 6 (Der.P 2 2 1 0 3 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 1 0 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 2 2 0 0 3 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 1 0 0 2 Der.U Der.W)) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_132 : Fills 8 4 6 3 0 18 12 :=
  check_sound (Der.P 0 4 2 8 6 (Der.P 2 3 0 0 6 (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_133 : Fills 8 8 6 5 0 16 26 :=
  (Fills.splitB (y := 16) (m33_131.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_132.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_134 : Fills 8 8 10 7 0 29 24 :=
  (Fills.splitC (z := 24) (m33_130.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_133.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_135 : Fills 8 16 10 19 0 17 40 :=
  (Fills.splitB (y := 17) (m33_127.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_134.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_136 : Fills 8 16 18 31 0 35 28 :=
  (Fills.splitC (z := 28) (m33_120.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_135.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_137 : Fills 8 8 2 1 0 7 28 :=
  check_sound (Der.P 1 4 0 0 16 (Der.P 0 4 0 4 8 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 4 0 4 6 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_138 : Fills 8 9 2 1 0 7 32 :=
  check_sound (Der.P 1 4 0 0 16 (Der.P 0 4 0 4 8 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 4 0 4 8 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_139 : Fills 8 17 2 2 0 6 60 :=
  (Fills.splitB (y := 6) (m33_137.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_138.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_140 : Fills 8 4 4 0 0 16 16 :=
  check_sound (Der.P 0 4 0 8 8 (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_141 : Fills 8 4 4 2 0 14 11 :=
  check_sound (Der.P 0 4 0 7 7 (Der.P 0 2 0 4 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_142 : Fills 8 8 4 2 0 14 27 :=
  (Fills.splitB (y := 14) (m33_140.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_141.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_143 : Fills 8 4 4 2 0 11 14 :=
  check_sound (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_144 : Fills 8 4 4 4 0 9 9 :=
  check_sound (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_145 : Fills 8 8 4 6 0 7 23 :=
  (Fills.splitB (y := 7) (m33_143.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_144.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_146 : Fills 8 8 8 8 0 21 21 :=
  (Fills.splitC (z := 21) (m33_142.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_145.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_147 : Fills 8 4 4 0 0 16 16 :=
  check_sound (Der.P 0 4 0 8 8 (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_148 : Fills 8 4 4 2 0 14 11 :=
  check_sound (Der.P 0 4 0 7 7 (Der.P 0 2 0 4 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_149 : Fills 8 8 4 2 0 14 27 :=
  (Fills.splitB (y := 14) (m33_147.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_148.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_150 : Fills 8 4 4 2 0 11 14 :=
  check_sound (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_151 : Fills 8 4 4 4 0 9 9 :=
  check_sound (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_152 : Fills 8 8 4 6 0 7 23 :=
  (Fills.splitB (y := 7) (m33_150.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_151.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_153 : Fills 8 8 8 8 0 21 21 :=
  (Fills.splitC (z := 21) (m33_149.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_152.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_154 : Fills 8 8 16 16 0 42 13 :=
  (Fills.splitC (z := 13) (m33_146.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_153.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_155 : Fills 8 4 8 4 0 26 10 :=
  check_sound (Der.P 2 4 2 0 13 (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_156 : Fills 8 5 2 2 0 4 17 :=
  check_sound (Der.P 0 4 1 1 11 (Der.P 1 2 0 0 6 (Der.P 0 2 0 0 4 (Der.P 2 1 0 0 0 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_157 : Fills 8 5 6 1 0 23 18 :=
  check_sound (Der.P 0 2 1 5 4 (Der.P 2 3 0 0 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 0 6 (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 1 0 0 3 Der.U (Der.P 2 2 0 0 7 (Der.P 0 3 0 4 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) Der.W) (Der.P 0 2 0 3 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_158 : Fills 8 5 8 3 0 27 16 :=
  (Fills.splitC (z := 16) (m33_156.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_157.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_159 : Fills 8 9 8 7 0 23 26 :=
  (Fills.splitB (y := 23) (m33_155.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_158.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_160 : Fills 8 4 4 2 0 12 13 :=
  check_sound (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 1 0 3 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_161 : Fills 8 4 4 2 0 12 13 :=
  check_sound (Der.P 0 4 0 6 8 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 1 0 3 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_162 : Fills 8 4 8 4 0 24 11 :=
  (Fills.splitC (z := 11) (m33_160.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_161.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_163 : Fills 8 5 4 3 0 11 15 :=
  check_sound (Der.P 0 4 2 6 6 (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 1 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_164 : Fills 8 5 4 3 0 11 15 :=
  check_sound (Der.P 0 4 2 6 6 (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 1 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m33_165 : Fills 8 5 8 6 0 22 12 :=
  (Fills.splitC (z := 12) (m33_163.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_164.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_166 : Fills 8 9 8 10 0 18 23 :=
  (Fills.splitB (y := 18) (m33_162.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_165.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_167 : Fills 8 9 16 17 0 41 16 :=
  (Fills.splitC (z := 16) (m33_159.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_166.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_168 : Fills 8 17 16 33 0 25 29 :=
  (Fills.splitB (y := 25) (m33_154.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_167.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_169 : Fills 8 17 18 35 0 31 27 :=
  (Fills.splitC (z := 27) (m33_139.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_168.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m33_170 : Fills 8 33 18 66 0 0 55 :=
  (Fills.splitB (y := 0) (m33_136.cast rfl rfl rfl rfl rfl (by omega) rfl) (m33_169.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m33_171 : Fills 8 33 33 121 0 0 0 :=
  (Fills.splitC (z := 0) (m33_109.cast rfl rfl rfl rfl rfl rfl (by omega)) (m33_170.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m34ss_172 : Fills 4 8 4 0 16 0 16 :=
  check_sound (Der.P 1 4 0 8 8 (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_173 : Fills 4 8 4 2 11 0 14 :=
  check_sound (Der.P 1 4 0 6 8 (Der.P 2 2 0 3 1 (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 1 0 1 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_174 : Fills 4 8 8 2 27 0 14 :=
  (Fills.splitC (z := 14) (m34ss_172.cast rfl rfl rfl rfl rfl rfl (by omega)) (m34ss_173.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m34ss_175 : Fills 6 8 4 4 10 0 17 :=
  check_sound (Der.P 1 4 2 4 10 (Der.P 0 3 1 1 5 (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 1 5 (Der.P 0 1 0 0 2 Der.U (Der.P 2 2 0 3 1 (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 2 0 Der.U Der.W))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 1 1 (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_176 : Fills 6 8 4 3 12 0 18 :=
  check_sound (Der.P 1 4 2 6 8 (Der.P 0 3 0 0 6 (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 1 1 (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 1 1 2 (Der.P 2 2 0 3 1 (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_177 : Fills 6 8 8 7 22 0 14 :=
  (Fills.splitC (z := 14) (m34ss_175.cast rfl rfl rfl rfl rfl rfl (by omega)) (m34ss_176.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m34ss_178 : Fills 10 8 8 9 20 0 28 :=
  (Fills.splitA (x := 20) (m34ss_174.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34ss_177.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34ss_179 : Fills 4 8 4 2 14 0 11 :=
  check_sound (Der.P 1 4 0 7 7 (Der.P 1 2 0 4 3 (Der.P 2 2 0 2 1 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 0 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 5 0 (Der.P 1 1 0 2 0 Der.U (Der.P 0 2 0 0 3 Der.W Der.W)) (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_180 : Fills 4 8 4 4 9 0 9 :=
  check_sound (Der.P 1 4 2 4 5 (Der.P 2 2 1 2 1 (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 3 2 (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 1 2 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_181 : Fills 4 8 8 6 23 0 7 :=
  (Fills.splitC (z := 7) (m34ss_179.cast rfl rfl rfl rfl rfl rfl (by omega)) (m34ss_180.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m34ss_182 : Fills 6 8 4 4 10 0 17 :=
  check_sound (Der.P 1 4 2 4 10 (Der.P 0 3 1 1 5 (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 1 5 (Der.P 0 1 0 0 2 Der.U (Der.P 2 2 0 3 1 (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 2 0 Der.U Der.W))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 1 1 (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_183 : Fills 6 8 4 3 12 0 18 :=
  check_sound (Der.P 1 4 2 6 8 (Der.P 0 3 0 0 6 (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 1 1 (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 1 1 2 (Der.P 2 2 0 3 1 (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_184 : Fills 6 8 8 7 22 0 14 :=
  (Fills.splitC (z := 14) (m34ss_182.cast rfl rfl rfl rfl rfl rfl (by omega)) (m34ss_183.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m34ss_185 : Fills 10 8 8 13 16 0 21 :=
  (Fills.splitA (x := 16) (m34ss_181.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34ss_184.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34ss_186 : Fills 20 8 8 22 7 0 49 :=
  (Fills.splitA (x := 7) (m34ss_178.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34ss_185.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34ss_187 : Fills 4 8 6 4 17 0 10 :=
  check_sound (Der.P 1 4 2 7 6 (Der.P 2 3 0 4 2 (Der.P 1 2 0 2 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 2 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 0 1 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 3 1 5 1 (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_188 : Fills 6 4 6 1 8 4 11 :=
  check_sound (Der.P 2 3 0 4 3 (Der.P 0 2 0 1 4 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 1 0 3 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 2 0 Der.U (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_189 : Fills 6 4 6 4 8 1 6 :=
  check_sound (Der.P 2 3 1 5 1 (Der.P 0 3 0 0 6 (Der.P 1 2 0 3 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 1 0 0 2 Der.U (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 3 0 1 (Der.P 1 2 3 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 1 0 0 1 Der.U Der.W)) (Der.P 1 2 0 3 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_190 : Fills 6 8 6 5 16 0 17 :=
  (Fills.splitB (y := 0) (m34ss_188.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34ss_189.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34ss_191 : Fills 10 8 6 9 12 0 27 :=
  (Fills.splitA (x := 12) (m34ss_187.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34ss_190.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34ss_192 : Fills 4 8 6 4 17 0 10 :=
  check_sound (Der.P 1 4 2 7 6 (Der.P 2 3 0 4 2 (Der.P 1 2 0 2 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 2 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 0 1 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 3 1 5 1 (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_193 : Fills 6 4 6 1 8 4 11 :=
  check_sound (Der.P 2 3 0 4 3 (Der.P 0 2 0 1 4 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 1 0 3 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 2 0 Der.U (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_194 : Fills 6 4 6 4 8 1 6 :=
  check_sound (Der.P 2 3 1 5 1 (Der.P 0 3 0 0 6 (Der.P 1 2 0 3 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 1 0 0 2 Der.U (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 3 0 1 (Der.P 1 2 3 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 1 0 0 1 Der.U Der.W)) (Der.P 1 2 0 3 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_195 : Fills 6 8 6 5 16 0 17 :=
  (Fills.splitB (y := 0) (m34ss_193.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34ss_194.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34ss_196 : Fills 10 8 6 9 12 0 27 :=
  (Fills.splitA (x := 12) (m34ss_192.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34ss_195.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34ss_197 : Fills 10 8 12 18 24 0 18 :=
  (Fills.splitC (z := 18) (m34ss_191.cast rfl rfl rfl rfl rfl rfl (by omega)) (m34ss_196.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m34ss_198 : Fills 4 8 6 4 17 0 10 :=
  check_sound (Der.P 1 4 2 7 6 (Der.P 2 3 0 4 2 (Der.P 1 2 0 2 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 2 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 0 1 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 3 1 5 1 (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_199 : Fills 6 4 6 3 8 3 7 :=
  check_sound (Der.P 2 3 2 3 2 (Der.P 0 2 1 0 3 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 3 2 (Der.P 0 2 0 3 0 Der.W (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 0 6 (Der.P 1 2 0 3 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 1 0 0 2 Der.U (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_200 : Fills 6 4 6 3 7 3 8 :=
  check_sound (Der.P 2 2 1 1 3 (Der.P 0 3 0 2 5 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 3 0 0 6 (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 1 3 0 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_201 : Fills 6 8 6 6 15 0 15 :=
  (Fills.splitB (y := 0) (m34ss_199.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34ss_200.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34ss_202 : Fills 10 8 6 10 11 0 25 :=
  (Fills.splitA (x := 11) (m34ss_198.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34ss_201.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34ss_203 : Fills 4 8 6 4 17 0 10 :=
  check_sound (Der.P 1 4 2 7 6 (Der.P 2 3 0 4 2 (Der.P 1 2 0 2 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 2 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 0 1 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 3 1 5 1 (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_204 : Fills 6 4 6 3 8 3 7 :=
  check_sound (Der.P 2 3 2 3 2 (Der.P 0 2 1 0 3 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 3 2 (Der.P 0 2 0 3 0 Der.W (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 0 6 (Der.P 1 2 0 3 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 1 0 0 2 Der.U (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_205 : Fills 6 4 6 3 7 3 8 :=
  check_sound (Der.P 2 2 1 1 3 (Der.P 0 3 0 2 5 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 3 0 0 6 (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 1 3 0 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34ss_206 : Fills 6 8 6 6 15 0 15 :=
  (Fills.splitB (y := 0) (m34ss_204.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34ss_205.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34ss_207 : Fills 10 8 6 10 11 0 25 :=
  (Fills.splitA (x := 11) (m34ss_203.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34ss_206.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34ss_208 : Fills 10 8 12 20 22 0 15 :=
  (Fills.splitC (z := 15) (m34ss_202.cast rfl rfl rfl rfl rfl rfl (by omega)) (m34ss_207.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m34ss_209 : Fills 20 8 12 38 4 0 33 :=
  (Fills.splitA (x := 4) (m34ss_197.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34ss_208.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34ss_210 : Fills 20 8 20 60 11 0 11 :=
  (Fills.splitC (z := 11) (m34ss_186.cast rfl rfl rfl rfl rfl rfl (by omega)) (m34ss_209.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m34sr_211 : Fills 4 8 7 3 24 0 11 :=
  check_sound (Der.P 1 4 2 10 6 (Der.P 2 3 0 5 1 (Der.P 2 1 0 2 0 Der.U (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 1 0 1 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 3 1 5 1 (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 3 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 2 0 Der.U (Der.P 0 2 0 0 3 Der.W Der.W))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_212 : Fills 6 2 7 1 6 0 5 :=
  check_sound (Der.P 2 3 0 3 0 (Der.P 0 3 0 0 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 3 0 0 3 (Der.P 2 2 0 2 0 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 0 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_213 : Fills 6 6 7 0 20 1 18 :=
  check_sound (Der.P 2 3 0 9 0 (Der.P 1 3 0 3 12 (Der.P 0 3 0 0 6 (Der.P 2 1 0 1 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 1 0 1 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 0 3 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)))))) (Der.P 2 2 0 6 0 (Der.P 1 3 0 3 9 (Der.P 0 2 0 0 3 Der.W (Der.P 0 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 0 3 Der.W (Der.P 0 2 0 0 3 Der.W Der.W))) (Der.P 1 2 0 2 5 (Der.P 0 3 0 0 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_214 : Fills 6 8 7 1 26 0 23 :=
  (Fills.splitB (y := 0) (m34sr_212.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34sr_213.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34sr_215 : Fills 10 8 7 4 23 0 34 :=
  (Fills.splitA (x := 23) (m34sr_211.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34sr_214.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34sr_216 : Fills 4 8 7 3 24 0 11 :=
  check_sound (Der.P 1 4 2 10 6 (Der.P 2 3 0 5 1 (Der.P 2 1 0 2 0 Der.U (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 1 0 1 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 3 1 5 1 (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 3 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 2 0 Der.U (Der.P 0 2 0 0 3 Der.W Der.W))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_217 : Fills 6 2 7 1 6 0 5 :=
  check_sound (Der.P 2 3 0 3 0 (Der.P 0 3 0 0 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 3 0 0 3 (Der.P 2 2 0 2 0 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 0 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_218 : Fills 6 6 7 0 20 1 18 :=
  check_sound (Der.P 2 3 0 9 0 (Der.P 1 3 0 3 12 (Der.P 0 3 0 0 6 (Der.P 2 1 0 1 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 1 0 1 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 0 3 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)))))) (Der.P 2 2 0 6 0 (Der.P 1 3 0 3 9 (Der.P 0 2 0 0 3 Der.W (Der.P 0 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 0 3 Der.W (Der.P 0 2 0 0 3 Der.W Der.W))) (Der.P 1 2 0 2 5 (Der.P 0 3 0 0 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_219 : Fills 6 8 7 1 26 0 23 :=
  (Fills.splitB (y := 0) (m34sr_217.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34sr_218.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34sr_220 : Fills 10 8 7 4 23 0 34 :=
  (Fills.splitA (x := 23) (m34sr_216.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34sr_219.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34sr_221 : Fills 10 8 14 8 46 0 30 :=
  (Fills.splitC (z := 30) (m34sr_215.cast rfl rfl rfl rfl rfl rfl (by omega)) (m34sr_220.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m34sr_222 : Fills 4 8 7 3 24 0 11 :=
  check_sound (Der.P 1 4 2 10 6 (Der.P 2 3 0 5 1 (Der.P 2 1 0 2 0 Der.U (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 1 0 1 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 3 1 5 1 (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 3 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 2 0 Der.U (Der.P 0 2 0 0 3 Der.W Der.W))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_223 : Fills 6 2 7 1 6 0 5 :=
  check_sound (Der.P 2 3 0 3 0 (Der.P 0 3 0 0 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 3 0 0 3 (Der.P 2 2 0 2 0 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 0 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_224 : Fills 6 6 7 0 20 1 18 :=
  check_sound (Der.P 2 3 0 9 0 (Der.P 1 3 0 3 12 (Der.P 0 3 0 0 6 (Der.P 2 1 0 1 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 1 0 1 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 0 3 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)))))) (Der.P 2 2 0 6 0 (Der.P 1 3 0 3 9 (Der.P 0 2 0 0 3 Der.W (Der.P 0 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 0 3 Der.W (Der.P 0 2 0 0 3 Der.W Der.W))) (Der.P 1 2 0 2 5 (Der.P 0 3 0 0 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_225 : Fills 6 8 7 1 26 0 23 :=
  (Fills.splitB (y := 0) (m34sr_223.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34sr_224.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34sr_226 : Fills 10 8 7 4 23 0 34 :=
  (Fills.splitA (x := 23) (m34sr_222.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34sr_225.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34sr_227 : Fills 4 8 7 3 24 0 11 :=
  check_sound (Der.P 1 4 2 10 6 (Der.P 2 3 0 5 1 (Der.P 2 1 0 2 0 Der.U (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 1 0 1 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 2 3 1 5 1 (Der.P 0 2 0 0 4 (Der.P 1 2 0 3 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 3 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 2 0 Der.U (Der.P 0 2 0 0 3 Der.W Der.W))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_228 : Fills 6 2 7 1 6 0 5 :=
  check_sound (Der.P 2 3 0 3 0 (Der.P 0 3 0 0 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 3 0 0 3 (Der.P 2 2 0 2 0 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 0 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_229 : Fills 6 6 7 0 20 1 18 :=
  check_sound (Der.P 2 3 0 9 0 (Der.P 1 3 0 3 12 (Der.P 0 3 0 0 6 (Der.P 2 1 0 1 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 1 0 1 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 0 3 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)))))) (Der.P 2 2 0 6 0 (Der.P 1 3 0 3 9 (Der.P 0 2 0 0 3 Der.W (Der.P 0 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 0 3 Der.W (Der.P 0 2 0 0 3 Der.W Der.W))) (Der.P 1 2 0 2 5 (Der.P 0 3 0 0 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 0 5 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34sr_230 : Fills 6 8 7 1 26 0 23 :=
  (Fills.splitB (y := 0) (m34sr_228.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34sr_229.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34sr_231 : Fills 10 8 7 4 23 0 34 :=
  (Fills.splitA (x := 23) (m34sr_227.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34sr_230.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34sr_232 : Fills 10 8 14 8 46 0 30 :=
  (Fills.splitC (z := 30) (m34sr_226.cast rfl rfl rfl rfl rfl rfl (by omega)) (m34sr_231.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem m34sr_233 : Fills 20 8 14 16 38 0 60 :=
  (Fills.splitA (x := 38) (m34sr_221.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34sr_232.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34rr_234 : Fills 7 4 7 1 9 5 14 :=
  check_sound (Der.P 2 3 0 4 3 (Der.P 0 3 0 1 7 (Der.P 2 1 0 2 0 Der.U (Der.P 0 1 0 0 3 Der.U (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 2 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 3 1 1 5 (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 0 5 (Der.P 2 2 0 3 0 (Der.P 1 1 0 0 2 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U Der.W)) (Der.P 2 2 0 2 1 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34rr_235 : Fills 7 4 7 5 11 1 5 :=
  check_sound (Der.P 2 3 4 2 1 (Der.P 0 3 1 1 3 (Der.P 0 1 0 0 2 Der.U (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 3 0 1 (Der.P 0 2 2 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 3 0 Der.W (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 1 0 3 (Der.P 0 1 1 0 0 Der.U (Der.P 2 2 0 5 0 (Der.P 1 1 0 2 0 Der.U Der.W) (Der.P 1 1 0 2 0 Der.U Der.W))) (Der.P 2 2 0 5 0 (Der.P 1 1 0 2 0 Der.U (Der.P 0 2 0 0 3 Der.W Der.W)) (Der.P 1 1 0 2 0 Der.U (Der.P 0 2 0 0 3 Der.W Der.W))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34rr_236 : Fills 7 8 7 6 20 0 19 :=
  (Fills.splitB (y := 0) (m34rr_234.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34rr_235.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34rr_237 : Fills 7 4 7 7 9 0 3 :=
  check_sound (Der.P 2 3 6 0 0 (Der.P 0 3 3 0 1 (Der.P 1 2 3 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 1 0 0 1 Der.U Der.W)) (Der.P 1 2 3 0 1 (Der.P 0 2 2 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 3 0 Der.W (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 1 0 3 (Der.P 0 1 1 0 0 Der.U (Der.P 2 2 0 5 0 (Der.P 1 1 0 2 0 Der.U Der.W) (Der.P 1 1 0 2 0 Der.U Der.W))) (Der.P 2 2 0 5 0 (Der.P 1 1 0 2 0 Der.U (Der.P 0 2 0 0 3 Der.W Der.W)) (Der.P 1 1 0 2 0 Der.U (Der.P 0 2 0 0 3 Der.W Der.W))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34rr_238 : Fills 7 4 7 0 10 7 14 :=
  check_sound (Der.P 2 3 0 2 7 (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 3 0 0 6 (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 0 (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 4 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34rr_239 : Fills 7 8 7 7 19 0 17 :=
  (Fills.splitB (y := 0) (m34rr_237.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34rr_238.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34rr_240 : Fills 14 8 7 13 13 0 36 :=
  (Fills.splitA (x := 13) (m34rr_236.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34rr_239.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34rr_241 : Fills 7 4 7 7 7 0 5 :=
  check_sound (Der.P 2 3 3 3 0 (Der.P 0 3 0 0 6 (Der.P 1 2 0 3 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 3 0 1 (Der.P 0 2 2 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 3 0 Der.W (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 2 0 3 (Der.P 2 2 1 3 0 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 1 3 0 (Der.P 1 2 0 2 3 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 3 (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34rr_242 : Fills 7 4 7 0 9 7 15 :=
  check_sound (Der.P 1 1 0 0 6 Der.U (Der.P 2 3 0 3 5 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.W))) (Der.P 0 3 0 2 3 (Der.P 2 2 0 3 1 (Der.P 0 1 0 1 0 Der.U Der.W) (Der.P 0 1 0 1 0 Der.U Der.W)) (Der.P 2 2 0 3 0 (Der.P 0 2 0 0 3 Der.W Der.W) (Der.P 0 2 0 0 3 Der.W Der.W))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34rr_243 : Fills 7 8 7 7 16 0 20 :=
  (Fills.splitB (y := 0) (m34rr_241.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34rr_242.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34rr_244 : Fills 7 4 7 5 5 8 7 :=
  check_sound (Der.P 2 3 2 2 4 (Der.P 0 3 1 1 5 (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 3 0 Der.W (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 1 2 4 (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 1 2 1 (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34rr_245 : Fills 7 4 7 8 5 5 2 :=
  check_sound (Der.P 2 3 3 1 5 (Der.P 0 3 1 1 5 (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 1 1 1 (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 1 0 4 (Der.P 2 2 0 5 0 (Der.P 1 1 0 2 0 Der.U (Der.P 0 1 0 0 2 Der.U Der.W)) (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 1 0 3 0 Der.U (Der.P 2 2 2 1 0 (Der.P 0 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))) _ _ _ _ _ _ _ (by decide +kernel)
private theorem m34rr_246 : Fills 7 8 7 13 10 0 9 :=
  (Fills.splitB (y := 0) (m34rr_244.cast rfl rfl rfl rfl rfl (by omega) rfl) (m34rr_245.cast rfl rfl rfl rfl rfl (by omega) rfl)).cast rfl (by omega) rfl (by omega) (by omega) rfl (by omega)
private theorem m34rr_247 : Fills 14 8 7 20 3 0 29 :=
  (Fills.splitA (x := 3) (m34rr_243.cast rfl rfl rfl rfl (by omega) rfl rfl) (m34rr_246.cast rfl rfl rfl rfl (by omega) rfl rfl)).cast (by omega) rfl rfl (by omega) rfl (by omega) (by omega)
private theorem m34rr_248 : Fills 14 8 14 33 16 0 16 :=
  (Fills.splitC (z := 16) (m34rr_240.cast rfl rfl rfl rfl rfl rfl (by omega)) (m34rr_247.cast rfl rfl rfl rfl rfl rfl (by omega))).cast rfl rfl (by omega) (by omega) (by omega) (by omega) rfl
private theorem fills_8_34 : Fills 8 34 34 125 0 0 0 :=
  (Fills.diag (as := 20) (ar := 14) (b := 8) (cs := 20) (cr := 14)
    (nss := 60) (nsr := 11) (nrs := 11) (nrr := 33) (d1 := 5) (d2 := 5)
    m34ss_210 (m34sr_233.cast rfl rfl rfl (by omega) (by omega) rfl rfl) (m34sr_233.swap13.cast rfl rfl rfl (by omega) rfl rfl (by omega)) (m34rr_248.cast rfl rfl rfl rfl (by omega) rfl (by omega))).swap12.cast
    rfl (by omega) (by omega) (by omega) rfl rfl rfl

theorem fills_eight_seeds :
    ∀ m : ℕ, (m = 9 ∨ m = 10 ∨ m = 15 ∨ m = 16 ∨ m = 33 ∨ m = 34) →
      Fills 8 m m (8 * m * m ⌈/⌉ (8 + m + m - 2)) 0 0 0 := by
  intro m hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact m9_7.cast rfl rfl rfl (by decide) rfl rfl rfl
  · exact m10_14.cast rfl rfl rfl (by decide) rfl rfl rfl
  · exact m15_39.cast rfl rfl rfl (by decide) rfl rfl rfl
  · exact m16_62.cast rfl rfl rfl (by decide) rfl rfl rfl
  · exact m33_171.cast rfl rfl rfl (by decide) rfl rfl rfl
  · exact fills_8_34.cast rfl rfl rfl (by decide) rfl rfl rfl

end OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro m hm
  exact OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H2.fills_iff_spans.mp
    (OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H2.fills_eight_seeds m hm)
