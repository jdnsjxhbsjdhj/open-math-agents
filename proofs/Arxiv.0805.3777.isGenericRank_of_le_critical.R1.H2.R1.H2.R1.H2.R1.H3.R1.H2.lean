import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

open MvPolynomial


private def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))

section FillsEngine

private abbrev Coord (α β γ : Type) := α ⊕ β ⊕ γ
private abbrev Pt (S E F G : Type) := S ⊕ E ⊕ F ⊕ G
private abbrev Conf (α β γ S E F G : Type) := Pt S E F G × Coord α β γ → ℂ
private abbrev Col (α β γ S E F G : Type) := ((S ⊕ E) × α) ⊕ ((S ⊕ F) × β) ⊕ ((S ⊕ G) × γ)

private def pt1 {S E F G : Type} : S ⊕ E → Pt S E F G :=
  Sum.elim Sum.inl (fun x => Sum.inr (Sum.inl x))

private def pt2 {S E F G : Type} : S ⊕ F → Pt S E F G :=
  Sum.elim Sum.inl (fun y => Sum.inr (Sum.inr (Sum.inl y)))

private def pt3 {S E F G : Type} : S ⊕ G → Pt S E F G :=
  Sum.elim Sum.inl (fun z => Sum.inr (Sum.inr (Sum.inr z)))

private def gen1 {α β γ : Type} [DecidableEq α] (v : β → ℂ) (w : γ → ℂ) (i : α) : α × β × γ → ℂ :=
  fun t => if t.1 = i then v t.2.1 * w t.2.2 else 0

private def gen2 {α β γ : Type} [DecidableEq β] (u : α → ℂ) (w : γ → ℂ) (j : β) : α × β × γ → ℂ :=
  fun t => if t.2.1 = j then u t.1 * w t.2.2 else 0

private def gen3 {α β γ : Type} [DecidableEq γ] (u : α → ℂ) (v : β → ℂ) (k : γ) : α × β × γ → ℂ :=
  fun t => if t.2.2 = k then u t.1 * v t.2.1 else 0

private def uvec {α β γ S E F G : Type} (c : Conf α β γ S E F G) (p : Pt S E F G) : α → ℂ :=
  fun i => c (p, Sum.inl i)

private def vvec {α β γ S E F G : Type} (c : Conf α β γ S E F G) (p : Pt S E F G) : β → ℂ :=
  fun j => c (p, Sum.inr (Sum.inl j))

private def wvec {α β γ S E F G : Type} (c : Conf α β γ S E F G) (p : Pt S E F G) : γ → ℂ :=
  fun k => c (p, Sum.inr (Sum.inr k))

private def gens {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : Conf α β γ S E F G) : Col α β γ S E F G → (α × β × γ → ℂ)
  | Sum.inl (p, i) => gen1 (vvec c (pt1 p)) (wvec c (pt1 p)) i
  | Sum.inr (Sum.inl (p, j)) => gen2 (uvec c (pt2 p)) (wvec c (pt2 p)) j
  | Sum.inr (Sum.inr (p, k)) => gen3 (uvec c (pt3 p)) (vvec c (pt3 p)) k

private def SpanC {α β γ S E F G : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (c : Conf α β γ S E F G) : Submodule ℂ (α × β × γ → ℂ) :=
  Submodule.span ℂ (Set.range (gens c))

private def FillsT (α β γ S E F G : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] : Prop :=
  ∃ c : Conf α β γ S E F G, SpanC c = ⊤

private def GenT (α β γ S E F G : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ] : Prop :=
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


private def Fills (a b c s x y z : ℕ) : Prop :=
  FillsT (Fin a) (Fin b) (Fin c) (Fin s) (Fin x) (Fin y) (Fin z)

private theorem Fills.swap12 {a b c s x y z : ℕ} (h : Fills a b c s x y z) : Fills b a c s y x z :=
  FillsT.swap12 h

private theorem Fills.swap23 {a b c s x y z : ℕ} (h : Fills a b c s x y z) : Fills a c b s x z y :=
  FillsT.swap23 h

private theorem Fills.swap13 {a b c s x y z : ℕ} (h : Fills a b c s x y z) : Fills c b a s z y x :=
  h.swap12.swap23.swap12

private theorem Fills.mono {a b c s x y z s' x' y' z' : ℕ} (h : Fills a b c s x y z)
    (hs : s ≤ s') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') : Fills a b c s' x' y' z' :=
  FillsT.mono (Fin.castLE_injective hs) (Fin.castLE_injective hx) (Fin.castLE_injective hy)
    (Fin.castLE_injective hz) h

private theorem Fills.cast {a b c s x y z a' b' c' s' x' y' z' : ℕ} (h : Fills a b c s x y z)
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

private theorem Fills.splitA {a1 a2 b c s1 s2 x y1 y2 z1 z2 : ℕ}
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

private theorem Fills.splitB {a b1 b2 c s1 s2 x1 x2 y z1 z2 : ℕ}
    (h1 : Fills a b1 c s1 x1 (y + s2) z1) (h2 : Fills a b2 c s2 x2 (y + s1) z2) :
    Fills a (b1 + b2) c (s1 + s2) (x1 + x2) y (z1 + z2) :=
  (Fills.splitA h1.swap12 h2.swap12).swap12

private theorem Fills.splitC {a b c1 c2 s1 s2 x1 x2 y1 y2 z : ℕ}
    (h1 : Fills a b c1 s1 x1 y1 (z + s2)) (h2 : Fills a b c2 s2 x2 y2 (z + s1)) :
    Fills a b (c1 + c2) (s1 + s2) (x1 + x2) (y1 + y2) z :=
  (Fills.splitA h1.swap13 h2.swap13).swap13

section DiagSplit

private abbrev DPt (Nss Nsr Nrs Nrr D1 D2 : Type) := Nss ⊕ Nsr ⊕ Nrs ⊕ Nrr ⊕ D1 ⊕ D2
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

private theorem Fills.diag {as ar b cs cr nss nsr nrs nrr d1 d2 : ℕ}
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

private theorem fills_W : Fills 2 3 2 0 3 0 3 :=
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

private theorem Fills.unitC {a b s x y z : ℕ} (h : (a - s - y) * (b - s - x) ≤ z) :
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

private theorem Fills.unitB {a c s x y z : ℕ} (h : (a - s - z) * (c - s - x) ≤ y) :
    Fills a 1 c s x y z :=
  (Fills.unitC (a := a) (b := c) (s := s) (x := x) (y := z) (z := y) h).swap23

private theorem Fills.unitA {b c s x y z : ℕ} (h : (c - s - y) * (b - s - z) ≤ x) :
    Fills 1 b c s x y z :=
  (Fills.unitC (a := c) (b := b) (s := s) (x := z) (y := y) (z := x) h).swap13

private theorem Fills.zeroA {b c s x y z : ℕ} : Fills 0 b c s x y z :=
  ⟨fun _ => 0, eq_top_of_single _ fun t => t.1.elim0⟩

private theorem Fills.peelB {a bp b c s xp x y zp z : ℕ} (hp : Fills a bp c 0 xp (y + s) zp)
    (hb : Fills a b c s x y z) (k : ℕ) :
    Fills a (k * bp + b) c s (k * xp + x) y (k * zp + z) := by
  induction k with
  | zero => exact hb.cast rfl (by simp) rfl rfl (by simp) rfl (by simp)
  | succ k ih =>
    exact (Fills.splitB hp (ih.cast rfl rfl rfl rfl rfl (Nat.add_zero y).symm rfl)).cast
      rfl (by ring) rfl (by simp) (by ring) rfl (by ring)

private theorem Fills.peelA {ap a b c s x yp y zp z : ℕ} (hp : Fills ap b c 0 (x + s) yp zp)
    (hb : Fills a b c s x y z) (k : ℕ) :
    Fills (k * ap + a) b c s x (k * yp + y) (k * zp + z) := by
  induction k with
  | zero => exact hb.cast (by simp) rfl rfl rfl rfl (by simp) (by simp)
  | succ k ih =>
    exact (Fills.splitA hp (ih.cast rfl rfl rfl rfl (Nat.add_zero x).symm rfl rfl)).cast
      (by ring) rfl rfl (by simp) rfl (by ring) (by ring)

private theorem Fills.repA {ap b c σ xb zp : ℕ} (hblock : Fills ap b c σ xb 0 zp) :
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

private theorem Fills.repC {a b cp σ xp zb : ℕ} (hblock : Fills a b cp σ xp 0 zb) (k z : ℕ)
    (hz : z + k * σ = zb + σ) : Fills a b (k * cp) (k * σ) (k * xp) 0 z :=
  (Fills.repA hblock.swap13 k z hz).swap13

end Atoms

section DerEngine

private inductive Der : Type
  | U : Der
  | W : Der
  | P : ℕ → ℕ → ℕ → ℕ → ℕ → Der → Der → Der

private def checkUnit (a b c s x y z : ℕ) : Bool :=
  (c == 1 && decide ((a - s - y) * (b - s - x) ≤ z)) ||
  (b == 1 && decide ((a - s - z) * (c - s - x) ≤ y)) ||
  (a == 1 && decide ((c - s - y) * (b - s - z) ≤ x))

private def checkW (a b c x y z : ℕ) : Bool :=
  (a == 2 && b == 3 && c == 2 && decide (3 ≤ x) && decide (3 ≤ z)) ||
  (a == 3 && b == 2 && c == 2 && decide (3 ≤ y) && decide (3 ≤ z)) ||
  (a == 2 && b == 2 && c == 3 && decide (3 ≤ x) && decide (3 ≤ y))

private def check : Der → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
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

private theorem check_sound : ∀ (d : Der) (a b c s x y z : ℕ),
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

private theorem fills_iff_spans {a b c r : ℕ} : Fills a b c r 0 0 0 ↔ Spans a b c r := by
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






private theorem box_1 : Fills 6 6 2 1 2 4 12 :=
  check_sound
    (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 3 0 2 5 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2 : Fills 6 6 4 5 4 3 8 :=
  check_sound
    (Der.P 1 3 2 2 5 (Der.P 0 3 1 1 4 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.W))) (Der.P 1 1 0 2 0 Der.U (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 3 2 0 (Der.P 2 2 3 0 0 (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_3 : Fills 6 6 6 6 6 7 7 :=
  @Fills.splitC 6 6 2 4 1 5 2 4 4 3 7 (box_1) (box_2)

private theorem box_4 : Fills 12 6 6 12 0 14 14 :=
  @Fills.splitA 6 6 6 6 6 6 0 7 7 7 7 (box_3) (box_3)

private theorem box_5 : Fills 6 3 6 3 3 9 4 :=
  check_sound
    (Der.P 2 3 3 1 2 (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 0 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 4 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_6 : Fills 6 4 6 4 4 8 6 :=
  check_sound
    (Der.P 2 3 2 2 4 (Der.P 0 3 1 2 4 (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 1 2 4 (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_7 : Fills 6 7 6 7 7 5 10 :=
  @Fills.splitB 6 3 4 6 3 4 3 4 5 4 6 (box_5) (box_6)

private theorem box_8 : Fills 6 3 6 3 3 11 3 :=
  check_sound
    (Der.P 2 3 3 2 1 (Der.P 0 3 3 0 0 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 1 0 2 0 Der.U (Der.P 0 1 0 1 0 Der.U Der.W))) (Der.P 0 3 0 5 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_9 : Fills 6 4 6 4 4 10 4 :=
  check_sound
    (Der.P 2 3 2 2 5 (Der.P 0 3 1 1 5 (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.W)))) (Der.P 0 3 1 1 5 (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_10 : Fills 6 7 6 7 7 7 7 :=
  @Fills.splitB 6 3 4 6 3 4 3 4 7 3 4 (box_8) (box_9)

private theorem box_11 : Fills 12 7 6 14 0 12 17 :=
  @Fills.splitA 6 6 7 6 7 7 0 5 7 10 7 (box_7) (box_10)

private theorem box_12 : Fills 12 13 6 26 0 0 31 :=
  @Fills.splitB 12 6 7 6 12 14 0 0 0 14 17 (box_4) (box_11)

private theorem box_13 : Fills 6 7 3 2 4 5 13 :=
  check_sound
    (Der.P 1 3 0 2 7 (Der.P 0 3 0 4 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 0 3 1 1 5 (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_14 : Fills 6 3 4 3 2 5 3 :=
  check_sound
    (Der.P 0 3 3 2 0 (Der.P 2 2 3 0 0 (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 1 0 Der.U Der.W)))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_15 : Fills 6 4 4 3 3 5 6 :=
  check_sound
    (Der.P 0 3 2 2 3 (Der.P 2 2 1 2 1 (Der.P 1 2 0 1 3 (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 1 3 (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_16 : Fills 6 7 4 6 5 2 9 :=
  @Fills.splitB 6 3 4 4 3 3 2 3 2 3 6 (box_14) (box_15)

private theorem box_17 : Fills 6 7 7 8 9 7 7 :=
  @Fills.splitC 6 7 3 4 2 6 4 5 5 2 7 (box_13) (box_16)

private theorem box_18 : Fills 6 7 3 4 3 3 12 :=
  check_sound
    (Der.P 1 3 2 1 5 (Der.P 0 3 1 2 3 (Der.P 2 1 0 1 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 1 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 1 2 4 (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 1 Der.U (Der.P 0 1 0 1 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_19 : Fills 6 3 4 2 2 7 5 :=
  check_sound
    (Der.P 0 3 1 4 2 (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 1 0 1 1 Der.U (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_20 : Fills 6 4 4 3 3 6 6 :=
  check_sound
    (Der.P 0 3 2 3 3 (Der.P 2 2 1 2 2 (Der.P 1 2 0 1 2 (Der.P 0 1 0 1 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 3 (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_21 : Fills 6 7 4 5 5 4 11 :=
  @Fills.splitB 6 3 4 4 2 3 2 3 4 5 6 (box_19) (box_20)

private theorem box_22 : Fills 6 7 7 9 8 7 7 :=
  @Fills.splitC 6 7 3 4 4 5 3 5 3 4 7 (box_18) (box_21)

private theorem box_23 : Fills 12 7 7 17 0 14 14 :=
  @Fills.splitA 6 6 7 7 8 9 0 7 7 7 7 (box_17) (box_22)

private theorem box_24 : Fills 12 13 7 31 0 0 26 :=
  @Fills.splitB 12 6 7 7 14 17 0 0 0 12 14 (box_11.swap23) (box_23)

private theorem box_25 : Fills 12 13 13 57 0 0 0 :=
  @Fills.splitC 12 13 6 7 26 31 0 0 0 0 0 (box_12) (box_24)

private theorem box_26 : Fills 6 7 3 4 2 4 10 :=
  check_sound
    (Der.P 1 3 3 1 1 (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_27 : Fills 6 3 4 2 2 6 5 :=
  check_sound
    (Der.P 0 3 1 1 4 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.W))) (Der.P 1 1 0 2 0 Der.U (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_28 : Fills 6 4 4 3 4 5 4 :=
  check_sound
    (Der.P 0 2 1 2 1 (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 1 2 2 (Der.P 1 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_29 : Fills 6 7 4 5 6 3 9 :=
  @Fills.splitB 6 3 4 4 2 3 2 4 3 5 4 (box_27) (box_28)

private theorem box_30 : Fills 6 7 7 9 8 7 5 :=
  @Fills.splitC 6 7 3 4 4 5 2 6 4 3 5 (box_26) (box_29)

private theorem box_31 : Fills 12 7 7 17 0 14 12 :=
  @Fills.splitA 6 6 7 7 8 9 0 7 7 7 5 (box_17) (box_30)

private theorem box_32 : Fills 6 7 3 2 3 5 15 :=
  check_sound
    (Der.P 1 3 0 1 9 (Der.P 0 3 0 5 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 3 1 1 5 (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_33 : Fills 6 4 4 3 2 5 7 :=
  check_sound
    (Der.P 0 2 1 2 2 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 1 2 1 (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_34 : Fills 6 7 4 5 4 3 12 :=
  @Fills.splitB 6 3 4 4 2 3 2 2 3 5 7 (box_27) (box_33)

private theorem box_35 : Fills 6 7 7 7 7 8 10 :=
  @Fills.splitC 6 7 3 4 2 5 3 4 5 3 10 (box_32) (box_34)

private theorem box_36 : Fills 6 7 3 3 4 3 13 :=
  check_sound
    (Der.P 1 3 0 2 8 (Der.P 0 3 0 3 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 0 3 3 0 2 (Der.P 1 2 3 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 1 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_37 : Fills 6 7 4 4 3 6 12 :=
  check_sound
    (Der.P 1 3 2 1 5 (Der.P 0 3 0 5 3 (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 4 5 (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_38 : Fills 6 7 7 7 7 9 9 :=
  @Fills.splitC 6 7 3 4 3 4 4 3 3 6 9 (box_36) (box_37)

private theorem box_39 : Fills 12 7 7 14 0 17 19 :=
  @Fills.splitA 6 6 7 7 7 7 0 8 9 10 9 (box_35) (box_38)

private theorem box_40 : Fills 12 14 7 31 0 0 31 :=
  @Fills.splitB 12 7 7 7 17 14 0 0 0 12 19 (box_31) (box_39)

private theorem box_41 : Fills 12 14 14 62 0 0 0 :=
  @Fills.splitC 12 14 7 7 31 31 0 0 0 0 0 (box_40) (box_40)

private theorem box_42 : Fills 6 7 3 3 3 4 13 :=
  check_sound
    (Der.P 1 3 1 1 7 (Der.P 0 3 0 3 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 1 1 5 (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_43 : Fills 6 4 4 3 2 6 6 :=
  check_sound
    (Der.P 0 2 1 2 2 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 3 (Der.P 1 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_44 : Fills 6 7 4 5 4 4 11 :=
  @Fills.splitB 6 3 4 4 2 3 2 2 4 5 6 (box_19) (box_43)

private theorem box_45 : Fills 6 7 7 8 7 8 8 :=
  @Fills.splitC 6 7 3 4 3 5 3 4 4 4 8 (box_42) (box_44)

private theorem box_46 : Fills 6 4 4 2 3 7 7 :=
  check_sound
    (Der.P 0 3 1 4 3 (Der.P 2 2 0 3 2 (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 3 (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_47 : Fills 6 7 4 4 5 5 12 :=
  @Fills.splitB 6 3 4 4 2 2 2 3 5 5 7 (box_19) (box_46)

private theorem box_48 : Fills 6 7 7 7 8 9 9 :=
  @Fills.splitC 6 7 3 4 3 4 3 5 4 5 9 (box_42) (box_47)

private theorem box_49 : Fills 12 7 7 15 0 17 17 :=
  @Fills.splitA 6 6 7 7 8 7 0 8 9 8 9 (box_45) (box_48)

private theorem box_50 : Fills 6 4 3 2 3 4 6 :=
  check_sound
    (Der.P 0 3 1 2 3 (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 1 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 1 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_51 : Fills 6 4 4 2 3 8 6 :=
  check_sound
    (Der.P 0 3 1 4 3 (Der.P 2 2 0 3 2 (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 3 2 (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_52 : Fills 6 4 7 4 6 12 4 :=
  @Fills.splitC 6 4 3 4 2 2 3 3 4 8 4 (box_50) (box_51)

private theorem box_53 : Fills 6 8 7 8 9 8 10 :=
  @Fills.splitB 6 4 4 7 4 4 3 6 8 6 4 (box_37.swap23) (box_52)

private theorem box_54 : Fills 6 4 7 5 5 11 3 :=
  check_sound
    (Der.P 2 3 2 2 5 (Der.P 0 3 1 1 5 (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.W)))) (Der.P 0 3 2 3 2 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 1 0 1 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_55 : Fills 6 8 7 9 8 7 9 :=
  @Fills.splitB 6 4 4 7 4 5 3 5 7 6 3 (box_37.swap23) (box_54)

private theorem box_56 : Fills 12 8 7 17 0 15 19 :=
  @Fills.splitA 6 6 8 7 8 9 0 8 7 10 9 (box_53) (box_55)

private theorem box_57 : Fills 12 15 7 32 0 0 36 :=
  @Fills.splitB 12 7 8 7 15 17 0 0 0 17 19 (box_49) (box_56)

private theorem box_58 : Fills 6 7 4 4 4 4 14 :=
  check_sound
    (Der.P 1 3 2 2 5 (Der.P 0 3 1 1 4 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.W))) (Der.P 1 1 0 2 0 Der.U (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 3 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_59 : Fills 6 7 8 8 8 8 10 :=
  @Fills.splitC 6 7 4 4 4 4 4 4 4 4 10 (box_58) (box_58)

private theorem box_60 : Fills 6 3 4 2 2 8 4 :=
  check_sound
    (Der.P 0 3 1 4 2 (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_61 : Fills 6 4 4 2 2 8 7 :=
  check_sound
    (Der.P 0 3 0 4 5 (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_62 : Fills 6 7 4 4 4 6 11 :=
  @Fills.splitB 6 3 4 4 2 2 2 2 6 4 7 (box_60) (box_61)

private theorem box_63 : Fills 6 7 8 8 8 12 7 :=
  @Fills.splitC 6 7 4 4 4 4 4 4 6 6 7 (box_62) (box_62)

private theorem box_64 : Fills 12 7 8 16 0 20 17 :=
  @Fills.splitA 6 6 7 8 8 8 0 8 12 10 7 (box_59) (box_63)

private theorem box_65 : Fills 6 4 4 2 2 6 9 :=
  check_sound
    (Der.P 0 3 0 3 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_66 : Fills 6 4 4 2 4 6 6 :=
  check_sound
    (Der.P 0 3 1 3 3 (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_67 : Fills 6 8 4 4 6 4 15 :=
  @Fills.splitB 6 4 4 4 2 2 2 4 4 9 6 (box_65) (box_66)

private theorem box_68 : Fills 6 8 8 8 12 8 11 :=
  @Fills.splitC 6 8 4 4 4 4 6 6 4 4 11 (box_67) (box_67)

private theorem box_69 : Fills 6 8 4 6 4 4 10 :=
  @Fills.splitB 6 4 4 4 3 3 2 2 4 5 5 (box_33.swap23) (box_33.swap23)

private theorem box_70 : Fills 6 8 8 12 8 8 4 :=
  @Fills.splitC 6 8 4 4 6 6 4 4 4 4 4 (box_69) (box_69)

private theorem box_71 : Fills 12 8 8 20 0 16 15 :=
  @Fills.splitA 6 6 8 8 8 12 0 8 8 11 4 (box_68) (box_70)

private theorem box_72 : Fills 12 15 8 36 0 0 32 :=
  @Fills.splitB 12 7 8 8 16 20 0 0 0 17 15 (box_64) (box_71)

private theorem box_73 : Fills 12 15 15 68 0 0 0 :=
  @Fills.splitC 12 15 7 8 32 36 0 0 0 0 0 (box_57) (box_72)

private theorem box_74 : Fills 6 8 3 4 3 4 12 :=
  check_sound
    (Der.P 1 4 2 2 5 (Der.P 0 3 1 2 4 (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.W)))) (Der.P 0 3 1 1 6 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 0 0 3 Der.U (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 3 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_75 : Fills 6 8 3 3 4 3 17 :=
  check_sound
    (Der.P 1 4 3 2 5 (Der.P 0 3 3 0 2 (Der.P 1 2 3 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 1 Der.U Der.W))) (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_76 : Fills 12 8 3 7 0 7 29 :=
  @Fills.splitA 6 6 8 3 4 3 0 4 3 12 17 (box_74) (box_75)

private theorem box_77 : Fills 6 9 3 4 3 4 15 :=
  check_sound
    (Der.P 1 4 2 1 7 (Der.P 0 3 1 1 6 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 0 0 3 Der.U (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 3 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 1 3 4 (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_78 : Fills 6 9 3 3 4 3 21 :=
  check_sound
    (Der.P 1 4 0 2 12 (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 0 3 2 3 1 (Der.P 1 2 2 0 0 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 0 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.W))) (Der.P 1 2 1 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_79 : Fills 12 9 3 7 0 7 36 :=
  @Fills.splitA 6 6 9 3 4 3 0 4 3 15 21 (box_77) (box_78)

private theorem box_80 : Fills 12 17 3 14 0 0 65 :=
  @Fills.splitB 12 8 9 3 7 7 0 0 0 29 36 (box_76) (box_79)

private theorem box_81 : Fills 6 4 7 4 2 10 8 :=
  check_sound
    (Der.P 2 3 2 0 5 (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W))) (Der.P 0 3 0 2 7 (Der.P 2 2 0 2 1 (Der.P 0 1 0 0 3 Der.U (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 3 Der.U (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_82 : Fills 6 4 7 4 6 10 5 :=
  check_sound
    (Der.P 2 3 2 3 3 (Der.P 0 3 0 1 6 (Der.P 1 1 0 0 3 Der.U (Der.P 2 1 0 2 0 Der.U (Der.P 0 1 0 1 0 Der.U Der.W))) (Der.P 1 2 1 2 0 (Der.P 0 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 1 4 3 (Der.P 2 2 0 3 2 (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 3 (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_83 : Fills 6 8 7 8 8 6 13 :=
  @Fills.splitB 6 4 4 7 4 4 2 6 6 8 5 (box_81) (box_82)

private theorem box_84 : Fills 12 8 7 16 0 16 21 :=
  @Fills.splitA 6 6 8 7 8 8 0 6 10 13 8 (box_83) (box_59.swap23)

private theorem box_85 : Fills 6 4 7 3 3 14 7 :=
  check_sound
    (Der.P 2 3 1 1 7 (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 0 3 0 4 5 (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_86 : Fills 6 8 7 8 7 9 10 :=
  @Fills.splitB 6 4 4 7 3 5 3 4 9 7 3 (box_85) (box_34.swap23)

private theorem box_87 : Fills 6 4 7 3 5 13 6 :=
  check_sound
    (Der.P 2 3 1 1 8 (Der.P 0 3 0 4 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 0 3 1 2 4 (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 4 1 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_88 : Fills 6 8 7 7 8 9 12 :=
  @Fills.splitB 6 4 4 7 4 3 3 5 9 6 6 (box_37.swap23) (box_87)

private theorem box_89 : Fills 12 8 7 15 0 18 22 :=
  @Fills.splitA 6 6 8 7 8 7 0 9 9 10 12 (box_86) (box_88)

private theorem box_90 : Fills 12 8 14 31 0 34 6 :=
  @Fills.splitC 12 8 7 7 16 15 0 0 16 18 6 (box_84) (box_89)

private theorem box_91 : Fills 6 5 4 3 4 5 8 :=
  check_sound
    (Der.P 0 3 2 1 5 (Der.P 1 2 0 2 3 (Der.P 2 2 0 0 3 Der.W (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 1 2 0 (Der.P 0 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 1 3 0 (Der.P 2 2 0 2 2 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_92 : Fills 6 9 4 6 6 2 15 :=
  @Fills.splitB 6 4 5 4 3 3 2 4 2 7 8 (box_33) (box_91)

private theorem box_93 : Fills 12 9 4 12 0 4 30 :=
  @Fills.splitA 6 6 9 4 6 6 0 2 2 15 15 (box_92) (box_92)

private theorem box_94 : Fills 6 4 5 2 3 9 8 :=
  check_sound
    (Der.P 0 3 1 2 6 (Der.P 2 2 0 2 1 (Der.P 0 1 0 0 3 Der.U (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 0 0 3 Der.U (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 1 3 1 (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_95 : Fills 6 5 5 3 3 8 10 :=
  check_sound
    (Der.P 0 2 1 3 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 1 0 3 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 3 2 (Der.P 0 2 0 3 0 Der.W (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_96 : Fills 6 9 5 5 6 6 18 :=
  @Fills.splitB 6 4 5 5 2 3 3 3 6 8 10 (box_94) (box_95)

private theorem box_97 : Fills 6 9 10 10 12 12 13 :=
  @Fills.splitC 6 9 5 5 5 5 6 6 6 6 13 (box_96) (box_96)

private theorem box_98 : Fills 6 4 5 2 2 12 7 :=
  check_sound
    (Der.P 0 3 1 4 5 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 2 3 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 3 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_99 : Fills 6 5 5 3 3 11 7 :=
  check_sound
    (Der.P 0 2 1 4 2 (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U Der.W))) (Der.P 2 2 1 1 3 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_100 : Fills 6 9 5 5 5 9 14 :=
  @Fills.splitB 6 4 5 5 2 3 2 3 9 7 7 (box_98) (box_99)

private theorem box_101 : Fills 6 4 5 3 1 10 7 :=
  check_sound
    (Der.P 0 3 2 6 2 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_102 : Fills 6 5 5 4 4 9 5 :=
  check_sound
    (Der.P 0 3 2 4 3 (Der.P 2 2 1 3 1 (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 2 2 1 2 2 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 1 2 0 (Der.P 0 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_103 : Fills 6 9 5 7 5 6 12 :=
  @Fills.splitB 6 4 5 5 3 4 1 4 6 7 5 (box_101) (box_102)

private theorem box_104 : Fills 6 9 10 12 10 15 7 :=
  @Fills.splitC 6 9 5 5 5 7 5 5 9 6 7 (box_100) (box_103)

private theorem box_105 : Fills 12 9 10 22 0 27 20 :=
  @Fills.splitA 6 6 9 10 10 12 0 12 15 13 7 (box_97) (box_104)

private theorem box_106 : Fills 12 9 14 34 0 31 8 :=
  @Fills.splitC 12 9 4 10 12 22 0 0 4 27 8 (box_93) (box_105)

private theorem box_107 : Fills 12 17 14 65 0 0 14 :=
  @Fills.splitB 12 8 9 14 31 34 0 0 0 6 8 (box_90) (box_106)

private theorem box_108 : Fills 12 17 17 79 0 0 0 :=
  @Fills.splitC 12 17 3 14 14 65 0 0 0 0 0 (box_80) (box_107)

private theorem box_109 : Fills 6 4 8 4 4 16 5 :=
  @Fills.splitC 6 4 4 4 2 2 2 2 8 8 5 (box_61) (box_61)

private theorem box_110 : Fills 6 5 4 3 2 7 9 :=
  check_sound
    (Der.P 0 3 2 4 3 (Der.P 1 2 1 1 1 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 3 2 (Der.P 2 2 0 2 1 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_111 : Fills 6 5 4 3 3 7 9 :=
  check_sound
    (Der.P 0 3 2 4 4 (Der.P 1 2 1 2 2 (Der.P 2 2 0 1 2 (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 2 0 Der.U (Der.P 2 2 0 4 0 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_112 : Fills 6 5 8 6 5 14 6 :=
  @Fills.splitC 6 5 4 4 3 3 2 3 7 7 6 (box_110) (box_111)

private theorem box_113 : Fills 6 9 8 10 9 10 11 :=
  @Fills.splitB 6 4 5 8 4 6 4 5 10 5 6 (box_109) (box_112)

private theorem box_114 : Fills 6 4 8 4 4 14 6 :=
  @Fills.splitC 6 4 4 4 2 2 2 2 7 7 6 (box_61.swap23) (box_61.swap23)

private theorem box_115 : Fills 6 5 4 2 4 6 10 :=
  check_sound
    (Der.P 0 3 1 3 5 (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 2 0 Der.U (Der.P 2 2 0 4 0 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 2 0 Der.U (Der.P 2 2 0 4 0 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_116 : Fills 6 5 8 5 6 13 7 :=
  @Fills.splitC 6 5 4 4 2 3 4 2 6 7 7 (box_115) (box_110)

private theorem box_117 : Fills 6 9 8 9 10 9 13 :=
  @Fills.splitB 6 4 5 8 4 5 4 6 9 6 7 (box_114) (box_116)

private theorem box_118 : Fills 12 9 8 19 0 19 24 :=
  @Fills.splitA 6 6 9 8 10 9 0 10 9 11 13 (box_113) (box_117)

private theorem box_119 : Fills 6 5 4 3 1 9 8 :=
  check_sound
    (Der.P 0 3 2 4 4 (Der.P 1 2 1 1 1 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 1 1 0 2 0 Der.U (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_120 : Fills 6 5 8 6 5 14 5 :=
  @Fills.splitC 6 5 4 4 3 3 1 4 9 5 5 (box_119) (box_91)

private theorem box_121 : Fills 6 9 8 10 9 10 10 :=
  @Fills.splitB 6 4 5 8 4 6 4 5 10 5 5 (box_109) (box_120)

private theorem box_122 : Fills 12 9 8 19 0 19 23 :=
  @Fills.splitA 6 6 9 8 10 9 0 10 9 10 13 (box_121) (box_117)

private theorem box_123 : Fills 12 18 8 38 0 0 47 :=
  @Fills.splitB 12 9 9 8 19 19 0 0 0 24 23 (box_118) (box_122)

private theorem box_124 : Fills 6 4 5 3 3 7 7 :=
  check_sound
    (Der.P 0 3 2 2 4 (Der.P 2 2 1 1 1 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 1 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_125 : Fills 6 5 5 4 4 6 8 :=
  check_sound
    (Der.P 0 3 2 3 4 (Der.P 2 2 1 4 0 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 1 0 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 2 2 1 4 0 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 1 0 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_126 : Fills 6 9 5 7 7 3 15 :=
  @Fills.splitB 6 4 5 5 3 4 3 4 3 7 8 (box_124) (box_125)

private theorem box_127 : Fills 6 5 5 2 2 10 12 :=
  check_sound
    (Der.P 0 3 1 5 6 (Der.P 2 2 1 0 2 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W)) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 2 2 1 0 2 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W)) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_128 : Fills 6 9 5 4 6 8 18 :=
  @Fills.splitB 6 4 5 5 2 2 4 2 8 6 12 (box_115.swap23) (box_127)

private theorem box_129 : Fills 6 9 10 11 13 11 11 :=
  @Fills.splitC 6 9 5 5 7 4 7 6 3 8 11 (box_126) (box_128)

private theorem box_130 : Fills 6 4 5 3 2 10 6 :=
  check_sound
    (Der.P 0 3 2 4 3 (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 3 2 (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_131 : Fills 6 9 5 6 5 7 14 :=
  @Fills.splitB 6 4 5 5 3 3 2 3 7 6 8 (box_130) (box_95.swap23)

private theorem box_132 : Fills 6 9 5 7 6 5 13 :=
  @Fills.splitB 6 4 5 5 3 4 2 4 5 7 6 (box_110.swap23) (box_125.swap23)

private theorem box_133 : Fills 6 9 10 13 11 12 7 :=
  @Fills.splitC 6 9 5 5 6 7 5 6 7 5 7 (box_131) (box_132)

private theorem box_134 : Fills 12 9 10 24 0 23 18 :=
  @Fills.splitA 6 6 9 10 11 13 0 11 12 11 7 (box_129) (box_133)

private theorem box_135 : Fills 6 9 5 6 7 5 15 :=
  @Fills.splitB 6 4 5 5 3 3 4 3 5 5 10 (box_91.swap23) (box_95)

private theorem box_136 : Fills 6 9 5 6 4 7 15 :=
  @Fills.splitB 6 4 5 5 3 3 1 3 7 7 8 (box_101) (box_95.swap23)

private theorem box_137 : Fills 6 9 10 12 11 12 9 :=
  @Fills.splitC 6 9 5 5 6 6 7 4 5 7 9 (box_135) (box_136)

private theorem box_138 : Fills 2 5 5 1 5 3 3 :=
  check_sound
    (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_139 : Fills 4 5 5 2 4 6 6 :=
  check_sound
    (Der.P 2 2 1 3 1 (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_140 : Fills 6 5 5 3 3 9 9 :=
  @Fills.splitA 2 4 5 5 1 2 3 3 6 3 6 (box_138) (box_139)

private theorem box_141 : Fills 6 9 5 6 5 6 16 :=
  @Fills.splitB 6 4 5 5 3 3 2 3 6 7 9 (box_110.swap23) (box_140)

private theorem box_142 : Fills 6 5 5 3 4 8 9 :=
  check_sound
    (Der.P 0 3 3 4 2 (Der.P 2 2 1 3 1 (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 2 0 0 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 2 3 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_143 : Fills 6 9 5 5 7 6 17 :=
  @Fills.splitB 6 4 5 5 2 3 3 4 6 8 9 (box_94) (box_142)

private theorem box_144 : Fills 6 9 10 11 12 12 11 :=
  @Fills.splitC 6 9 5 5 6 5 5 7 6 6 11 (box_141) (box_143)

private theorem box_145 : Fills 12 9 10 23 0 24 20 :=
  @Fills.splitA 6 6 9 10 12 11 0 12 12 9 11 (box_137) (box_144)

private theorem box_146 : Fills 12 18 10 47 0 0 38 :=
  @Fills.splitB 12 9 9 10 24 23 0 0 0 18 20 (box_134) (box_145)

private theorem box_147 : Fills 12 18 18 85 0 0 0 :=
  @Fills.splitC 12 18 8 10 38 47 0 0 0 0 0 (box_123) (box_146)

private theorem box_148 : Fills 6 10 5 6 6 6 18 :=
  @Fills.splitB 6 5 5 5 3 3 3 3 6 9 9 (box_140) (box_140)

private theorem box_149 : Fills 6 10 10 12 12 12 12 :=
  @Fills.splitC 6 10 5 5 6 6 6 6 6 6 12 (box_148) (box_148)

private theorem box_150 : Fills 12 10 10 24 0 24 24 :=
  @Fills.splitA 6 6 10 10 12 12 0 12 12 12 12 (box_149) (box_149)

private theorem box_151 : Fills 12 20 10 48 0 0 48 :=
  @Fills.splitB 12 10 10 10 24 24 0 0 0 24 24 (box_150) (box_150)

private theorem box_152 : Fills 12 20 20 96 0 0 0 :=
  @Fills.splitC 12 20 10 10 48 48 0 0 0 0 0 (box_151) (box_151)

private theorem box_153 : Fills 6 5 7 4 4 12 9 :=
  check_sound
    (Der.P 2 3 2 3 3 (Der.P 0 3 1 3 3 (Der.P 1 2 1 2 0 (Der.P 0 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 3 1 4 6 (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_154 : Fills 6 10 7 8 8 8 18 :=
  @Fills.splitB 6 5 5 7 4 4 4 4 8 9 9 (box_153) (box_153)

private theorem box_155 : Fills 6 5 3 2 1 6 10 :=
  check_sound
    (Der.P 0 3 1 3 5 (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_156 : Fills 6 5 4 1 3 9 11 :=
  check_sound
    (Der.P 0 3 0 4 7 (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 1 1 0 2 0 Der.U (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_157 : Fills 6 5 7 3 4 15 9 :=
  @Fills.splitC 6 5 3 4 2 1 1 3 6 9 9 (box_155) (box_156)

private theorem box_158 : Fills 6 5 7 5 4 13 6 :=
  check_sound
    (Der.P 2 3 2 0 8 (Der.P 0 3 0 6 3 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U Der.W)))) (Der.P 0 3 2 1 5 (Der.P 1 2 0 2 3 (Der.P 2 2 0 0 3 Der.W (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 1 2 0 (Der.P 0 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 1 3 0 (Der.P 2 2 0 2 2 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_159 : Fills 6 10 7 8 8 10 15 :=
  @Fills.splitB 6 5 5 7 3 5 4 4 10 9 6 (box_157) (box_158)

private theorem box_160 : Fills 12 10 7 16 0 18 33 :=
  @Fills.splitA 6 6 10 7 8 8 0 8 10 18 15 (box_154) (box_159)

private theorem box_161 : Fills 6 5 7 4 5 12 8 :=
  @Fills.splitC 6 5 3 4 2 2 1 4 6 6 8 (box_155) (box_115)

private theorem box_162 : Fills 6 6 3 3 2 3 13 :=
  check_sound
    (Der.P 1 3 3 1 3 (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_163 : Fills 6 6 4 2 2 8 14 :=
  check_sound
    (Der.P 1 3 1 1 7 (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_164 : Fills 6 6 7 5 4 11 11 :=
  @Fills.splitC 6 6 3 4 3 2 2 2 3 8 11 (box_162) (box_163)

private theorem box_165 : Fills 6 11 7 9 9 7 19 :=
  @Fills.splitB 6 5 6 7 4 5 5 4 7 8 11 (box_161) (box_164)

private theorem box_166 : Fills 6 6 3 4 2 3 9 :=
  check_sound
    (Der.P 1 3 1 1 7 (Der.P 0 3 0 3 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_167 : Fills 6 2 4 1 1 10 3 :=
  check_sound
    (Der.P 0 3 0 5 2 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_168 : Fills 6 4 4 1 2 10 8 :=
  check_sound
    (Der.P 0 2 1 3 2 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 3 (Der.P 1 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_169 : Fills 6 6 4 2 3 9 11 :=
  @Fills.splitB 6 2 4 4 1 1 1 2 9 3 8 (box_167) (box_168)

private theorem box_170 : Fills 6 6 7 6 5 12 7 :=
  @Fills.splitC 6 6 3 4 4 2 2 3 3 9 7 (box_166) (box_169)

private theorem box_171 : Fills 6 11 7 9 9 9 16 :=
  @Fills.splitB 6 5 6 7 3 6 4 5 9 9 7 (box_157) (box_170)

private theorem box_172 : Fills 12 11 7 18 0 16 35 :=
  @Fills.splitA 6 6 11 7 9 9 0 7 9 19 16 (box_165) (box_171)

private theorem box_173 : Fills 12 21 7 34 0 0 68 :=
  @Fills.splitB 12 10 11 7 16 18 0 0 0 33 35 (box_160) (box_172)

private theorem box_174 : Fills 12 10 14 32 0 36 17 :=
  @Fills.splitC 12 10 7 7 16 16 0 0 18 18 17 (box_160) (box_160)

private theorem box_175 : Fills 12 11 14 36 0 32 17 :=
  @Fills.splitC 12 11 7 7 18 18 0 0 16 16 17 (box_172) (box_172)

private theorem box_176 : Fills 12 21 14 68 0 0 34 :=
  @Fills.splitB 12 10 11 14 32 36 0 0 0 17 17 (box_174) (box_175)

private theorem box_177 : Fills 12 21 21 102 0 0 0 :=
  @Fills.splitC 12 21 7 14 34 68 0 0 0 0 0 (box_173) (box_176)

private theorem box_178 : Fills 6 6 2 0 2 5 15 :=
  check_sound
    (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_179 : Fills 6 6 4 3 4 5 12 :=
  check_sound
    (Der.P 1 3 2 2 5 (Der.P 0 3 1 1 4 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.W))) (Der.P 1 1 0 2 0 Der.U (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 1 6 (Der.P 2 2 0 2 0 (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 3 0 Der.U (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_180 : Fills 6 6 6 3 6 10 12 :=
  @Fills.splitC 6 6 2 4 0 3 2 4 5 5 12 (box_178) (box_179)

private theorem box_181 : Fills 6 6 6 6 3 11 6 :=
  check_sound
    (Der.P 2 3 3 2 5 (Der.P 1 3 3 1 1 (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 1 3 3 0 2 (Der.P 0 3 3 2 0 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_182 : Fills 12 6 6 9 0 21 18 :=
  @Fills.splitA 6 6 6 6 3 6 0 10 11 12 6 (box_180) (box_181)

private theorem box_183 : Fills 6 6 3 0 1 9 16 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 3 6 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_184 : Fills 6 6 6 3 3 12 13 :=
  @Fills.splitC 6 6 3 3 3 0 2 1 3 9 13 (box_162) (box_183)

private theorem box_185 : Fills 12 6 6 6 0 24 26 :=
  @Fills.splitA 6 6 6 6 3 3 0 12 12 13 13 (box_184) (box_184)

private theorem box_186 : Fills 12 12 6 15 0 15 44 :=
  @Fills.splitB 12 6 6 6 9 6 0 0 15 18 26 (box_182) (box_185)

private theorem box_187 : Fills 12 12 12 30 0 30 29 :=
  @Fills.splitC 12 12 6 6 15 15 0 0 15 15 29 (box_186) (box_186)

private theorem box_188 : Fills 12 6 12 12 0 48 20 :=
  @Fills.splitC 12 6 6 6 6 6 0 0 24 24 20 (box_185) (box_185)

private theorem box_189 : Fills 6 3 6 3 2 11 4 :=
  check_sound
    (Der.P 2 3 3 1 2 (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 0 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_190 : Fills 6 4 6 1 3 13 10 :=
  check_sound
    (Der.P 2 2 0 1 5 (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 1 3 2 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_191 : Fills 6 7 6 4 5 10 14 :=
  @Fills.splitB 6 3 4 6 3 1 2 3 10 4 10 (box_189) (box_190)

private theorem box_192 : Fills 12 7 6 9 0 21 25 :=
  @Fills.splitA 6 6 7 6 4 5 0 10 11 14 11 (box_191) (box_164.swap23)

private theorem box_193 : Fills 12 7 12 18 0 42 16 :=
  @Fills.splitC 12 7 6 6 9 9 0 0 21 21 16 (box_192) (box_192)

private theorem box_194 : Fills 12 13 12 30 0 30 36 :=
  @Fills.splitB 12 6 7 12 12 18 0 0 30 20 16 (box_188) (box_193)

private theorem box_195 : Fills 12 25 12 60 0 0 65 :=
  @Fills.splitB 12 12 13 12 30 30 0 0 0 29 36 (box_187) (box_194)

private theorem box_196 : Fills 12 1 13 0 0 65 7 :=
  check_sound
    Der.U
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_197 : Fills 6 4 6 3 2 12 7 :=
  check_sound
    (Der.P 2 3 2 1 5 (Der.P 0 3 0 3 5 (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_198 : Fills 6 6 2 0 1 6 15 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 3 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_199 : Fills 6 6 4 3 3 6 12 :=
  check_sound
    (Der.P 1 2 1 1 4 (Der.P 0 3 0 3 3 (Der.P 2 2 0 0 3 Der.W (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 3 0 4 5 (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_200 : Fills 6 6 6 3 4 12 12 :=
  @Fills.splitC 6 6 2 4 0 3 1 3 6 6 12 (box_198) (box_199)

private theorem box_201 : Fills 6 10 6 6 6 9 19 :=
  @Fills.splitB 6 4 6 6 3 3 2 4 9 7 12 (box_197) (box_200)

private theorem box_202 : Fills 12 10 6 12 0 18 38 :=
  @Fills.splitA 6 6 10 6 6 6 0 9 9 19 19 (box_201) (box_201)

private theorem box_203 : Fills 6 5 7 4 3 13 9 :=
  check_sound
    (Der.P 2 3 2 3 3 (Der.P 0 3 1 3 3 (Der.P 1 2 1 2 0 (Der.P 0 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 3 0 6 6 (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_204 : Fills 6 10 7 8 6 9 18 :=
  @Fills.splitB 6 5 5 7 4 4 3 3 9 9 9 (box_203) (box_203)

private theorem box_205 : Fills 6 10 7 6 8 12 18 :=
  @Fills.splitB 6 5 5 7 3 3 4 4 12 9 9 (box_157) (box_157)

private theorem box_206 : Fills 12 10 7 14 0 21 36 :=
  @Fills.splitA 6 6 10 7 8 6 0 9 12 18 18 (box_204) (box_205)

private theorem box_207 : Fills 12 10 13 26 0 39 24 :=
  @Fills.splitC 12 10 6 7 12 14 0 0 18 21 24 (box_202) (box_206)

private theorem box_208 : Fills 12 13 6 18 0 12 43 :=
  @Fills.splitB 12 6 7 6 9 9 0 0 12 18 25 (box_182) (box_192)

private theorem box_209 : Fills 12 5 7 7 0 28 18 :=
  @Fills.splitA 6 6 5 7 4 3 0 13 15 9 9 (box_203) (box_157)

private theorem box_210 : Fills 6 8 7 8 6 8 12 :=
  @Fills.splitB 6 4 4 7 4 4 3 3 8 6 6 (box_37.swap23) (box_37.swap23)

private theorem box_211 : Fills 6 4 3 1 2 7 7 :=
  check_sound
    (Der.P 0 3 0 6 1 (Der.P 1 2 0 2 0 (Der.P 2 1 0 0 3 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 0 0 3 Der.U (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_212 : Fills 6 4 7 3 4 16 5 :=
  @Fills.splitC 6 4 3 4 1 2 2 2 7 9 5 (box_211) (box_65.swap23)

private theorem box_213 : Fills 6 8 7 6 8 13 10 :=
  @Fills.splitB 6 4 4 7 3 3 4 4 13 5 5 (box_212) (box_212)

private theorem box_214 : Fills 12 8 7 14 0 21 22 :=
  @Fills.splitA 6 6 8 7 8 6 0 8 13 12 10 (box_210) (box_213)

private theorem box_215 : Fills 12 13 7 21 0 14 40 :=
  @Fills.splitB 12 5 8 7 7 14 0 0 14 18 22 (box_209) (box_214)

private theorem box_216 : Fills 12 13 13 39 0 26 22 :=
  @Fills.splitC 12 13 6 7 18 21 0 0 12 14 22 (box_208) (box_215)

private theorem box_217 : Fills 12 23 13 65 0 0 46 :=
  @Fills.splitB 12 10 13 13 26 39 0 0 0 24 22 (box_207) (box_216)

private theorem box_218 : Fills 12 24 13 65 0 0 53 :=
  @Fills.splitB 12 1 23 13 0 65 0 0 0 7 46 (box_196) (box_217)

private theorem box_219 : Fills 12 25 13 65 0 0 60 :=
  @Fills.splitB 12 1 24 13 0 65 0 0 0 7 53 (box_196) (box_218)

private theorem box_220 : Fills 12 25 25 125 0 0 0 :=
  @Fills.splitC 12 25 12 13 60 65 0 0 0 0 0 (box_195) (box_219)

private theorem box_221 : Fills 2 6 6 1 6 4 4 :=
  check_sound
    (Der.P 2 2 0 1 2 (Der.P 1 3 0 0 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_222 : Fills 2 7 6 2 7 3 4 :=
  check_sound
    (Der.P 1 3 1 2 2 (Der.P 2 3 0 0 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_223 : Fills 2 13 6 3 13 2 8 :=
  @Fills.splitB 2 6 7 6 1 2 6 7 2 4 4 (box_221) (box_222)

private theorem box_224 : Fills 2 6 7 1 7 5 4 :=
  check_sound
    (Der.P 2 3 0 2 3 (Der.P 1 3 0 0 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 1 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_225 : Fills 2 7 7 2 7 4 4 :=
  check_sound
    (Der.P 2 2 1 1 1 (Der.P 1 3 0 0 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 3 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_226 : Fills 2 13 7 3 14 3 8 :=
  @Fills.splitB 2 6 7 7 1 2 7 7 3 4 4 (box_224) (box_225)

private theorem box_227 : Fills 2 13 13 6 27 5 5 :=
  @Fills.splitC 2 13 6 7 3 3 13 14 2 3 5 (box_223) (box_226)

private theorem box_228 : Fills 2 13 6 2 13 3 9 :=
  @Fills.splitB 2 6 7 6 1 1 6 7 3 4 5 (box_221) (box_224.swap23)

private theorem box_229 : Fills 2 13 13 5 27 6 6 :=
  @Fills.splitC 2 13 6 7 2 3 13 14 3 3 6 (box_228) (box_226)

private theorem box_230 : Fills 2 26 13 11 54 0 11 :=
  @Fills.splitB 2 13 13 13 6 5 27 27 0 5 6 (box_227) (box_229)

private theorem box_231 : Fills 2 7 7 2 8 4 4 :=
  check_sound
    (Der.P 2 3 1 2 2 (Der.P 1 3 0 0 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 3 0 2 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_232 : Fills 2 13 7 3 15 3 8 :=
  @Fills.splitB 2 6 7 7 1 2 7 8 3 4 4 (box_224) (box_231)

private theorem box_233 : Fills 2 13 13 6 28 5 5 :=
  @Fills.splitC 2 13 6 7 3 3 13 15 2 3 5 (box_223) (box_232)

private theorem box_234 : Fills 2 26 13 11 55 0 11 :=
  @Fills.splitB 2 13 13 13 6 5 28 27 0 5 6 (box_233) (box_229)

private theorem box_235 : Fills 2 26 26 22 109 0 0 :=
  @Fills.splitC 2 26 13 13 11 11 54 55 0 0 0 (box_230) (box_234)

private theorem box_236 : Fills 5 6 6 3 3 10 10 :=
  check_sound
    (Der.P 2 3 3 0 4 (Der.P 0 2 0 3 4 (Der.P 1 3 0 3 1 (Der.P 1 1 0 0 1 Der.U Der.W) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W)))) (Der.P 1 3 0 3 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_237 : Fills 5 6 2 1 1 3 13 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_238 : Fills 5 6 4 2 2 6 12 :=
  check_sound
    (Der.P 1 3 1 1 6 (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_239 : Fills 5 6 6 3 3 9 11 :=
  @Fills.splitC 5 6 2 4 1 2 1 2 3 6 11 (box_237) (box_238)

private theorem box_240 : Fills 10 6 6 6 0 19 21 :=
  @Fills.splitA 5 5 6 6 3 3 0 10 9 10 11 (box_236) (box_239)

private theorem box_241 : Fills 4 6 6 2 5 7 9 :=
  check_sound
    (Der.P 2 2 1 3 1 (Der.P 1 3 0 2 5 (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 1 1 2 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_242 : Fills 6 6 6 3 4 11 13 :=
  check_sound
    (Der.P 2 3 3 2 3 (Der.P 1 3 3 1 3 (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 1 3 0 1 8 (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_243 : Fills 10 6 6 5 2 18 22 :=
  @Fills.splitA 4 6 6 6 2 3 2 7 11 9 13 (box_241) (box_242)

private theorem box_244 : Fills 10 6 12 11 2 37 16 :=
  @Fills.splitC 10 6 6 6 6 5 0 2 19 18 16 (box_240) (box_243)

private theorem box_245 : Fills 5 3 6 2 3 9 4 :=
  check_sound
    (Der.P 2 3 1 3 2 (Der.P 0 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U))))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_246 : Fills 5 4 6 2 2 9 8 :=
  check_sound
    (Der.P 2 3 0 2 5 (Der.P 0 2 0 2 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 0 2 0 2 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_247 : Fills 5 7 6 4 5 7 12 :=
  @Fills.splitB 5 3 4 6 2 2 3 2 7 4 8 (box_245) (box_246)

private theorem box_248 : Fills 5 3 6 0 3 13 6 :=
  check_sound
    (Der.P 2 3 0 3 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_249 : Fills 5 4 6 2 4 11 5 :=
  check_sound
    (Der.P 2 3 1 0 8 (Der.P 0 2 1 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 0 3 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 1 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_250 : Fills 5 7 6 2 7 11 11 :=
  @Fills.splitB 5 3 4 6 0 2 3 4 11 6 5 (box_248) (box_249)

private theorem box_251 : Fills 10 7 6 6 3 18 23 :=
  @Fills.splitA 5 5 7 6 4 2 3 7 11 12 11 (box_247) (box_250)

private theorem box_252 : Fills 10 7 12 12 6 36 17 :=
  @Fills.splitC 10 7 6 6 6 6 3 3 18 18 17 (box_251) (box_251)

private theorem box_253 : Fills 10 13 12 23 8 25 33 :=
  @Fills.splitB 10 6 7 12 11 12 2 6 25 16 17 (box_244) (box_252)

private theorem box_254 : Fills 4 6 2 1 1 3 8 :=
  check_sound
    (Der.P 1 3 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_255 : Fills 4 6 4 2 5 4 7 :=
  check_sound
    (Der.P 1 3 1 2 4 (Der.P 2 2 0 2 2 (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_256 : Fills 4 6 6 3 6 7 6 :=
  @Fills.splitC 4 6 2 4 1 2 1 5 3 4 6 (box_254) (box_255)

private theorem box_257 : Fills 6 6 6 3 6 11 11 :=
  check_sound
    (Der.P 2 3 3 3 3 (Der.P 1 3 3 2 1 (Der.P 0 3 3 0 0 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 1 0 2 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.W))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 1 3 0 2 6 (Der.P 0 3 0 4 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_258 : Fills 10 6 6 6 3 18 17 :=
  @Fills.splitA 4 6 6 6 3 3 3 7 11 6 11 (box_256) (box_257)

private theorem box_259 : Fills 10 6 12 12 6 36 11 :=
  @Fills.splitC 10 6 6 6 6 6 3 3 18 18 11 (box_258) (box_258)

private theorem box_260 : Fills 5 4 6 3 1 10 6 :=
  check_sound
    (Der.P 2 2 2 0 2 (Der.P 0 2 1 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 3 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_261 : Fills 5 7 6 3 4 10 12 :=
  @Fills.splitB 5 3 4 6 0 3 3 1 10 6 6 (box_248) (box_260)

private theorem box_262 : Fills 10 7 6 6 1 20 24 :=
  @Fills.splitA 5 5 7 6 3 3 1 10 10 12 12 (box_261) (box_261)

private theorem box_263 : Fills 5 3 6 1 3 11 5 :=
  check_sound
    (Der.P 2 3 0 3 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_264 : Fills 5 4 6 3 3 9 5 :=
  check_sound
    (Der.P 2 3 2 2 3 (Der.P 0 2 1 2 1 (Der.P 1 2 0 3 0 Der.W (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 0 2 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_265 : Fills 5 7 6 4 6 8 10 :=
  @Fills.splitB 5 3 4 6 1 3 3 3 8 5 5 (box_263) (box_264)

private theorem box_266 : Fills 5 3 6 1 3 9 6 :=
  check_sound
    (Der.P 2 2 0 2 2 (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_267 : Fills 5 4 6 2 4 8 7 :=
  check_sound
    (Der.P 2 3 1 2 4 (Der.P 0 2 0 3 2 (Der.P 1 2 0 3 0 Der.W (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 0 0 3 Der.U (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 0 3 2 (Der.P 1 2 0 3 0 Der.W (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 0 0 3 Der.U (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_268 : Fills 5 7 6 3 7 7 13 :=
  @Fills.splitB 5 3 4 6 1 2 3 4 7 6 7 (box_266) (box_267)

private theorem box_269 : Fills 10 7 6 7 3 15 23 :=
  @Fills.splitA 5 5 7 6 4 3 3 8 7 10 13 (box_265) (box_268)

private theorem box_270 : Fills 10 7 12 13 4 35 17 :=
  @Fills.splitC 10 7 6 6 6 7 1 3 20 15 17 (box_262) (box_269)

private theorem box_271 : Fills 10 13 12 25 10 23 28 :=
  @Fills.splitB 10 6 7 12 12 13 6 4 23 11 17 (box_259) (box_270)

private theorem box_272 : Fills 10 26 12 48 18 0 61 :=
  @Fills.splitB 10 13 13 12 23 25 8 10 0 33 28 (box_253) (box_271)

private theorem box_273 : Fills 5 6 6 5 3 9 6 :=
  check_sound
    (Der.P 2 3 1 0 8 (Der.P 1 3 0 0 6 (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 1 3 1 3 3 (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U))))) (Der.P 0 2 0 0 4 (Der.P 2 1 0 1 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_274 : Fills 5 6 6 2 6 9 11 :=
  check_sound
    (Der.P 2 3 0 3 6 (Der.P 1 3 0 3 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))) (Der.P 1 3 1 3 3 (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U))))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_275 : Fills 10 6 6 7 1 18 17 :=
  @Fills.splitA 5 5 6 6 5 2 1 9 9 6 11 (box_273) (box_274)

private theorem box_276 : Fills 10 12 6 13 1 12 38 :=
  @Fills.splitB 10 6 6 6 6 7 0 1 12 21 17 (box_240) (box_275)

private theorem box_277 : Fills 5 6 8 4 4 12 10 :=
  @Fills.splitC 5 6 4 4 2 2 2 2 6 6 10 (box_238) (box_238)

private theorem box_278 : Fills 5 6 8 4 4 16 7 :=
  @Fills.splitC 5 6 4 4 2 2 2 2 8 8 7 (box_246.swap23) (box_246.swap23)

private theorem box_279 : Fills 10 6 8 8 0 28 17 :=
  @Fills.splitA 5 5 6 8 4 4 0 12 16 10 7 (box_277) (box_278)

private theorem box_280 : Fills 4 6 4 2 1 6 8 :=
  check_sound
    (Der.P 1 3 0 0 6 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_281 : Fills 4 6 4 1 3 6 9 :=
  check_sound
    (Der.P 1 2 1 1 2 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 0 2 0 4 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_282 : Fills 4 6 8 3 4 12 7 :=
  @Fills.splitC 4 6 4 4 2 1 1 3 6 6 7 (box_280) (box_281)

private theorem box_283 : Fills 6 4 4 1 0 10 11 :=
  check_sound
    (Der.P 0 2 1 3 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_284 : Fills 6 6 4 2 1 9 14 :=
  @Fills.splitB 6 2 4 4 1 1 1 0 9 3 11 (box_167) (box_283)

private theorem box_285 : Fills 6 6 8 4 3 17 12 :=
  @Fills.splitC 6 6 4 4 2 2 2 1 8 9 12 (box_163) (box_284)

private theorem box_286 : Fills 10 6 8 7 0 29 19 :=
  @Fills.splitA 4 6 6 8 3 4 0 12 17 7 12 (box_282) (box_285)

private theorem box_287 : Fills 10 12 8 15 0 21 36 :=
  @Fills.splitB 10 6 6 8 8 7 0 0 21 17 19 (box_279) (box_286)

private theorem box_288 : Fills 10 12 14 28 1 33 23 :=
  @Fills.splitC 10 12 6 8 13 15 1 0 12 21 23 (box_276) (box_287)

private theorem box_289 : Fills 5 7 3 3 3 3 10 :=
  check_sound
    (Der.P 1 3 1 0 7 (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 0 2 0 2 2 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U))) (Der.P 1 2 1 2 0 (Der.P 0 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_290 : Fills 5 7 4 1 3 9 12 :=
  check_sound
    (Der.P 1 3 0 2 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 2 0 4 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_291 : Fills 5 7 7 4 6 12 9 :=
  @Fills.splitC 5 7 3 4 3 1 3 3 3 9 9 (box_289) (box_290)

private theorem box_292 : Fills 5 7 3 2 3 4 12 :=
  check_sound
    (Der.P 1 3 1 0 7 (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 0 2 0 1 4 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_293 : Fills 5 7 4 2 3 7 12 :=
  check_sound
    (Der.P 1 3 1 2 4 (Der.P 0 2 0 2 3 (Der.P 2 2 0 3 0 Der.W (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 3 0 Der.U (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 0 3 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_294 : Fills 5 7 7 4 6 11 10 :=
  @Fills.splitC 5 7 3 4 2 2 3 3 4 7 10 (box_292) (box_293)

private theorem box_295 : Fills 10 7 7 8 2 23 19 :=
  @Fills.splitA 5 5 7 7 4 4 2 12 11 9 10 (box_291) (box_294)

private theorem box_296 : Fills 3 7 7 0 7 7 11 :=
  check_sound
    (Der.P 2 3 0 3 3 (Der.P 1 3 0 1 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 3 0 0 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_297 : Fills 7 7 3 2 0 9 18 :=
  check_sound
    (Der.P 1 2 1 0 4 (Der.P 0 3 1 3 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 3 Der.U (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 1 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 3 Der.U (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U Der.W))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_298 : Fills 7 3 4 1 0 12 9 :=
  check_sound
    (Der.P 0 3 0 3 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_299 : Fills 7 4 4 4 0 9 6 :=
  check_sound
    (Der.P 0 3 2 4 2 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_300 : Fills 7 7 4 5 0 8 15 :=
  @Fills.splitB 7 3 4 4 1 4 0 0 8 9 6 (box_298) (box_299)

private theorem box_301 : Fills 7 7 7 7 0 17 13 :=
  @Fills.splitC 7 7 3 4 2 5 0 0 9 8 13 (box_297) (box_300)

private theorem box_302 : Fills 10 7 7 7 0 24 24 :=
  @Fills.splitA 3 7 7 7 0 7 0 7 17 11 13 (box_296) (box_301)

private theorem box_303 : Fills 10 14 7 15 2 16 43 :=
  @Fills.splitB 10 7 7 7 8 7 2 0 16 19 24 (box_295) (box_302)

private theorem box_304 : Fills 7 7 2 0 0 8 21 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 3 6 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_305 : Fills 7 3 5 3 0 12 6 :=
  check_sound
    (Der.P 0 3 1 5 3 (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 0 1 0 4 0 Der.U (Der.P 2 2 2 0 0 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_306 : Fills 7 4 5 4 0 11 8 :=
  check_sound
    (Der.P 0 3 2 6 2 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_307 : Fills 7 7 5 7 0 8 14 :=
  @Fills.splitB 7 3 4 5 3 4 0 0 8 6 8 (box_305) (box_306)

private theorem box_308 : Fills 7 7 7 7 0 16 14 :=
  @Fills.splitC 7 7 2 5 0 7 0 0 8 8 14 (box_304) (box_307)

private theorem box_309 : Fills 10 7 7 7 0 23 25 :=
  @Fills.splitA 3 7 7 7 0 7 0 7 16 11 14 (box_296) (box_308)

private theorem box_310 : Fills 4 7 3 0 4 5 11 :=
  check_sound
    (Der.P 1 3 0 3 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_311 : Fills 4 7 4 3 5 3 8 :=
  check_sound
    (Der.P 1 3 1 2 4 (Der.P 2 2 0 2 2 (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 3 (Der.P 1 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_312 : Fills 4 7 7 3 9 8 8 :=
  @Fills.splitC 4 7 3 4 0 3 4 5 5 3 8 (box_310) (box_311)

private theorem box_313 : Fills 6 7 3 3 1 6 12 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 3 6 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 2 2 2 (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_314 : Fills 6 3 4 2 1 8 5 :=
  check_sound
    (Der.P 0 3 0 5 3 (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_315 : Fills 6 7 4 5 3 5 10 :=
  @Fills.splitB 6 3 4 4 2 3 1 2 5 5 5 (box_314) (box_33.swap23)

private theorem box_316 : Fills 6 7 7 8 4 11 7 :=
  @Fills.splitC 6 7 3 4 3 5 1 3 6 5 7 (box_313) (box_315)

private theorem box_317 : Fills 10 7 7 11 1 19 15 :=
  @Fills.splitA 4 6 7 7 3 8 1 8 11 8 7 (box_312) (box_316)

private theorem box_318 : Fills 10 14 7 18 1 12 40 :=
  @Fills.splitB 10 7 7 7 7 11 0 1 12 25 15 (box_309) (box_317)

private theorem box_319 : Fills 10 14 14 33 3 28 25 :=
  @Fills.splitC 10 14 7 7 15 18 2 1 16 12 25 (box_303) (box_318)

private theorem box_320 : Fills 10 26 14 61 4 0 48 :=
  @Fills.splitB 10 12 14 14 28 33 1 3 0 23 25 (box_288) (box_319)

private theorem box_321 : Fills 10 26 26 109 22 0 0 :=
  @Fills.splitC 10 26 12 14 48 61 18 4 0 0 0 (box_272) (box_320)

private theorem box_322 : Fills 12 26 26 131 0 0 0 :=
  @Fills.splitA 2 10 26 26 22 109 0 0 0 0 0 (box_235) (box_321)

private theorem box_323 : Fills 6 4 3 1 0 7 11 :=
  check_sound
    (Der.P 0 2 1 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_324 : Fills 6 4 7 2 0 17 10 :=
  @Fills.splitC 6 4 3 4 1 1 0 0 7 10 10 (box_323) (box_283)

private theorem box_325 : Fills 6 4 3 0 1 9 10 :=
  check_sound
    (Der.P 0 3 0 3 7 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.U)))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_326 : Fills 6 4 4 1 2 9 9 :=
  check_sound
    (Der.P 0 2 1 3 2 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 3 (Der.P 2 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_327 : Fills 6 4 7 1 3 18 9 :=
  @Fills.splitC 6 4 3 4 0 1 1 2 9 9 9 (box_325) (box_326)

private theorem box_328 : Fills 6 8 7 3 3 16 19 :=
  @Fills.splitB 6 4 4 7 2 1 0 3 16 10 9 (box_324) (box_327)

private theorem box_329 : Fills 6 4 3 1 1 8 8 :=
  check_sound
    (Der.P 0 3 0 4 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_330 : Fills 6 4 7 2 3 18 7 :=
  @Fills.splitC 6 4 3 4 1 1 1 2 8 10 7 (box_329) (box_168)

private theorem box_331 : Fills 6 4 3 0 0 9 12 :=
  check_sound
    (Der.P 0 3 0 3 8 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_332 : Fills 6 4 7 1 0 19 11 :=
  @Fills.splitC 6 4 3 4 0 1 0 0 9 10 11 (box_331) (box_283)

private theorem box_333 : Fills 6 8 7 3 3 17 18 :=
  @Fills.splitB 6 4 4 7 2 1 3 0 17 7 11 (box_330) (box_332)

private theorem box_334 : Fills 12 8 7 6 0 33 37 :=
  @Fills.splitA 6 6 8 7 3 3 0 16 17 19 18 (box_328) (box_333)

private theorem box_335 : Fills 6 4 4 1 2 7 11 :=
  check_sound
    (Der.P 0 2 1 2 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_336 : Fills 6 4 7 2 2 14 10 :=
  @Fills.splitC 6 4 3 4 1 1 0 2 7 7 10 (box_323) (box_335)

private theorem box_337 : Fills 6 4 7 4 2 12 7 :=
  check_sound
    (Der.P 2 3 2 0 6 (Der.P 0 3 1 2 6 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 0 3 0 3 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 2 3 (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_338 : Fills 6 8 7 6 4 10 17 :=
  @Fills.splitB 6 4 4 7 2 4 2 2 10 10 7 (box_336) (box_337)

private theorem box_339 : Fills 6 4 7 2 3 16 8 :=
  check_sound
    (Der.P 2 3 1 1 7 (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 0 2 1 3 2 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 3 (Der.P 2 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_340 : Fills 6 8 7 4 6 14 16 :=
  @Fills.splitB 6 4 4 7 2 2 3 3 14 8 8 (box_339) (box_339)

private theorem box_341 : Fills 12 8 7 10 0 24 33 :=
  @Fills.splitA 6 6 8 7 6 4 0 10 14 17 16 (box_338) (box_340)

private theorem box_342 : Fills 12 8 14 16 0 57 27 :=
  @Fills.splitC 12 8 7 7 6 10 0 0 33 24 27 (box_334) (box_341)

private theorem box_343 : Fills 6 8 7 2 6 17 18 :=
  @Fills.splitB 6 4 4 7 1 1 3 3 17 9 9 (box_327) (box_327)

private theorem box_344 : Fills 6 4 7 3 1 17 7 :=
  check_sound
    (Der.P 2 3 1 1 7 (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 0 3 1 5 4 (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_345 : Fills 6 8 7 6 2 14 14 :=
  @Fills.splitB 6 4 4 7 3 3 1 1 14 7 7 (box_344) (box_344)

private theorem box_346 : Fills 12 8 7 8 0 31 32 :=
  @Fills.splitA 6 6 8 7 2 6 0 17 14 18 14 (box_343) (box_345)

private theorem box_347 : Fills 6 8 7 6 6 11 14 :=
  @Fills.splitB 6 4 4 7 3 3 3 3 11 7 7 (box_85) (box_85)

private theorem box_348 : Fills 12 8 7 12 0 22 28 :=
  @Fills.splitA 6 6 8 7 6 6 0 11 11 14 14 (box_347) (box_347)

private theorem box_349 : Fills 12 8 14 20 0 53 20 :=
  @Fills.splitC 12 8 7 7 8 12 0 0 31 22 20 (box_346) (box_348)

private theorem box_350 : Fills 12 16 14 36 0 37 47 :=
  @Fills.splitB 12 8 8 14 16 20 0 0 37 27 20 (box_342) (box_349)

private theorem box_351 : Fills 5 2 7 1 1 16 3 :=
  check_sound
    (Der.P 2 3 0 0 9 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 2 0 2 2 (Der.P 2 2 0 1 1 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_352 : Fills 7 2 7 1 1 21 5 :=
  check_sound
    (Der.P 2 3 0 0 12 (Der.P 0 3 0 6 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 3 0 3 3 (Der.P 2 2 0 0 3 Der.W (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_353 : Fills 12 2 7 2 0 37 8 :=
  @Fills.splitA 5 7 2 7 1 1 0 16 21 3 5 (box_351) (box_352)

private theorem box_354 : Fills 4 2 7 1 2 8 3 :=
  check_sound
    (Der.P 2 3 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_355 : Fills 8 2 7 2 1 23 4 :=
  check_sound
    (Der.P 0 3 2 6 1 (Der.P 2 3 1 0 3 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 2 0 0 3 Der.W (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 2 3 0 1 8 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 4 1 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_356 : Fills 12 2 7 3 0 31 7 :=
  @Fills.splitA 4 8 2 7 1 2 0 8 23 3 4 (box_354) (box_355)

private theorem box_357 : Fills 12 2 14 5 0 68 5 :=
  @Fills.splitC 12 2 7 7 2 3 0 0 37 31 5 (box_353) (box_356)

private theorem box_358 : Fills 6 6 7 2 4 16 14 :=
  check_sound
    (Der.P 2 3 0 2 8 (Der.P 1 3 0 1 8 (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 1 3 1 1 7 (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_359 : Fills 6 6 3 3 1 5 11 :=
  check_sound
    (Der.P 1 3 3 0 3 (Der.P 0 3 3 2 0 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U Der.W))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_360 : Fills 6 6 4 1 1 12 13 :=
  check_sound
    (Der.P 1 2 0 1 4 (Der.P 0 2 0 3 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 1 3 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_361 : Fills 6 6 7 4 2 17 10 :=
  @Fills.splitC 6 6 3 4 3 1 1 1 5 12 10 (box_359) (box_360)

private theorem box_362 : Fills 12 6 7 6 0 33 24 :=
  @Fills.splitA 6 6 6 7 2 4 0 16 17 14 10 (box_358) (box_361)

private theorem box_363 : Fills 12 6 14 15 0 58 15 :=
  @Fills.splitC 12 6 7 7 9 6 0 0 25 33 15 (box_192.swap23) (box_362)

private theorem box_364 : Fills 2 9 7 1 7 6 6 :=
  check_sound
    (Der.P 1 3 0 0 3 (Der.P 2 3 0 0 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 3 0 3 3 (Der.P 1 3 0 3 1 (Der.P 1 1 0 0 1 Der.U Der.W) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 3 0 2 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_365 : Fills 4 4 7 2 3 8 6 :=
  check_sound
    (Der.P 2 3 0 1 5 (Der.P 2 1 0 0 2 Der.U (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 1 0 1 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_366 : Fills 4 4 7 1 4 12 5 :=
  check_sound
    (Der.P 2 3 1 2 4 (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_367 : Fills 8 4 7 3 2 20 11 :=
  @Fills.splitA 4 4 4 7 2 1 2 8 12 6 5 (box_365) (box_366)

private theorem box_368 : Fills 2 5 7 3 0 4 2 :=
  check_sound
    (Der.P 2 3 1 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 1 0 1 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_369 : Fills 6 5 7 0 3 16 16 :=
  check_sound
    (Der.P 2 3 0 2 6 (Der.P 0 3 0 3 8 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 1 2 0 0 7 (Der.P 0 3 0 4 4 (Der.P 2 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 3 0 3 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_370 : Fills 8 5 7 3 0 20 18 :=
  @Fills.splitA 2 6 5 7 3 0 0 4 16 2 16 (box_368) (box_369)

private theorem box_371 : Fills 8 9 7 6 2 17 29 :=
  @Fills.splitB 8 4 5 7 3 3 2 0 17 11 18 (box_367) (box_370)

private theorem box_372 : Fills 10 9 7 7 1 23 35 :=
  @Fills.splitA 2 8 9 7 1 6 1 6 17 6 29 (box_364) (box_371)

private theorem box_373 : Fills 12 9 7 8 0 29 41 :=
  @Fills.splitA 2 10 9 7 1 7 0 6 23 6 35 (box_364) (box_372)

private theorem box_374 : Fills 6 5 3 1 3 6 10 :=
  check_sound
    (Der.P 0 3 0 3 6 (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_375 : Fills 6 5 4 1 2 11 10 :=
  check_sound
    (Der.P 0 3 0 7 4 (Der.P 1 2 0 2 1 (Der.P 0 1 0 3 0 Der.U (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_376 : Fills 6 5 7 2 5 17 9 :=
  @Fills.splitC 6 5 3 4 1 1 3 2 6 11 9 (box_374) (box_375)

private theorem box_377 : Fills 6 9 7 4 5 15 19 :=
  @Fills.splitB 6 4 5 7 2 2 0 5 15 10 9 (box_324) (box_376)

private theorem box_378 : Fills 6 4 7 1 2 16 11 :=
  @Fills.splitC 6 4 3 4 0 1 0 2 9 7 11 (box_331) (box_335)

private theorem box_379 : Fills 6 5 3 2 1 5 12 :=
  check_sound
    (Der.P 0 3 1 2 7 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_380 : Fills 6 5 4 2 1 8 12 :=
  check_sound
    (Der.P 0 3 1 4 6 (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_381 : Fills 6 5 7 4 2 13 10 :=
  @Fills.splitC 6 5 3 4 2 2 1 1 5 8 10 (box_379) (box_380)

private theorem box_382 : Fills 6 9 7 5 4 12 21 :=
  @Fills.splitB 6 4 5 7 1 4 2 2 12 11 10 (box_378) (box_381)

private theorem box_383 : Fills 12 9 7 9 0 27 40 :=
  @Fills.splitA 6 6 9 7 4 5 0 15 12 19 21 (box_377) (box_382)

private theorem box_384 : Fills 12 9 14 17 0 56 32 :=
  @Fills.splitC 12 9 7 7 8 9 0 0 29 27 32 (box_373) (box_383)

private theorem box_385 : Fills 12 15 14 32 0 41 47 :=
  @Fills.splitB 12 6 9 14 15 17 0 0 41 15 32 (box_363) (box_384)

private theorem box_386 : Fills 12 17 14 37 0 36 52 :=
  @Fills.splitB 12 2 15 14 5 32 0 0 36 5 47 (box_357) (box_385)

private theorem box_387 : Fills 12 33 14 73 0 0 99 :=
  @Fills.splitB 12 16 17 14 36 37 0 0 0 47 52 (box_350) (box_386)

private theorem box_388 : Fills 5 2 9 1 1 18 4 :=
  check_sound
    (Der.P 2 4 0 0 10 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_389 : Fills 7 2 9 1 1 29 5 :=
  check_sound
    (Der.P 2 4 0 0 16 (Der.P 0 3 0 6 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W))) (Der.P 0 3 0 7 2 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_390 : Fills 12 2 9 2 0 47 9 :=
  @Fills.splitA 5 7 2 9 1 1 0 18 29 4 5 (box_388) (box_389)

private theorem box_391 : Fills 4 2 10 1 2 14 3 :=
  check_sound
    (Der.P 2 5 0 1 8 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_392 : Fills 8 2 4 1 0 14 6 :=
  check_sound
    (Der.P 0 4 0 6 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_393 : Fills 8 2 6 1 1 19 6 :=
  check_sound
    (Der.P 0 4 0 11 3 (Der.P 2 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 3 0 0 6 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_394 : Fills 8 2 10 2 1 33 5 :=
  @Fills.splitC 8 2 4 6 1 1 0 1 14 19 5 (box_392) (box_393)

private theorem box_395 : Fills 12 2 10 3 0 47 8 :=
  @Fills.splitA 4 8 2 10 1 2 0 14 33 3 5 (box_391) (box_394)

private theorem box_396 : Fills 12 2 19 5 0 94 6 :=
  @Fills.splitC 12 2 9 10 2 3 0 0 47 47 6 (box_390) (box_395)

private theorem box_397 : Fills 6 6 4 0 2 12 15 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 4 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_398 : Fills 6 6 8 3 4 19 12 :=
  @Fills.splitC 6 6 4 4 3 0 2 2 7 12 12 (box_197.swap23) (box_397)

private theorem box_399 : Fills 12 6 8 7 0 36 24 :=
  @Fills.splitA 6 6 6 8 4 3 0 17 19 12 12 (box_285) (box_398)

private theorem box_400 : Fills 6 8 4 2 2 9 19 :=
  @Fills.splitB 6 4 4 4 1 1 0 2 9 11 8 (box_283) (box_168)

private theorem box_401 : Fills 6 8 8 4 4 18 17 :=
  @Fills.splitC 6 8 4 4 2 2 2 2 9 9 17 (box_400) (box_400)

private theorem box_402 : Fills 12 8 8 8 0 35 35 :=
  @Fills.splitA 6 6 8 8 4 4 0 18 17 17 18 (box_401) (box_401.swap23)

private theorem box_403 : Fills 12 14 8 15 0 28 59 :=
  @Fills.splitB 12 6 8 8 7 8 0 0 28 24 35 (box_399) (box_402)

private theorem box_404 : Fills 6 2 11 1 1 27 5 :=
  check_sound
    (Der.P 2 5 0 0 15 (Der.P 0 3 0 10 2 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 2 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_405 : Fills 12 2 11 2 0 54 10 :=
  @Fills.splitA 6 6 2 11 1 1 0 27 27 5 5 (box_404) (box_404)

private theorem box_406 : Fills 6 5 5 2 2 11 11 :=
  check_sound
    (Der.P 0 3 1 6 5 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 2 2 1 0 2 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W)) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_407 : Fills 6 10 5 5 5 8 19 :=
  @Fills.splitB 6 5 5 5 2 3 2 3 8 11 8 (box_406) (box_95.swap23)

private theorem box_408 : Fills 6 5 6 1 3 15 12 :=
  check_sound
    (Der.P 2 3 0 1 9 (Der.P 0 3 0 3 9 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 0 3 0 3 7 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_409 : Fills 6 5 6 4 3 12 7 :=
  check_sound
    (Der.P 2 3 1 3 6 (Der.P 0 3 0 3 6 (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 0 3 2 3 3 (Der.P 1 2 2 0 0 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_410 : Fills 6 10 6 5 6 11 19 :=
  @Fills.splitB 6 5 5 6 1 4 3 3 11 12 7 (box_408) (box_409)

private theorem box_411 : Fills 6 10 11 10 11 19 14 :=
  @Fills.splitC 6 10 5 6 5 5 5 6 8 11 14 (box_407) (box_410)

private theorem box_412 : Fills 6 10 5 5 5 7 21 :=
  @Fills.splitB 6 5 5 5 2 3 2 3 7 12 9 (box_127) (box_140)

private theorem box_413 : Fills 6 10 6 6 5 9 20 :=
  @Fills.splitB 6 4 6 6 3 3 2 3 9 7 13 (box_197) (box_184)

private theorem box_414 : Fills 6 10 11 11 10 16 15 :=
  @Fills.splitC 6 10 5 6 5 6 5 5 7 9 15 (box_412) (box_413)

private theorem box_415 : Fills 12 10 11 21 0 35 29 :=
  @Fills.splitA 6 6 10 11 10 11 0 19 16 14 15 (box_411) (box_414)

private theorem box_416 : Fills 12 12 11 23 0 33 39 :=
  @Fills.splitB 12 2 10 11 2 21 0 0 33 10 29 (box_405) (box_415)

private theorem box_417 : Fills 12 14 11 25 0 31 49 :=
  @Fills.splitB 12 2 12 11 2 23 0 0 31 10 39 (box_405) (box_416)

private theorem box_418 : Fills 12 14 19 40 0 59 34 :=
  @Fills.splitC 12 14 8 11 15 25 0 0 28 31 34 (box_403) (box_417)

private theorem box_419 : Fills 6 4 5 2 2 8 10 :=
  check_sound
    (Der.P 0 3 1 4 5 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_420 : Fills 6 8 5 4 4 6 20 :=
  @Fills.splitB 6 4 4 5 2 2 2 2 6 10 10 (box_419) (box_419)

private theorem box_421 : Fills 6 4 5 2 2 13 6 :=
  check_sound
    (Der.P 0 3 0 7 4 (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_422 : Fills 6 8 5 4 4 11 12 :=
  @Fills.splitB 6 4 4 5 2 2 2 2 11 6 6 (box_421) (box_421)

private theorem box_423 : Fills 12 8 5 8 0 17 32 :=
  @Fills.splitA 6 6 8 5 4 4 0 6 11 20 12 (box_420) (box_422)

private theorem box_424 : Fills 6 5 5 2 2 8 14 :=
  check_sound
    (Der.P 0 3 1 4 7 (Der.P 2 2 1 1 1 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 2 2 1 1 1 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_425 : Fills 6 9 5 4 4 6 24 :=
  @Fills.splitB 6 4 5 5 2 2 2 2 6 10 14 (box_419) (box_424)

private theorem box_426 : Fills 6 5 5 2 2 13 9 :=
  check_sound
    (Der.P 0 3 1 6 5 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_427 : Fills 6 9 5 4 4 11 15 :=
  @Fills.splitB 6 4 5 5 2 2 2 2 11 6 9 (box_421) (box_426)

private theorem box_428 : Fills 12 9 5 8 0 17 39 :=
  @Fills.splitA 6 6 9 5 4 4 0 6 11 24 15 (box_425) (box_427)

private theorem box_429 : Fills 12 17 5 16 0 9 71 :=
  @Fills.splitB 12 8 9 5 8 8 0 0 9 32 39 (box_423) (box_428)

private theorem box_430 : Fills 4 7 2 0 0 4 14 :=
  check_sound
    (Der.P 1 3 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_431 : Fills 4 7 5 0 7 6 14 :=
  check_sound
    (Der.P 1 3 0 3 6 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 3 (Der.P 2 1 0 0 1 Der.U Der.W) (Der.P 2 1 0 0 1 Der.U Der.W))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_432 : Fills 4 7 7 0 7 10 14 :=
  @Fills.splitC 4 7 2 5 0 0 0 7 4 6 14 (box_430) (box_431)

private theorem box_433 : Fills 2 7 7 0 7 5 7 :=
  check_sound
    (Der.P 2 2 0 0 2 (Der.P 1 3 0 0 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 3 0 3 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U Der.W)) (Der.P 2 2 0 2 1 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_434 : Fills 3 7 2 0 0 4 7 :=
  check_sound
    (Der.P 1 3 0 0 3 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_435 : Fills 3 7 5 7 0 2 0 :=
  check_sound
    (Der.P 1 3 3 0 0 (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 2 2 0 0 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_436 : Fills 3 7 7 7 0 6 0 :=
  @Fills.splitC 3 7 2 5 0 7 0 0 4 2 0 (box_434) (box_435)

private theorem box_437 : Fills 3 7 7 0 7 9 9 :=
  check_sound
    (Der.P 2 2 0 1 3 (Der.P 1 3 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 1 3 0 4 3 (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_438 : Fills 6 7 7 7 0 15 9 :=
  @Fills.splitA 3 3 7 7 7 0 0 6 9 0 9 (box_436) (box_437)

private theorem box_439 : Fills 8 7 7 7 0 20 16 :=
  @Fills.splitA 2 6 7 7 0 7 0 5 15 7 9 (box_433) (box_438)

private theorem box_440 : Fills 12 7 7 7 0 30 30 :=
  @Fills.splitA 4 8 7 7 0 7 0 10 20 14 16 (box_432) (box_439)

private theorem box_441 : Fills 12 7 14 14 0 60 23 :=
  @Fills.splitC 12 7 7 7 7 7 0 0 30 30 23 (box_440) (box_440)

private theorem box_442 : Fills 6 5 3 3 1 3 11 :=
  check_sound
    (Der.P 0 3 2 0 7 (Der.P 1 2 2 1 1 (Der.P 2 1 1 0 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_443 : Fills 6 5 4 1 0 11 13 :=
  check_sound
    (Der.P 0 2 1 3 4 (Der.P 1 2 0 0 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_444 : Fills 6 5 7 4 1 14 10 :=
  @Fills.splitC 6 5 3 4 3 1 1 0 3 11 10 (box_442) (box_443)

private theorem box_445 : Fills 6 10 7 7 5 11 19 :=
  @Fills.splitB 6 5 5 7 4 3 1 4 11 10 9 (box_444) (box_157)

private theorem box_446 : Fills 6 5 7 3 2 16 10 :=
  check_sound
    (Der.P 2 3 1 2 6 (Der.P 0 3 0 3 7 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 0 3 0 6 6 (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_447 : Fills 6 10 7 5 7 14 19 :=
  @Fills.splitB 6 5 5 7 2 3 5 2 14 9 10 (box_376) (box_446)

private theorem box_448 : Fills 12 10 7 12 0 25 38 :=
  @Fills.splitA 6 6 10 7 7 5 0 11 14 19 19 (box_445) (box_447)

private theorem box_449 : Fills 12 10 14 24 0 50 26 :=
  @Fills.splitC 12 10 7 7 12 12 0 0 25 25 26 (box_448) (box_448)

private theorem box_450 : Fills 12 17 14 38 0 36 49 :=
  @Fills.splitB 12 7 10 14 14 24 0 0 36 23 26 (box_441) (box_449)

private theorem box_451 : Fills 12 17 19 54 0 45 33 :=
  @Fills.splitC 12 17 5 14 16 38 0 0 9 36 33 (box_429) (box_450)

private theorem box_452 : Fills 12 31 19 94 0 5 67 :=
  @Fills.splitB 12 14 17 19 40 54 0 0 5 34 33 (box_418) (box_451)

private theorem box_453 : Fills 12 33 19 99 0 0 73 :=
  @Fills.splitB 12 2 31 19 5 94 0 0 0 6 67 (box_396) (box_452)

private theorem box_454 : Fills 12 33 33 172 0 0 0 :=
  @Fills.splitC 12 33 14 19 73 99 0 0 0 0 0 (box_387) (box_453)

private theorem box_455 : Fills 6 4 4 1 0 9 12 :=
  check_sound
    (Der.P 0 2 1 3 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 2 2 0 0 3 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 1 0 0 2 Der.U Der.W)) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_456 : Fills 6 8 4 2 2 8 21 :=
  @Fills.splitB 6 4 4 4 1 1 0 2 8 12 9 (box_455) (box_326)

private theorem box_457 : Fills 6 4 4 0 2 9 12 :=
  check_sound
    (Der.P 0 2 0 3 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_458 : Fills 6 8 4 1 4 8 22 :=
  @Fills.splitB 6 4 4 4 0 1 2 2 8 12 10 (box_457) (box_168.swap23)

private theorem box_459 : Fills 6 8 8 3 6 16 20 :=
  @Fills.splitC 6 8 4 4 2 1 2 4 8 8 20 (box_456) (box_458)

private theorem box_460 : Fills 6 4 4 2 0 9 9 :=
  check_sound
    (Der.P 0 3 1 4 5 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_461 : Fills 6 8 4 3 2 8 17 :=
  @Fills.splitB 6 4 4 4 2 1 0 2 8 9 8 (box_460) (box_168)

private theorem box_462 : Fills 6 8 4 3 1 9 17 :=
  check_sound
    (Der.P 1 4 2 0 8 (Der.P 0 3 1 5 4 (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 6 5 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_463 : Fills 6 8 8 6 3 17 14 :=
  @Fills.splitC 6 8 4 4 3 3 2 1 8 9 14 (box_461) (box_462)

private theorem box_464 : Fills 12 8 8 9 0 33 34 :=
  @Fills.splitA 6 6 8 8 3 6 0 16 17 20 14 (box_459) (box_463)

private theorem box_465 : Fills 6 4 8 4 0 18 7 :=
  check_sound
    (Der.P 2 4 2 0 9 (Der.P 0 3 1 4 5 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 1 4 5 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_466 : Fills 6 5 4 3 0 9 9 :=
  check_sound
    (Der.P 0 3 2 5 3 (Der.P 1 2 2 0 0 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_467 : Fills 6 5 8 4 3 18 8 :=
  @Fills.splitC 6 5 4 4 1 3 3 0 9 9 8 (box_156) (box_466)

private theorem box_468 : Fills 6 9 8 8 3 14 15 :=
  @Fills.splitB 6 4 5 8 4 4 0 3 14 7 8 (box_465) (box_467)

private theorem box_469 : Fills 6 4 8 1 2 19 11 :=
  check_sound
    (Der.P 2 4 0 0 12 (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 0 2 1 2 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_470 : Fills 6 5 8 2 6 18 10 :=
  @Fills.splitC 6 5 4 4 1 1 3 3 9 9 10 (box_156) (box_156)

private theorem box_471 : Fills 6 9 8 3 8 17 21 :=
  @Fills.splitB 6 4 5 8 1 2 2 6 17 11 10 (box_469) (box_470)

private theorem box_472 : Fills 12 9 8 11 0 31 36 :=
  @Fills.splitA 6 6 9 8 8 3 0 14 17 15 21 (box_468) (box_471)

private theorem box_473 : Fills 12 17 8 20 0 22 70 :=
  @Fills.splitB 12 8 9 8 9 11 0 0 22 34 36 (box_464) (box_472)

private theorem box_474 : Fills 6 9 4 2 3 8 23 :=
  @Fills.splitB 6 4 5 4 1 1 0 3 8 12 11 (box_455) (box_156)

private theorem box_475 : Fills 2 5 5 0 3 4 5 :=
  check_sound
    (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_476 : Fills 4 5 5 1 2 7 9 :=
  check_sound
    (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_477 : Fills 6 5 5 1 2 11 14 :=
  @Fills.splitA 2 4 5 5 0 1 2 4 7 5 9 (box_475) (box_476)

private theorem box_478 : Fills 6 9 5 2 5 10 23 :=
  @Fills.splitB 6 4 5 5 1 1 3 2 10 9 14 (box_156.swap23) (box_477)

private theorem box_479 : Fills 6 9 9 4 8 18 21 :=
  @Fills.splitC 6 9 4 5 2 2 3 5 8 10 21 (box_474) (box_478)

private theorem box_480 : Fills 6 4 4 2 0 8 10 :=
  check_sound
    (Der.P 0 3 1 4 5 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_481 : Fills 6 9 4 4 3 6 19 :=
  @Fills.splitB 6 4 5 4 2 2 0 3 6 10 9 (box_480) (box_94.swap23)

private theorem box_482 : Fills 6 4 5 1 1 14 9 :=
  check_sound
    (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_483 : Fills 6 5 5 3 0 12 10 :=
  check_sound
    (Der.P 0 3 2 7 3 (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 1 2 2 0 0 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 0 2 Der.U Der.W)) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_484 : Fills 6 9 5 4 1 11 19 :=
  @Fills.splitB 6 4 5 5 1 3 1 0 11 9 10 (box_482) (box_483)

private theorem box_485 : Fills 6 9 9 8 4 17 15 :=
  @Fills.splitC 6 9 4 5 4 4 3 1 6 11 15 (box_481) (box_484)

private theorem box_486 : Fills 12 9 9 12 0 35 36 :=
  @Fills.splitA 6 6 9 9 4 8 0 18 17 21 15 (box_479) (box_485)

private theorem box_487 : Fills 12 17 9 23 0 24 67 :=
  @Fills.splitB 12 8 9 9 11 12 0 0 24 31 36 (box_472.swap23) (box_486)

private theorem box_488 : Fills 12 17 17 43 0 46 47 :=
  @Fills.splitC 12 17 8 9 20 23 0 0 22 24 47 (box_473) (box_487)

private theorem box_489 : Fills 6 8 7 4 5 13 18 :=
  @Fills.splitB 6 4 4 7 1 3 2 3 13 11 7 (box_378) (box_85)

private theorem box_490 : Fills 6 8 7 5 4 14 15 :=
  @Fills.splitB 6 4 4 7 2 3 0 4 14 10 5 (box_324) (box_212)

private theorem box_491 : Fills 12 8 7 9 0 27 33 :=
  @Fills.splitA 6 6 8 7 4 5 0 13 14 18 15 (box_489) (box_490)

private theorem box_492 : Fills 5 4 7 1 2 15 8 :=
  check_sound
    (Der.P 1 2 0 2 4 (Der.P 2 3 0 0 9 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 2 0 2 2 (Der.P 2 2 0 1 1 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 2 3 1 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 1 0 0 Der.U Der.W)) (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_493 : Fills 5 5 3 1 2 6 8 :=
  check_sound
    (Der.P 0 2 0 3 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_494 : Fills 5 5 4 3 2 6 6 :=
  check_sound
    (Der.P 1 2 0 2 3 (Der.P 0 2 0 4 1 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 1 3 1 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_495 : Fills 5 5 7 4 4 12 5 :=
  @Fills.splitC 5 5 3 4 1 3 2 2 6 6 5 (box_493) (box_494)

private theorem box_496 : Fills 5 9 7 5 6 11 13 :=
  @Fills.splitB 5 4 5 7 1 4 2 4 11 8 5 (box_492) (box_495)

private theorem box_497 : Fills 7 4 3 1 2 7 10 :=
  check_sound
    (Der.P 0 3 0 3 5 (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_498 : Fills 7 4 4 4 0 8 7 :=
  check_sound
    (Der.P 0 3 2 3 3 (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_499 : Fills 7 4 7 5 2 15 6 :=
  @Fills.splitC 7 4 3 4 1 4 2 0 7 8 6 (box_497) (box_498)

private theorem box_500 : Fills 3 5 7 0 4 6 9 :=
  check_sound
    (Der.P 2 3 0 1 3 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 2 3 (Der.P 2 2 0 0 3 Der.W (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_501 : Fills 4 5 7 1 3 13 7 :=
  check_sound
    (Der.P 2 3 1 1 5 (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 1 3 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_502 : Fills 7 5 7 1 3 19 16 :=
  @Fills.splitA 3 4 5 7 0 1 3 6 13 9 7 (box_500) (box_501)

private theorem box_503 : Fills 7 9 7 6 5 14 22 :=
  @Fills.splitB 7 4 5 7 5 1 2 3 14 6 16 (box_499) (box_502)

private theorem box_504 : Fills 12 9 7 11 0 25 35 :=
  @Fills.splitA 5 7 9 7 5 6 0 11 14 13 22 (box_496) (box_503)

private theorem box_505 : Fills 12 17 7 20 0 16 68 :=
  @Fills.splitB 12 8 9 7 9 11 0 0 16 33 35 (box_491) (box_504)

private theorem box_506 : Fills 6 7 5 2 2 13 15 :=
  check_sound
    (Der.P 1 3 1 1 6 (Der.P 2 2 1 0 5 (Der.P 0 3 0 3 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W)) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_507 : Fills 6 7 10 6 5 22 11 :=
  @Fills.splitC 6 7 5 5 2 4 2 3 13 9 11 (box_506) (box_203.swap23)

private theorem box_508 : Fills 6 3 5 1 1 11 8 :=
  check_sound
    (Der.P 0 3 0 8 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_509 : Fills 6 7 5 2 4 10 17 :=
  @Fills.splitB 6 3 4 5 1 1 1 3 10 8 9 (box_508) (box_156.swap23)

private theorem box_510 : Fills 6 7 10 5 6 20 14 :=
  @Fills.splitC 6 7 5 5 2 3 4 2 10 10 14 (box_509) (box_446.swap23)

private theorem box_511 : Fills 12 7 10 11 0 42 25 :=
  @Fills.splitA 6 6 7 10 6 5 0 22 20 11 14 (box_507) (box_510)

private theorem box_512 : Fills 6 2 5 2 0 14 2 :=
  check_sound
    (Der.P 0 3 1 7 1 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_513 : Fills 2 8 5 3 0 2 5 :=
  check_sound
    (Der.P 1 4 2 0 2 (Der.P 2 2 1 0 1 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_514 : Fills 4 8 5 0 3 11 12 :=
  check_sound
    (Der.P 2 2 0 0 5 (Der.P 1 4 0 0 6 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W))) (Der.P 1 4 0 3 4 (Der.P 1 2 0 3 0 (Der.P 0 2 0 3 0 Der.W Der.W) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_515 : Fills 6 8 5 3 0 13 17 :=
  @Fills.splitA 2 4 8 5 3 0 0 2 11 5 12 (box_513) (box_514)

private theorem box_516 : Fills 6 10 5 5 0 11 19 :=
  @Fills.splitB 6 2 8 5 2 3 0 0 11 2 17 (box_512) (box_515)

private theorem box_517 : Fills 6 10 10 10 5 19 14 :=
  @Fills.splitC 6 10 5 5 5 5 0 5 11 8 14 (box_516) (box_407)

private theorem box_518 : Fills 6 4 5 0 2 12 12 :=
  check_sound
    (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_519 : Fills 6 6 5 1 4 11 15 :=
  check_sound
    (Der.P 1 2 0 1 6 (Der.P 0 3 0 6 3 (Der.P 2 2 0 0 3 Der.W (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 2 0 0 3 Der.W (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 0 3 0 7 4 (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_520 : Fills 6 10 5 1 6 11 27 :=
  @Fills.splitB 6 4 6 5 0 1 2 4 11 12 15 (box_518) (box_519)

private theorem box_521 : Fills 6 10 5 4 4 8 24 :=
  @Fills.splitB 6 5 5 5 2 2 2 2 8 12 12 (box_127) (box_127)

private theorem box_522 : Fills 6 10 10 5 10 19 23 :=
  @Fills.splitC 6 10 5 5 1 4 6 4 11 8 23 (box_520) (box_521)

private theorem box_523 : Fills 12 10 10 15 0 38 37 :=
  @Fills.splitA 6 6 10 10 10 5 0 19 19 14 23 (box_517) (box_522)

private theorem box_524 : Fills 12 17 10 26 0 27 62 :=
  @Fills.splitB 12 7 10 10 11 15 0 0 27 25 37 (box_511) (box_523)

private theorem box_525 : Fills 12 17 17 46 0 43 42 :=
  @Fills.splitC 12 17 7 10 20 26 0 0 16 27 42 (box_505) (box_524)

private theorem box_526 : Fills 12 34 17 89 0 0 89 :=
  @Fills.splitB 12 17 17 17 43 46 0 0 0 47 42 (box_488) (box_525)

private theorem box_527 : Fills 12 34 34 178 0 0 0 :=
  @Fills.splitC 12 34 17 17 89 89 0 0 0 0 0 (box_526) (box_526)

private theorem box_528 : Fills 5 5 5 0 3 10 12 :=
  check_sound
    (Der.P 1 2 0 1 5 (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 1 0 0 3 Der.U (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_529 : Fills 3 5 5 2 1 7 3 :=
  check_sound
    (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 1 2 2 0 0 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_530 : Fills 7 5 5 3 0 14 12 :=
  @Fills.splitA 3 4 5 5 2 1 0 7 7 3 9 (box_529) (box_476)

private theorem box_531 : Fills 12 5 5 3 0 24 24 :=
  @Fills.splitA 5 7 5 5 0 3 0 10 14 12 12 (box_528) (box_530)

private theorem box_532 : Fills 6 5 5 1 1 12 14 :=
  check_sound
    (Der.P 2 2 0 0 6 (Der.P 0 3 0 2 10 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 2 1 0 5 (Der.P 0 3 0 3 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W)) (Der.P 0 3 0 5 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_533 : Fills 6 10 5 3 3 10 25 :=
  @Fills.splitB 6 5 5 5 2 1 2 1 10 11 14 (box_406) (box_532)

private theorem box_534 : Fills 6 6 5 2 3 12 12 :=
  @Fills.splitB 6 2 4 5 1 1 3 0 12 1 11 (box_237.swap13.swap12) (box_443.swap23)

private theorem box_535 : Fills 6 10 5 3 3 11 23 :=
  @Fills.splitB 6 4 6 5 1 2 0 3 11 11 12 (box_443.swap23) (box_534)

private theorem box_536 : Fills 12 10 5 6 0 21 48 :=
  @Fills.splitA 6 6 10 5 3 3 0 10 11 25 23 (box_533) (box_535)

private theorem box_537 : Fills 12 15 5 9 0 18 72 :=
  @Fills.splitB 12 5 10 5 3 6 0 0 18 24 48 (box_531) (box_536)

private theorem box_538 : Fills 6 4 4 0 2 11 10 :=
  check_sound
    (Der.P 0 2 0 4 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 4 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_539 : Fills 6 6 4 1 1 10 16 :=
  check_sound
    (Der.P 1 2 0 1 5 (Der.P 0 2 0 3 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 1 3 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_540 : Fills 6 10 4 1 3 10 26 :=
  @Fills.splitB 6 4 6 4 0 1 2 1 10 10 16 (box_538) (box_539)

private theorem box_541 : Fills 6 5 2 0 2 4 14 :=
  check_sound
    (Der.P 0 3 0 2 7 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_542 : Fills 6 5 6 1 2 15 13 :=
  @Fills.splitC 6 5 2 4 0 1 2 0 4 11 13 (box_541) (box_443)

private theorem box_543 : Fills 6 5 6 4 1 12 9 :=
  check_sound
    (Der.P 2 3 0 1 9 (Der.P 0 3 0 3 9 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 0 3 1 3 4 (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_544 : Fills 6 10 6 5 3 11 22 :=
  @Fills.splitB 6 5 5 6 1 4 2 1 11 13 9 (box_542) (box_543)

private theorem box_545 : Fills 6 10 10 6 6 21 21 :=
  @Fills.splitC 6 10 4 6 1 5 3 3 10 11 21 (box_540) (box_544)

private theorem box_546 : Fills 12 10 10 12 0 42 42 :=
  @Fills.splitA 6 6 10 10 6 6 0 21 21 21 21 (box_545) (box_545)

private theorem box_547 : Fills 12 15 10 18 0 36 63 :=
  @Fills.splitB 12 5 10 10 6 12 0 0 36 21 42 (box_536.swap23) (box_546)

private theorem box_548 : Fills 12 15 15 27 0 54 54 :=
  @Fills.splitC 12 15 5 10 9 18 0 0 18 36 54 (box_537) (box_547)

private theorem box_549 : Fills 12 30 15 54 0 27 108 :=
  @Fills.splitB 12 15 15 15 27 27 0 0 27 54 54 (box_548) (box_548)

private theorem box_550 : Fills 12 45 15 81 0 0 162 :=
  @Fills.splitB 12 15 30 15 27 54 0 0 0 54 108 (box_548) (box_549)

private theorem box_551 : Fills 12 30 30 108 0 54 54 :=
  @Fills.splitC 12 30 15 15 54 54 0 0 27 27 54 (box_549) (box_549)

private theorem box_552 : Fills 12 45 30 162 0 0 81 :=
  @Fills.splitB 12 15 30 30 54 108 0 0 0 27 54 (box_549.swap23) (box_551)

private theorem box_553 : Fills 12 45 45 243 0 0 0 :=
  @Fills.splitC 12 45 15 30 81 162 0 0 0 0 0 (box_550) (box_552)

private theorem box_554 : Fills 6 6 6 3 2 13 13 :=
  check_sound
    (Der.P 2 3 3 1 4 (Der.P 1 3 3 0 4 (Der.P 0 3 3 2 0 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))))) (Der.P 0 3 0 5 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 3 0 0 9 (Der.P 0 3 0 3 6 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_555 : Fills 6 11 6 4 4 12 26 :=
  @Fills.splitB 6 5 6 6 1 3 2 2 12 13 13 (box_542) (box_554)

private theorem box_556 : Fills 12 11 6 8 0 24 52 :=
  @Fills.splitA 6 6 11 6 4 4 0 12 12 26 26 (box_555) (box_555)

private theorem box_557 : Fills 6 5 6 1 1 15 14 :=
  check_sound
    (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 10 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))))) (Der.P 1 2 1 0 5 (Der.P 0 3 0 3 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W)) (Der.P 0 3 0 5 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_558 : Fills 6 11 6 4 3 12 27 :=
  @Fills.splitB 6 5 6 6 1 3 1 2 12 14 13 (box_557) (box_554)

private theorem box_559 : Fills 6 5 6 0 2 17 14 :=
  check_sound
    (Der.P 0 3 0 6 9 (Der.P 2 3 0 1 3 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 2 3 0 0 6 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 1 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_560 : Fills 6 6 4 3 1 8 12 :=
  check_sound
    (Der.P 1 2 1 1 3 (Der.P 0 3 0 5 2 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 3 1 4 5 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_561 : Fills 6 6 6 3 2 14 12 :=
  @Fills.splitC 6 6 2 4 0 3 1 1 6 8 12 (box_198) (box_560)

private theorem box_562 : Fills 6 11 6 3 4 14 26 :=
  @Fills.splitB 6 5 6 6 0 3 2 2 14 14 12 (box_559) (box_561)

private theorem box_563 : Fills 12 11 6 7 0 26 53 :=
  @Fills.splitA 6 6 11 6 4 3 0 12 14 27 26 (box_558) (box_562)

private theorem box_564 : Fills 12 11 12 15 0 50 45 :=
  @Fills.splitC 12 11 6 6 8 7 0 0 24 26 45 (box_556) (box_563)

private theorem box_565 : Fills 6 6 2 1 0 5 15 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 3 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W)))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_566 : Fills 6 6 4 2 0 10 14 :=
  check_sound
    (Der.P 1 3 1 0 7 (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_567 : Fills 6 6 6 3 0 15 13 :=
  @Fills.splitC 6 6 2 4 1 2 0 0 5 10 13 (box_565) (box_566)

private theorem box_568 : Fills 6 6 6 0 3 15 18 :=
  check_sound
    (Der.P 2 3 0 2 7 (Der.P 1 3 0 1 9 (Der.P 0 3 0 5 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 3 0 5 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 3 Der.U (Der.P 1 2 0 0 7 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) Der.W) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_569 : Fills 12 6 6 3 0 30 31 :=
  @Fills.splitA 6 6 6 6 3 0 0 15 15 13 18 (box_567) (box_568)

private theorem box_570 : Fills 6 6 6 2 3 14 14 :=
  check_sound
    (Der.P 2 3 0 2 8 (Der.P 1 3 0 1 8 (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 1 3 1 0 8 (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U Der.W))) (Der.P 0 3 0 4 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_571 : Fills 12 6 6 5 0 28 26 :=
  @Fills.splitA 6 6 6 6 2 3 0 14 14 14 12 (box_570) (box_561)

private theorem box_572 : Fills 12 12 6 8 0 25 57 :=
  @Fills.splitB 12 6 6 6 3 5 0 0 25 31 26 (box_569) (box_571)

private theorem box_573 : Fills 6 6 2 2 0 3 15 :=
  check_sound
    (Der.P 1 2 1 0 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_574 : Fills 6 6 4 1 0 11 16 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 4 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_575 : Fills 6 6 6 3 0 14 14 :=
  @Fills.splitC 6 6 2 4 2 1 0 0 3 11 14 (box_573) (box_574)

private theorem box_576 : Fills 12 6 6 3 0 29 32 :=
  @Fills.splitA 6 6 6 6 3 0 0 14 15 14 18 (box_575) (box_568)

private theorem box_577 : Fills 12 12 6 9 0 23 56 :=
  @Fills.splitB 12 6 6 6 3 6 0 0 23 32 24 (box_576) (box_185.swap23)

private theorem box_578 : Fills 12 12 12 17 0 48 48 :=
  @Fills.splitC 12 12 6 6 8 9 0 0 25 23 48 (box_572) (box_577)

private theorem box_579 : Fills 12 23 12 32 0 33 93 :=
  @Fills.splitB 12 11 12 12 15 17 0 0 33 45 48 (box_564) (box_578)

private theorem box_580 : Fills 12 6 5 5 0 20 27 :=
  @Fills.splitA 6 6 6 5 1 4 0 11 9 15 12 (box_519) (box_543.swap23)

private theorem box_581 : Fills 12 12 5 10 0 15 54 :=
  @Fills.splitB 12 6 6 5 5 5 0 0 15 27 27 (box_580) (box_580)

private theorem box_582 : Fills 6 6 7 2 2 18 14 :=
  @Fills.splitC 6 6 3 4 0 2 1 1 9 9 14 (box_183) (box_284)

private theorem box_583 : Fills 12 6 7 4 0 36 28 :=
  @Fills.splitA 6 6 6 7 2 2 0 18 18 14 14 (box_582) (box_582)

private theorem box_584 : Fills 12 12 7 8 0 32 56 :=
  @Fills.splitB 12 6 6 7 4 4 0 0 32 28 28 (box_583) (box_583)

private theorem box_585 : Fills 12 12 12 18 0 47 46 :=
  @Fills.splitC 12 12 5 7 10 8 0 0 15 32 46 (box_581) (box_584)

private theorem box_586 : Fills 12 23 12 33 0 32 91 :=
  @Fills.splitB 12 11 12 12 15 18 0 0 32 45 46 (box_564) (box_585)

private theorem box_587 : Fills 12 46 12 65 0 0 184 :=
  @Fills.splitB 12 23 23 12 32 33 0 0 0 93 91 (box_579) (box_586)

private theorem box_588 : Fills 6 3 8 2 1 20 6 :=
  check_sound
    (Der.P 2 4 1 0 11 (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_589 : Fills 6 3 8 1 2 21 7 :=
  check_sound
    (Der.P 2 4 0 1 12 (Der.P 0 3 0 6 4 (Der.P 1 1 0 1 1 Der.U (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 1 1 0 1 1 Der.U (Der.P 2 2 0 0 3 Der.W Der.W))) (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_590 : Fills 12 3 8 3 0 41 13 :=
  @Fills.splitA 6 6 3 8 2 1 0 20 21 6 7 (box_588) (box_589)

private theorem box_591 : Fills 6 3 9 3 0 23 5 :=
  check_sound
    (Der.P 0 3 3 14 0 (Der.P 2 4 0 0 8 (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) (Der.P 2 3 0 1 3 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 3 0 1 3 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_592 : Fills 6 3 9 0 3 24 8 :=
  check_sound
    (Der.P 2 3 0 1 8 (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 2 3 0 1 8 (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_593 : Fills 12 3 9 3 0 47 13 :=
  @Fills.splitA 6 6 3 9 3 0 0 23 24 5 8 (box_591) (box_592)

private theorem box_594 : Fills 12 3 17 6 0 88 10 :=
  @Fills.splitC 12 3 8 9 3 3 0 0 41 47 10 (box_590) (box_593)

private theorem box_595 : Fills 12 3 8 4 0 36 12 :=
  check_sound
    (Der.P 0 6 2 18 6 (Der.P 2 4 1 1 9 (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))))) (Der.P 2 4 1 1 9 (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_596 : Fills 12 3 17 7 0 83 9 :=
  @Fills.splitC 12 3 8 9 4 3 0 0 36 47 9 (box_595) (box_593)

private theorem box_597 : Fills 12 3 34 13 0 171 3 :=
  @Fills.splitC 12 3 17 17 6 7 0 0 88 83 3 (box_594) (box_596)

private theorem box_598 : Fills 12 8 16 16 0 70 27 :=
  @Fills.splitC 12 8 8 8 8 8 0 0 35 35 27 (box_402) (box_402)

private theorem box_599 : Fills 6 4 6 1 2 16 9 :=
  check_sound
    (Der.P 2 3 0 1 9 (Der.P 0 3 0 3 7 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_600 : Fills 6 8 6 2 3 15 19 :=
  @Fills.splitB 6 4 4 6 1 1 2 1 15 9 10 (box_599) (box_539.swap23)

private theorem box_601 : Fills 6 8 10 4 5 24 17 :=
  @Fills.splitC 6 8 4 6 2 2 2 3 9 15 17 (box_400) (box_600)

private theorem box_602 : Fills 6 4 5 0 3 13 10 :=
  check_sound
    (Der.P 0 3 0 4 7 (Der.P 2 2 0 2 1 (Der.P 0 1 0 0 3 Der.U (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 2 3 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_603 : Fills 6 4 5 2 0 11 10 :=
  check_sound
    (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_604 : Fills 6 8 5 2 3 11 20 :=
  @Fills.splitB 6 4 4 5 0 2 3 0 11 10 10 (box_602) (box_603)

private theorem box_605 : Fills 6 8 5 3 1 11 19 :=
  @Fills.splitB 6 4 4 5 2 1 1 0 11 8 11 (box_380.swap23) (box_443.swap23)

private theorem box_606 : Fills 6 8 10 5 4 22 17 :=
  @Fills.splitC 6 8 5 5 2 3 3 1 11 11 17 (box_604) (box_605)

private theorem box_607 : Fills 12 8 10 9 0 46 34 :=
  @Fills.splitA 6 6 8 10 4 5 0 24 22 17 17 (box_601) (box_606)

private theorem box_608 : Fills 12 8 18 17 0 81 26 :=
  @Fills.splitC 12 8 8 10 8 9 0 0 35 46 26 (box_402) (box_607)

private theorem box_609 : Fills 12 8 34 33 0 151 10 :=
  @Fills.splitC 12 8 16 18 16 17 0 0 70 81 10 (box_598) (box_608)

private theorem box_610 : Fills 12 8 2 1 0 11 42 :=
  check_sound
    (Der.P 0 6 0 6 21 (Der.P 1 4 0 0 12 (Der.P 0 3 0 3 6 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))))) (Der.P 1 4 0 0 12 (Der.P 0 3 0 3 6 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_611 : Fills 12 9 2 1 0 11 48 :=
  check_sound
    (Der.P 0 6 0 6 24 (Der.P 1 4 0 0 12 (Der.P 0 3 0 3 6 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 3 0 3 6 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 1 4 0 0 12 (Der.P 0 3 0 3 6 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 3 0 3 6 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_612 : Fills 12 17 2 2 0 10 90 :=
  @Fills.splitB 12 8 9 2 1 1 0 0 10 42 48 (box_610) (box_611)

private theorem box_613 : Fills 12 8 7 6 0 32 38 :=
  @Fills.splitA 6 6 8 7 3 3 0 16 16 19 19 (box_328) (box_328)

private theorem box_614 : Fills 12 8 8 8 0 34 36 :=
  @Fills.splitA 6 6 8 8 4 4 0 17 17 18 18 (box_401.swap23) (box_401.swap23)

private theorem box_615 : Fills 12 8 15 14 0 66 30 :=
  @Fills.splitC 12 8 7 8 6 8 0 0 32 34 30 (box_613) (box_614)

private theorem box_616 : Fills 6 5 7 2 3 18 10 :=
  check_sound
    (Der.P 2 3 2 1 6 (Der.P 0 3 1 3 5 (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 0 3 0 6 6 (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_617 : Fills 6 9 7 3 3 17 21 :=
  @Fills.splitB 6 4 5 7 1 2 0 3 17 11 10 (box_332) (box_616)

private theorem box_618 : Fills 12 9 7 6 0 34 42 :=
  @Fills.splitA 6 6 9 7 3 3 0 17 17 21 21 (box_617) (box_617)

private theorem box_619 : Fills 6 5 4 1 4 7 12 :=
  check_sound
    (Der.P 0 3 0 5 5 (Der.P 1 2 0 2 2 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 1 2 1 3 1 (Der.P 2 2 0 2 1 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_620 : Fills 6 5 8 3 4 17 10 :=
  @Fills.splitC 6 5 4 4 2 1 0 4 10 7 10 (box_603.swap23) (box_619)

private theorem box_621 : Fills 6 9 8 6 6 14 18 :=
  @Fills.splitB 6 4 5 8 3 3 2 4 14 8 10 (box_461.swap23) (box_620)

private theorem box_622 : Fills 12 9 8 12 0 28 36 :=
  @Fills.splitA 6 6 9 8 6 6 0 14 14 18 18 (box_621) (box_621)

private theorem box_623 : Fills 12 9 15 18 0 62 30 :=
  @Fills.splitC 12 9 7 8 6 12 0 0 34 28 30 (box_618) (box_622)

private theorem box_624 : Fills 12 17 15 32 0 48 60 :=
  @Fills.splitB 12 8 9 15 14 18 0 0 48 30 30 (box_615) (box_623)

private theorem box_625 : Fills 12 17 17 34 0 58 58 :=
  @Fills.splitC 12 17 2 15 2 32 0 0 10 48 58 (box_612) (box_624)

private theorem box_626 : Fills 12 17 34 68 0 116 24 :=
  @Fills.splitC 12 17 17 17 34 34 0 0 58 58 24 (box_625) (box_625)

private theorem box_627 : Fills 2 9 2 0 0 2 9 :=
  check_sound
    (Der.P 1 4 0 0 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_628 : Fills 2 9 7 0 9 5 9 :=
  check_sound
    (Der.P 1 4 0 4 4 (Der.P 2 3 0 2 2 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 3 0 0 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 2 2 (Der.P 2 2 0 1 1 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 3 0 Der.W (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_629 : Fills 2 9 9 0 9 7 9 :=
  @Fills.splitC 2 9 2 7 0 0 0 9 2 5 9 (box_627) (box_628)

private theorem box_630 : Fills 8 3 3 1 0 10 10 :=
  check_sound
    (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_631 : Fills 8 6 3 3 0 8 17 :=
  check_sound
    (Der.P 0 4 3 3 7 (Der.P 1 3 3 0 1 (Der.P 0 2 3 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.W)) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_632 : Fills 8 9 3 4 0 7 27 :=
  @Fills.splitB 8 3 6 3 1 3 0 0 7 10 17 (box_630) (box_631)

private theorem box_633 : Fills 4 4 6 1 1 11 6 :=
  check_sound
    (Der.P 2 2 1 0 3 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_634 : Fills 8 4 6 2 0 22 12 :=
  @Fills.splitA 4 4 4 6 1 1 0 11 11 6 6 (box_633) (box_633)

private theorem box_635 : Fills 4 5 6 1 2 9 9 :=
  check_sound
    (Der.P 2 3 0 0 6 (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_636 : Fills 4 5 6 2 1 12 5 :=
  check_sound
    (Der.P 2 2 1 1 3 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_637 : Fills 8 5 6 3 0 21 14 :=
  @Fills.splitA 4 4 5 6 1 2 0 9 12 9 5 (box_635) (box_636)

private theorem box_638 : Fills 8 9 6 5 0 19 26 :=
  @Fills.splitB 8 4 5 6 2 3 0 0 19 12 14 (box_634) (box_637)

private theorem box_639 : Fills 8 9 9 9 0 26 22 :=
  @Fills.splitC 8 9 3 6 4 5 0 0 7 19 22 (box_632) (box_638)

private theorem box_640 : Fills 10 9 9 9 0 33 31 :=
  @Fills.splitA 2 8 9 9 0 9 0 7 26 9 22 (box_629) (box_639)

private theorem box_641 : Fills 12 9 9 9 0 40 40 :=
  @Fills.splitA 2 10 9 9 0 9 0 7 33 9 31 (box_629) (box_640)

private theorem box_642 : Fills 12 16 9 17 0 32 69 :=
  @Fills.splitB 12 7 9 9 8 9 0 0 32 29 40 (box_373.swap23) (box_641)

private theorem box_643 : Fills 12 16 17 33 0 59 53 :=
  @Fills.splitC 12 16 8 9 16 17 0 0 27 32 53 (box_598.swap23) (box_642)

private theorem box_644 : Fills 12 18 17 35 0 57 63 :=
  @Fills.splitB 12 2 16 17 2 33 0 0 57 10 53 (box_612.swap23) (box_643)

private theorem box_645 : Fills 12 18 34 70 0 114 28 :=
  @Fills.splitC 12 18 17 17 35 35 0 0 57 57 28 (box_644) (box_644)

private theorem box_646 : Fills 12 35 34 138 0 46 52 :=
  @Fills.splitB 12 17 18 34 68 70 0 0 46 24 28 (box_626) (box_645)

private theorem box_647 : Fills 12 43 34 171 0 13 62 :=
  @Fills.splitB 12 8 35 34 33 138 0 0 13 10 52 (box_609) (box_646)

private theorem box_648 : Fills 12 46 34 184 0 0 65 :=
  @Fills.splitB 12 3 43 34 13 171 0 0 0 3 62 (box_597) (box_647)

private theorem box_649 : Fills 12 46 46 249 0 0 0 :=
  @Fills.splitC 12 46 12 34 65 184 0 0 0 0 0 (box_587) (box_648)

private theorem box_650 : Fills 12 5 5 2 0 26 26 :=
  @Fills.splitA 6 6 5 5 1 1 0 12 14 14 12 (box_532) (box_532.swap23)

private theorem box_651 : Fills 6 10 5 2 2 12 26 :=
  @Fills.splitB 6 4 6 5 1 1 0 2 12 11 15 (box_443.swap23) (box_542.swap23)

private theorem box_652 : Fills 12 10 5 4 0 24 52 :=
  @Fills.splitA 6 6 10 5 2 2 0 12 12 26 26 (box_651) (box_651)

private theorem box_653 : Fills 12 15 5 6 0 22 78 :=
  @Fills.splitB 12 5 10 5 2 4 0 0 22 26 52 (box_650) (box_652)

private theorem box_654 : Fills 12 30 5 12 0 16 156 :=
  @Fills.splitB 12 15 15 5 6 6 0 0 16 78 78 (box_653) (box_653)

private theorem box_655 : Fills 12 35 5 14 0 14 182 :=
  @Fills.splitB 12 5 30 5 2 12 0 0 14 26 156 (box_650) (box_654)

private theorem box_656 : Fills 6 10 10 4 4 24 24 :=
  @Fills.splitC 6 10 5 5 2 2 2 2 12 12 24 (box_651) (box_651)

private theorem box_657 : Fills 12 10 10 8 0 48 48 :=
  @Fills.splitA 6 6 10 10 4 4 0 24 24 24 24 (box_656) (box_656)

private theorem box_658 : Fills 12 15 10 12 0 44 72 :=
  @Fills.splitB 12 5 10 10 4 8 0 0 44 24 48 (box_652.swap23) (box_657)

private theorem box_659 : Fills 12 15 15 18 0 66 66 :=
  @Fills.splitC 12 15 5 10 6 12 0 0 22 44 66 (box_653) (box_658)

private theorem box_660 : Fills 12 30 15 36 0 48 132 :=
  @Fills.splitB 12 15 15 15 18 18 0 0 48 66 66 (box_659) (box_659)

private theorem box_661 : Fills 12 30 30 72 0 96 96 :=
  @Fills.splitC 12 30 15 15 36 36 0 0 48 48 96 (box_660) (box_660)

private theorem box_662 : Fills 12 35 30 84 0 84 112 :=
  @Fills.splitB 12 5 30 30 12 72 0 0 84 16 96 (box_654.swap23) (box_661)

private theorem box_663 : Fills 12 35 35 98 0 98 98 :=
  @Fills.splitC 12 35 5 30 14 84 0 0 14 84 98 (box_655) (box_662)

private theorem box_664 : Fills 12 70 35 196 0 0 196 :=
  @Fills.splitB 12 35 35 35 98 98 0 0 0 98 98 (box_663) (box_663)

private theorem box_665 : Fills 12 70 70 392 0 0 0 :=
  @Fills.splitC 12 70 35 35 196 196 0 0 0 0 0 (box_664) (box_664)

private theorem box_666 : Fills 12 8 2 2 0 9 40 :=
  check_sound
    (Der.P 0 6 1 4 22 (Der.P 1 4 0 0 14 (Der.P 0 3 0 2 8 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 3 0 2 5 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 4 0 0 12 (Der.P 0 3 0 3 6 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 3 0 3 3 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_667 : Fills 6 8 2 0 1 5 25 :=
  check_sound
    (Der.P 1 4 0 0 14 (Der.P 0 3 0 2 8 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_668 : Fills 6 8 2 1 0 5 21 :=
  check_sound
    (Der.P 1 4 0 0 12 (Der.P 0 3 0 3 6 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_669 : Fills 12 8 2 1 0 10 46 :=
  @Fills.splitA 6 6 8 2 0 1 0 5 5 25 21 (box_667) (box_668)

private theorem box_670 : Fills 12 16 2 3 0 8 86 :=
  @Fills.splitB 12 8 8 2 2 1 0 0 8 40 46 (box_666) (box_669)

private theorem box_671 : Fills 12 4 6 3 0 30 18 :=
  @Fills.splitA 6 6 4 6 2 1 0 14 16 9 9 (box_284.swap23) (box_599)

private theorem box_672 : Fills 12 4 8 4 0 40 17 :=
  @Fills.splitA 6 6 4 8 2 2 0 19 21 9 8 (box_400.swap23) (box_456.swap23)

private theorem box_673 : Fills 12 4 14 7 0 70 14 :=
  @Fills.splitC 12 4 6 8 3 4 0 0 30 40 14 (box_671) (box_672)

private theorem box_674 : Fills 12 12 6 6 0 27 62 :=
  @Fills.splitB 12 6 6 6 3 3 0 0 27 31 31 (box_569) (box_569)

private theorem box_675 : Fills 6 6 8 2 2 20 15 :=
  @Fills.splitC 6 6 4 4 1 1 1 1 10 10 15 (box_539) (box_539)

private theorem box_676 : Fills 12 6 8 4 0 40 30 :=
  @Fills.splitA 6 6 6 8 2 2 0 20 20 15 15 (box_675) (box_675)

private theorem box_677 : Fills 12 12 8 8 0 36 60 :=
  @Fills.splitB 12 6 6 8 4 4 0 0 36 30 30 (box_676) (box_676)

private theorem box_678 : Fills 12 12 14 14 0 63 54 :=
  @Fills.splitC 12 12 6 8 6 8 0 0 27 36 54 (box_674) (box_677)

private theorem box_679 : Fills 12 16 14 21 0 56 68 :=
  @Fills.splitB 12 4 12 14 7 14 0 0 56 14 54 (box_673) (box_678)

private theorem box_680 : Fills 4 5 5 0 0 10 10 :=
  check_sound
    (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_681 : Fills 4 5 10 1 2 17 9 :=
  @Fills.splitC 4 5 5 5 0 1 0 2 10 7 9 (box_680) (box_476)

private theorem box_682 : Fills 8 5 4 0 1 16 18 :=
  check_sound
    (Der.P 0 4 0 8 9 (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_683 : Fills 4 5 6 1 1 11 8 :=
  check_sound
    (Der.P 2 2 1 0 3 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_684 : Fills 8 5 6 2 0 22 16 :=
  @Fills.splitA 4 4 5 6 1 1 0 11 11 8 8 (box_683) (box_683)

private theorem box_685 : Fills 8 5 10 2 1 38 16 :=
  @Fills.splitC 8 5 4 6 0 2 1 0 16 22 16 (box_682) (box_684)

private theorem box_686 : Fills 12 5 10 3 0 55 25 :=
  @Fills.splitA 4 8 5 10 1 2 0 17 38 9 16 (box_681) (box_685)

private theorem box_687 : Fills 12 5 15 5 0 81 23 :=
  @Fills.splitC 12 5 5 10 2 3 0 0 26 55 23 (box_650) (box_686)

private theorem box_688 : Fills 6 5 3 0 3 6 14 :=
  check_sound
    (Der.P 0 3 0 3 7 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_689 : Fills 6 5 7 1 3 17 13 :=
  @Fills.splitC 6 5 3 4 0 1 3 0 6 11 13 (box_688) (box_443)

private theorem box_690 : Fills 6 6 3 0 0 9 18 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 3 6 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 0 3 6 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_691 : Fills 6 6 4 3 1 6 15 :=
  check_sound
    (Der.P 1 2 1 1 4 (Der.P 0 3 0 3 3 (Der.P 2 2 0 0 3 Der.W (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 3 1 4 5 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_692 : Fills 6 6 7 3 1 15 15 :=
  @Fills.splitC 6 6 3 4 0 3 0 1 9 6 15 (box_690) (box_691)

private theorem box_693 : Fills 6 11 7 4 4 14 28 :=
  @Fills.splitB 6 5 6 7 1 3 3 1 14 13 15 (box_689) (box_692)

private theorem box_694 : Fills 6 5 3 1 2 6 12 :=
  check_sound
    (Der.P 0 3 0 3 7 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_695 : Fills 6 5 4 1 0 12 12 :=
  check_sound
    (Der.P 0 2 1 3 4 (Der.P 1 2 0 0 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 3 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_696 : Fills 6 5 7 2 2 18 11 :=
  @Fills.splitC 6 5 3 4 1 1 2 0 6 12 11 (box_694) (box_695)

private theorem box_697 : Fills 6 11 7 4 4 16 25 :=
  @Fills.splitB 6 5 6 7 2 2 2 2 16 11 14 (box_696) (box_582)

private theorem box_698 : Fills 12 11 7 8 0 30 53 :=
  @Fills.splitA 6 6 11 7 4 4 0 14 16 28 25 (box_693) (box_697)

private theorem box_699 : Fills 6 5 8 2 0 22 12 :=
  @Fills.splitC 6 5 4 4 1 1 0 0 11 11 12 (box_443) (box_443)

private theorem box_700 : Fills 6 6 8 2 0 22 15 :=
  @Fills.splitC 6 6 4 4 1 1 0 0 11 11 15 (box_574) (box_574)

private theorem box_701 : Fills 6 11 8 4 0 20 27 :=
  @Fills.splitB 6 5 6 8 2 2 0 0 20 12 15 (box_699) (box_700)

private theorem box_702 : Fills 6 5 4 0 0 12 15 :=
  check_sound
    (Der.P 0 3 0 4 10 (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 0 2 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_703 : Fills 6 5 8 0 0 24 15 :=
  @Fills.splitC 6 5 4 4 0 0 0 0 12 12 15 (box_702) (box_702)

private theorem box_704 : Fills 6 6 8 0 4 24 15 :=
  @Fills.splitC 6 6 4 4 0 0 2 2 12 12 15 (box_397) (box_397)

private theorem box_705 : Fills 6 11 8 0 4 24 30 :=
  @Fills.splitB 6 5 6 8 0 0 0 4 24 15 15 (box_703) (box_704)

private theorem box_706 : Fills 12 11 8 4 0 44 57 :=
  @Fills.splitA 6 6 11 8 4 0 0 20 24 27 30 (box_701) (box_705)

private theorem box_707 : Fills 12 11 15 12 0 74 49 :=
  @Fills.splitC 12 11 7 8 8 4 0 0 30 44 49 (box_698) (box_706)

private theorem box_708 : Fills 12 16 15 17 0 69 72 :=
  @Fills.splitB 12 5 11 15 5 12 0 0 69 23 49 (box_687) (box_707)

private theorem box_709 : Fills 12 16 17 20 0 77 69 :=
  @Fills.splitC 12 16 2 15 3 17 0 0 8 69 69 (box_670) (box_708)

private theorem box_710 : Fills 12 16 31 41 0 133 48 :=
  @Fills.splitC 12 16 14 17 21 20 0 0 56 77 48 (box_679) (box_709)

private theorem box_711 : Fills 12 16 33 44 0 141 45 :=
  @Fills.splitC 12 16 2 31 3 41 0 0 8 133 45 (box_670) (box_710)

private theorem box_712 : Fills 6 5 3 0 0 9 15 :=
  check_sound
    (Der.P 0 3 0 3 10 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_713 : Fills 6 5 7 1 1 18 14 :=
  @Fills.splitC 6 5 3 4 0 1 0 1 9 9 14 (box_712) (box_482.swap23)

private theorem box_714 : Fills 6 9 7 3 1 16 24 :=
  @Fills.splitB 6 4 5 7 2 1 0 1 16 10 14 (box_324) (box_713)

private theorem box_715 : Fills 6 4 7 0 0 21 12 :=
  check_sound
    (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 8 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_716 : Fills 6 5 7 1 3 20 11 :=
  check_sound
    (Der.P 2 3 1 1 8 (Der.P 0 3 0 3 8 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 3 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) (Der.P 0 3 0 6 6 (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_717 : Fills 6 9 7 1 3 20 23 :=
  @Fills.splitB 6 4 5 7 0 1 0 3 20 12 11 (box_715) (box_716)

private theorem box_718 : Fills 12 9 7 4 0 36 47 :=
  @Fills.splitA 6 6 9 7 3 1 0 16 20 24 23 (box_714) (box_717)

private theorem box_719 : Fills 6 4 8 2 0 20 10 :=
  @Fills.splitC 6 4 4 4 1 1 0 0 10 10 10 (box_283) (box_283)

private theorem box_720 : Fills 6 9 8 5 1 17 21 :=
  @Fills.splitB 6 4 5 8 2 3 0 1 17 10 11 (box_719) (box_605.swap23)

private theorem box_721 : Fills 6 4 8 1 2 21 10 :=
  @Fills.splitC 6 4 4 4 0 1 2 0 10 11 10 (box_538.swap23) (box_283.swap23)

private theorem box_722 : Fills 6 5 6 0 1 18 14 :=
  check_sound
    (Der.P 1 2 0 0 6 (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 1 0 0 3 Der.U (Der.P 2 2 0 0 7 (Der.P 0 3 0 4 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) Der.W) (Der.P 0 2 0 3 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_723 : Fills 6 5 8 0 3 22 14 :=
  @Fills.splitC 6 5 2 6 0 0 2 1 4 18 14 (box_541) (box_722)

private theorem box_724 : Fills 6 9 8 1 5 21 24 :=
  @Fills.splitB 6 4 5 8 1 0 2 3 21 10 14 (box_721) (box_723)

private theorem box_725 : Fills 12 9 8 6 0 38 45 :=
  @Fills.splitA 6 6 9 8 5 1 0 17 21 21 24 (box_720) (box_724)

private theorem box_726 : Fills 12 9 15 10 0 74 41 :=
  @Fills.splitC 12 9 7 8 4 6 0 0 36 38 41 (box_718) (box_725)

private theorem box_727 : Fills 12 19 15 22 0 62 85 :=
  @Fills.splitB 12 9 10 15 10 12 0 0 62 41 44 (box_726) (box_658.swap23)

private theorem box_728 : Fills 6 4 6 0 0 18 12 :=
  check_sound
    (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 8 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 0 3 8 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_729 : Fills 6 5 6 3 0 15 10 :=
  check_sound
    (Der.P 2 2 1 0 5 (Der.P 0 3 0 3 6 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W))) (Der.P 0 3 0 6 6 (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_730 : Fills 6 9 6 3 0 15 22 :=
  @Fills.splitB 6 4 5 6 0 3 0 0 15 12 10 (box_728) (box_729)

private theorem box_731 : Fills 6 6 6 0 2 16 18 :=
  check_sound
    (Der.P 2 3 0 1 8 (Der.P 2 1 0 0 3 Der.U (Der.P 1 2 0 0 7 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) Der.W) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))) (Der.P 2 1 0 0 3 Der.U (Der.P 1 2 0 0 7 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) Der.W) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_732 : Fills 6 9 6 0 3 16 27 :=
  @Fills.splitB 6 3 6 6 0 0 1 2 16 9 18 (box_183.swap23) (box_731)

private theorem box_733 : Fills 12 9 6 3 0 31 49 :=
  @Fills.splitA 6 6 9 6 3 0 0 15 16 22 27 (box_730) (box_732)

private theorem box_734 : Fills 6 4 6 0 1 15 13 :=
  check_sound
    (Der.P 1 2 0 0 7 (Der.P 2 2 0 0 5 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) Der.W) (Der.P 0 3 0 4 4 (Der.P 2 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 Der.W Der.W))) (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 3 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_735 : Fills 6 5 6 1 2 14 14 :=
  check_sound
    (Der.P 2 3 0 1 8 (Der.P 0 3 0 3 9 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 0 3 (Der.P 2 1 0 0 2 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 1 2 1 0 5 (Der.P 0 3 0 3 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W)) (Der.P 0 3 0 5 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_736 : Fills 6 9 6 1 3 14 27 :=
  @Fills.splitB 6 4 5 6 0 1 1 2 14 13 14 (box_734) (box_735)

private theorem box_737 : Fills 6 5 6 3 1 15 9 :=
  check_sound
    (Der.P 2 2 0 1 6 (Der.P 0 3 0 3 6 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 3 2 5 3 (Der.P 1 2 2 0 0 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_738 : Fills 6 9 6 3 1 15 21 :=
  @Fills.splitB 6 4 5 6 0 3 0 1 15 12 9 (box_728) (box_737)

private theorem box_739 : Fills 12 9 6 4 0 29 48 :=
  @Fills.splitA 6 6 9 6 1 3 0 14 15 27 21 (box_736) (box_738)

private theorem box_740 : Fills 12 9 12 7 0 60 45 :=
  @Fills.splitC 12 9 6 6 4 3 0 0 29 31 45 (box_739) (box_733)

private theorem box_741 : Fills 12 9 18 10 0 91 42 :=
  @Fills.splitC 12 9 6 12 3 7 0 0 31 60 42 (box_733) (box_740)

private theorem box_742 : Fills 6 6 8 2 1 21 15 :=
  @Fills.splitC 6 6 4 4 1 1 0 1 11 10 15 (box_574) (box_539)

private theorem box_743 : Fills 6 10 8 4 3 19 23 :=
  @Fills.splitB 6 4 6 8 2 2 2 1 19 8 15 (box_456.swap23) (box_742)

private theorem box_744 : Fills 6 5 8 1 1 21 14 :=
  @Fills.splitC 6 5 4 4 0 1 0 1 12 9 14 (box_702) (box_482.swap23)

private theorem box_745 : Fills 6 10 8 3 4 19 25 :=
  @Fills.splitB 6 5 5 8 2 1 3 1 19 11 14 (box_604.swap23) (box_744)

private theorem box_746 : Fills 12 10 8 7 0 38 48 :=
  @Fills.splitA 6 6 10 8 4 3 0 19 19 23 25 (box_743) (box_745)

private theorem box_747 : Fills 6 5 4 0 1 10 16 :=
  check_sound
    (Der.P 1 2 0 0 7 (Der.P 0 3 0 4 4 (Der.P 2 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 3 0 3 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_748 : Fills 6 10 4 0 4 10 29 :=
  @Fills.splitB 6 5 5 4 0 0 1 3 10 16 13 (box_747) (box_602.swap23)

private theorem box_749 : Fills 6 10 6 2 3 14 27 :=
  @Fills.splitB 6 5 5 6 1 1 2 1 14 13 14 (box_542) (box_557)

private theorem box_750 : Fills 6 10 10 2 7 24 27 :=
  @Fills.splitC 6 10 4 6 0 2 4 3 10 14 27 (box_748) (box_749)

private theorem box_751 : Fills 6 5 5 0 0 15 15 :=
  check_sound
    (Der.P 0 3 0 10 5 (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))))) (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_752 : Fills 6 5 5 5 0 10 6 :=
  check_sound
    (Der.P 0 3 0 6 6 (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 1 2 2 0 0 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_753 : Fills 6 10 5 5 0 10 21 :=
  @Fills.splitB 6 5 5 5 0 5 0 0 10 15 6 (box_751) (box_752)

private theorem box_754 : Fills 6 10 5 2 2 13 24 :=
  @Fills.splitB 6 5 5 5 1 1 1 1 13 12 12 (box_532.swap23) (box_532.swap23)

private theorem box_755 : Fills 6 10 10 7 2 23 19 :=
  @Fills.splitC 6 10 5 5 5 2 0 2 10 13 19 (box_753) (box_754)

private theorem box_756 : Fills 12 10 10 9 0 47 46 :=
  @Fills.splitA 6 6 10 10 2 7 0 24 23 27 19 (box_750) (box_755)

private theorem box_757 : Fills 12 10 18 16 0 85 39 :=
  @Fills.splitC 12 10 8 10 7 9 0 0 38 47 39 (box_746) (box_756)

private theorem box_758 : Fills 12 19 18 26 0 75 81 :=
  @Fills.splitB 12 9 10 18 10 16 0 0 75 42 39 (box_741) (box_757)

private theorem box_759 : Fills 12 19 33 48 0 137 59 :=
  @Fills.splitC 12 19 15 18 22 26 0 0 62 75 59 (box_727) (box_758)

private theorem box_760 : Fills 12 35 33 92 0 93 104 :=
  @Fills.splitB 12 16 19 33 44 48 0 0 93 45 59 (box_711) (box_759)

private theorem box_761 : Fills 12 7 5 5 0 20 34 :=
  @Fills.splitA 6 6 7 5 2 3 0 10 10 18 16 (box_616.swap23) (box_446.swap23)

private theorem box_762 : Fills 3 7 5 2 1 3 11 :=
  check_sound
    (Der.P 1 3 0 0 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 2 0 0 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_763 : Fills 3 7 5 1 2 8 6 :=
  check_sound
    (Der.P 1 3 0 1 3 (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_764 : Fills 6 7 5 3 0 11 17 :=
  @Fills.splitA 3 3 7 5 2 1 0 3 8 11 6 (box_762) (box_763)

private theorem box_765 : Fills 6 4 6 0 1 18 11 :=
  check_sound
    (Der.P 1 2 0 0 6 (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 2 2 0 0 7 (Der.P 0 3 0 4 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) Der.W) (Der.P 0 2 0 3 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_766 : Fills 6 7 6 0 1 18 20 :=
  @Fills.splitB 6 3 4 6 0 0 0 1 18 9 11 (box_690.swap23) (box_765)

private theorem box_767 : Fills 6 7 11 3 1 29 17 :=
  @Fills.splitC 6 7 5 6 3 0 0 1 11 18 17 (box_764) (box_766)

private theorem box_768 : Fills 6 3 6 0 1 18 8 :=
  check_sound
    (Der.P 1 1 0 0 3 Der.U (Der.P 2 2 0 0 7 (Der.P 0 3 0 4 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) Der.W) (Der.P 0 2 0 3 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_769 : Fills 6 7 6 0 2 18 19 :=
  @Fills.splitB 6 3 4 6 0 0 1 1 18 8 11 (box_768) (box_765)

private theorem box_770 : Fills 6 7 11 1 3 32 18 :=
  @Fills.splitC 6 7 5 6 1 0 1 2 14 18 18 (box_713.swap23) (box_769)

private theorem box_771 : Fills 12 7 11 4 0 61 35 :=
  @Fills.splitA 6 6 7 11 3 1 0 29 32 17 18 (box_767) (box_770)

private theorem box_772 : Fills 12 7 16 9 0 81 30 :=
  @Fills.splitC 12 7 5 11 5 4 0 0 20 61 30 (box_761) (box_771)

private theorem box_773 : Fills 5 3 10 0 3 25 6 :=
  check_sound
    (Der.P 2 5 0 3 10 (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))))) (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_774 : Fills 5 4 10 0 0 25 10 :=
  check_sound
    (Der.P 2 4 0 0 10 (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_775 : Fills 5 7 10 0 3 25 16 :=
  @Fills.splitB 5 3 4 10 0 0 3 0 25 6 10 (box_773) (box_774)

private theorem box_776 : Fills 7 3 5 0 0 20 9 :=
  check_sound
    (Der.P 0 3 0 10 3 (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_777 : Fills 7 3 10 3 0 32 6 :=
  @Fills.splitC 7 3 5 5 3 0 0 0 12 20 6 (box_305) (box_776)

private theorem box_778 : Fills 7 4 4 0 0 14 14 :=
  check_sound
    (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_779 : Fills 7 4 6 0 0 21 14 :=
  check_sound
    (Der.P 0 3 0 9 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 2 3 0 0 6 (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_780 : Fills 7 4 10 0 0 35 14 :=
  @Fills.splitC 7 4 4 6 0 0 0 0 14 21 14 (box_778) (box_779)

private theorem box_781 : Fills 7 7 10 3 0 32 20 :=
  @Fills.splitB 7 3 4 10 3 0 0 0 32 6 14 (box_777) (box_780)

private theorem box_782 : Fills 12 7 10 3 0 57 36 :=
  @Fills.splitA 5 7 7 10 0 3 0 25 32 16 20 (box_775) (box_781)

private theorem box_783 : Fills 12 7 12 5 0 65 34 :=
  @Fills.splitC 12 7 2 10 2 3 0 0 8 57 34 (box_353.swap23) (box_782)

private theorem box_784 : Fills 12 7 17 10 0 85 29 :=
  @Fills.splitC 12 7 5 12 5 5 0 0 20 65 29 (box_761) (box_783)

private theorem box_785 : Fills 12 7 33 19 0 166 20 :=
  @Fills.splitC 12 7 16 17 9 10 0 0 81 85 20 (box_772) (box_784)

private theorem box_786 : Fills 6 6 8 3 2 21 12 :=
  @Fills.splitC 6 6 4 4 3 0 1 1 8 13 12 (box_560) (box_734.swap23)

private theorem box_787 : Fills 12 6 8 5 0 40 27 :=
  @Fills.splitA 6 6 6 8 2 3 0 19 21 15 12 (box_600.swap23) (box_786)

private theorem box_788 : Fills 6 8 2 0 2 4 26 :=
  check_sound
    (Der.P 1 4 0 1 13 (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 6 (Der.P 0 2 0 0 4 (Der.P 2 1 0 0 0 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 6 (Der.P 0 2 0 0 4 (Der.P 2 1 0 0 0 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_789 : Fills 6 8 6 0 2 15 26 :=
  @Fills.splitB 6 4 4 6 0 0 1 1 15 13 13 (box_734) (box_734)

private theorem box_790 : Fills 6 8 8 0 4 19 26 :=
  @Fills.splitC 6 8 2 6 0 0 2 2 4 15 26 (box_788) (box_789)

private theorem box_791 : Fills 6 8 4 2 0 11 18 :=
  @Fills.splitB 6 4 4 4 1 1 0 0 11 9 9 (box_455.swap23) (box_455.swap23)

private theorem box_792 : Fills 6 8 8 4 0 22 16 :=
  @Fills.splitC 6 8 4 4 2 2 0 0 11 11 16 (box_791) (box_791)

private theorem box_793 : Fills 12 8 8 4 0 41 42 :=
  @Fills.splitA 6 6 8 8 0 4 0 19 22 26 16 (box_790) (box_792)

private theorem box_794 : Fills 12 14 8 9 0 36 69 :=
  @Fills.splitB 12 6 8 8 5 4 0 0 36 27 42 (box_787) (box_793)

private theorem box_795 : Fills 12 14 16 18 0 72 60 :=
  @Fills.splitC 12 14 8 8 9 9 0 0 36 36 60 (box_794) (box_794)

private theorem box_796 : Fills 6 7 4 2 1 8 19 :=
  check_sound
    (Der.P 1 3 1 1 7 (Der.P 0 3 0 6 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 0 2 1 3 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 2 2 0 0 3 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 1 0 0 2 Der.U Der.W)) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_797 : Fills 6 7 8 2 1 20 19 :=
  @Fills.splitC 6 7 4 4 0 2 0 1 12 8 19 (box_715.swap23) (box_796)

private theorem box_798 : Fills 6 7 3 0 1 9 19 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 3 6 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 0 3 7 (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_799 : Fills 6 7 8 1 2 23 18 :=
  @Fills.splitC 6 7 3 5 0 1 1 1 9 14 18 (box_798) (box_713.swap23)

private theorem box_800 : Fills 12 7 8 3 0 43 37 :=
  @Fills.splitA 6 6 7 8 2 1 0 20 23 19 18 (box_797) (box_799)

private theorem box_801 : Fills 12 15 8 7 0 39 78 :=
  @Fills.splitB 12 7 8 8 3 4 0 0 39 37 41 (box_800) (box_793.swap23)

private theorem box_802 : Fills 6 4 4 0 0 10 14 :=
  check_sound
    (Der.P 0 3 0 4 8 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_803 : Fills 6 8 4 0 2 10 25 :=
  @Fills.splitB 6 4 4 4 0 0 0 2 10 14 11 (box_802) (box_538.swap23)

private theorem box_804 : Fills 6 8 8 0 4 20 25 :=
  @Fills.splitC 6 8 4 4 0 0 2 2 10 10 25 (box_803) (box_803)

private theorem box_805 : Fills 6 8 8 4 0 20 18 :=
  @Fills.splitC 6 8 4 4 2 2 0 0 10 10 18 (box_719.swap23) (box_719.swap23)

private theorem box_806 : Fills 12 8 8 4 0 40 43 :=
  @Fills.splitA 6 6 8 8 0 4 0 20 20 25 18 (box_804) (box_805)

private theorem box_807 : Fills 12 15 8 10 0 34 75 :=
  @Fills.splitB 12 7 8 8 6 4 0 0 34 32 43 (box_613.swap23) (box_806)

private theorem box_808 : Fills 12 15 16 17 0 73 68 :=
  @Fills.splitC 12 15 8 8 7 10 0 0 39 34 68 (box_801) (box_807)

private theorem box_809 : Fills 12 29 16 35 0 55 128 :=
  @Fills.splitB 12 14 15 16 18 17 0 0 55 60 68 (box_795) (box_808)

private theorem box_810 : Fills 6 6 9 3 3 22 13 :=
  @Fills.splitC 6 6 4 5 2 1 1 2 9 13 13 (box_284) (box_542.swap23)

private theorem box_811 : Fills 12 6 9 6 0 44 26 :=
  @Fills.splitA 6 6 6 9 3 3 0 22 22 13 13 (box_810) (box_810)

private theorem box_812 : Fills 6 8 4 1 2 9 23 :=
  @Fills.splitB 6 4 4 4 0 1 0 2 9 14 9 (box_802) (box_326)

private theorem box_813 : Fills 6 8 9 3 2 21 21 :=
  @Fills.splitC 6 8 4 5 1 2 2 0 9 12 21 (box_812) (box_699.swap23)

private theorem box_814 : Fills 6 8 9 2 3 24 20 :=
  @Fills.splitC 6 8 4 5 1 1 2 1 10 14 20 (box_721.swap23) (box_744.swap23)

private theorem box_815 : Fills 12 8 9 5 0 45 41 :=
  @Fills.splitA 6 6 8 9 3 2 0 21 24 21 20 (box_813) (box_814)

private theorem box_816 : Fills 12 14 9 11 0 39 67 :=
  @Fills.splitB 12 6 8 9 6 5 0 0 39 26 41 (box_811) (box_815)

private theorem box_817 : Fills 12 14 17 20 0 75 58 :=
  @Fills.splitC 12 14 8 9 9 11 0 0 36 39 58 (box_794) (box_816)

private theorem box_818 : Fills 6 7 5 2 1 11 19 :=
  check_sound
    (Der.P 1 3 0 1 9 (Der.P 0 3 0 4 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_819 : Fills 6 7 9 2 1 23 19 :=
  @Fills.splitC 6 7 4 5 0 2 0 1 12 11 19 (box_715.swap23) (box_818)

private theorem box_820 : Fills 6 7 3 1 1 7 19 :=
  check_sound
    (Der.P 1 3 0 1 8 (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 2 1 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_821 : Fills 6 7 9 1 2 25 19 :=
  @Fills.splitC 6 7 3 6 1 0 1 1 7 18 19 (box_820) (box_766)

private theorem box_822 : Fills 12 7 9 3 0 48 38 :=
  @Fills.splitA 6 6 7 9 2 1 0 23 25 19 19 (box_819) (box_821)

private theorem box_823 : Fills 12 15 9 9 0 42 76 :=
  @Fills.splitB 12 7 8 9 3 6 0 0 42 38 38 (box_822) (box_725.swap23)

private theorem box_824 : Fills 12 15 17 19 0 76 66 :=
  @Fills.splitC 12 15 8 9 10 9 0 0 34 42 66 (box_807) (box_823)

private theorem box_825 : Fills 12 29 17 39 0 56 124 :=
  @Fills.splitB 12 14 15 17 20 19 0 0 56 58 66 (box_817) (box_824)

private theorem box_826 : Fills 12 29 33 74 0 111 89 :=
  @Fills.splitC 12 29 16 17 35 39 0 0 55 56 89 (box_809) (box_825)

private theorem box_827 : Fills 12 36 33 93 0 92 109 :=
  @Fills.splitB 12 7 29 33 19 74 0 0 92 20 89 (box_785) (box_826)

private theorem box_828 : Fills 12 71 33 185 0 0 213 :=
  @Fills.splitB 12 35 36 33 92 93 0 0 0 104 109 (box_760) (box_827)

private theorem box_829 : Fills 6 7 4 1 3 8 20 :=
  check_sound
    (Der.P 1 3 0 1 10 (Der.P 0 3 0 3 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 1 Der.U (Der.P 2 2 0 0 3 Der.W Der.W))) (Der.P 0 2 1 3 2 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_830 : Fills 6 7 9 3 4 19 18 :=
  @Fills.splitC 6 7 4 5 1 2 3 1 8 11 18 (box_829) (box_818)

private theorem box_831 : Fills 6 7 4 3 0 9 15 :=
  check_sound
    (Der.P 1 3 1 0 7 (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 3 1 5 4 (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_832 : Fills 6 7 9 4 3 22 14 :=
  @Fills.splitC 6 7 4 5 3 1 0 3 9 13 14 (box_831) (box_689.swap23)

private theorem box_833 : Fills 12 7 9 7 0 41 32 :=
  @Fills.splitA 6 6 7 9 3 4 0 19 22 18 14 (box_830) (box_832)

private theorem box_834 : Fills 12 7 19 10 0 98 29 :=
  @Fills.splitC 12 7 9 10 7 3 0 0 41 57 29 (box_833) (box_782)

private theorem box_835 : Fills 12 7 13 6 0 69 33 :=
  @Fills.splitC 12 7 2 11 2 4 0 0 8 61 33 (box_353.swap23) (box_771)

private theorem box_836 : Fills 12 7 19 12 0 93 27 :=
  @Fills.splitC 12 7 6 13 6 6 0 0 24 69 27 (box_362.swap23) (box_835)

private theorem box_837 : Fills 12 7 38 22 0 191 17 :=
  @Fills.splitC 12 7 19 19 10 12 0 0 98 93 17 (box_834) (box_836)

private theorem box_838 : Fills 12 6 4 0 0 24 36 :=
  @Fills.splitA 6 6 6 4 0 0 0 12 12 18 18 (box_728.swap23) (box_728.swap23)

private theorem box_839 : Fills 12 6 4 2 0 22 29 :=
  @Fills.splitA 6 6 6 4 1 1 0 10 12 16 13 (box_539) (box_360)

private theorem box_840 : Fills 12 12 4 2 0 22 65 :=
  @Fills.splitB 12 6 6 4 0 2 0 0 22 36 29 (box_838) (box_839)

private theorem box_841 : Fills 6 6 2 1 0 4 18 :=
  check_sound
    (Der.P 1 2 0 0 7 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) Der.W) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_842 : Fills 6 6 6 0 2 15 19 :=
  @Fills.splitB 6 2 4 6 0 0 1 1 15 6 13 (box_198.swap23) (box_734)

private theorem box_843 : Fills 6 6 8 1 2 19 18 :=
  @Fills.splitC 6 6 2 6 1 0 0 2 4 15 18 (box_841) (box_842)

private theorem box_844 : Fills 12 6 8 3 0 40 33 :=
  @Fills.splitA 6 6 6 8 2 1 0 21 19 15 18 (box_742) (box_843)

private theorem box_845 : Fills 12 12 8 10 0 33 57 :=
  @Fills.splitB 12 6 6 8 3 7 0 0 33 33 24 (box_844) (box_399)

private theorem box_846 : Fills 12 12 12 12 0 55 55 :=
  @Fills.splitC 12 12 4 8 2 10 0 0 22 33 55 (box_840) (box_845)

private theorem box_847 : Fills 6 6 5 3 2 8 15 :=
  check_sound
    (Der.P 1 3 3 0 6 (Der.P 0 3 2 3 3 (Der.P 2 2 2 0 0 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 0 3 0 8 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 1 1 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_848 : Fills 6 6 10 3 3 22 15 :=
  @Fills.splitC 6 6 5 5 3 0 2 1 8 14 15 (box_847) (box_722.swap23)

private theorem box_849 : Fills 6 6 10 3 3 27 12 :=
  @Fills.splitC 6 6 4 6 0 3 1 2 13 14 12 (box_734.swap23) (box_561)

private theorem box_850 : Fills 12 6 10 6 0 49 27 :=
  @Fills.splitA 6 6 6 10 3 3 0 22 27 15 12 (box_848) (box_849)

private theorem box_851 : Fills 6 6 6 0 2 17 17 :=
  check_sound
    (Der.P 0 3 0 8 9 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 1 3 0 0 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 2 3 0 0 6 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_852 : Fills 6 6 10 1 4 26 16 :=
  @Fills.splitC 6 6 4 6 1 0 2 2 9 17 16 (box_599.swap23) (box_851)

private theorem box_853 : Fills 6 6 6 3 1 13 14 :=
  @Fills.splitC 6 6 2 4 2 1 0 1 3 10 14 (box_573) (box_539)

private theorem box_854 : Fills 6 6 10 4 1 24 13 :=
  @Fills.splitC 6 6 4 6 1 3 0 1 11 13 13 (box_574) (box_853)

private theorem box_855 : Fills 12 6 10 5 0 50 29 :=
  @Fills.splitA 6 6 6 10 1 4 0 26 24 16 13 (box_852) (box_854)

private theorem box_856 : Fills 12 12 10 11 0 44 56 :=
  @Fills.splitB 12 6 6 10 6 5 0 0 44 27 29 (box_850) (box_855)

private theorem box_857 : Fills 12 12 14 13 0 66 54 :=
  @Fills.splitC 12 12 4 10 2 11 0 0 22 44 54 (box_840) (box_856)

private theorem box_858 : Fills 12 12 26 25 0 121 42 :=
  @Fills.splitC 12 12 12 14 12 13 0 0 55 66 42 (box_846) (box_857)

private theorem box_859 : Fills 12 12 38 37 0 176 30 :=
  @Fills.splitC 12 12 12 26 12 25 0 0 55 121 30 (box_846) (box_858)

private theorem box_860 : Fills 6 7 4 1 1 9 21 :=
  check_sound
    (Der.P 1 3 0 1 9 (Der.P 0 3 0 3 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 2 1 3 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 2 2 0 0 3 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 1 0 0 2 Der.U Der.W)) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_861 : Fills 6 7 4 1 1 13 14 :=
  check_sound
    (Der.P 1 3 0 1 6 (Der.P 0 3 0 7 3 (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 2 1 3 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_862 : Fills 12 7 4 2 0 22 35 :=
  @Fills.splitA 6 6 7 4 1 1 0 9 13 21 14 (box_860) (box_861)

private theorem box_863 : Fills 12 13 4 2 0 22 71 :=
  @Fills.splitB 12 6 7 4 0 2 0 0 22 36 35 (box_838) (box_862)

private theorem box_864 : Fills 6 6 5 0 2 13 18 :=
  check_sound
    (Der.P 1 3 0 1 9 (Der.P 0 3 0 4 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 0 3 0 4 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_865 : Fills 6 6 9 0 3 24 18 :=
  @Fills.splitC 6 6 4 5 0 0 1 2 11 13 18 (box_765.swap23) (box_864)

private theorem box_866 : Fills 12 6 9 3 0 46 33 :=
  @Fills.splitA 6 6 6 9 3 0 0 22 24 15 18 (box_730.swap23) (box_865)

private theorem box_867 : Fills 12 13 9 11 0 38 62 :=
  @Fills.splitB 12 6 7 9 3 8 0 0 38 33 29 (box_866) (box_373.swap23)

private theorem box_868 : Fills 12 13 13 13 0 60 60 :=
  @Fills.splitC 12 13 4 9 2 11 0 0 22 38 60 (box_863) (box_867)

private theorem box_869 : Fills 12 26 13 26 0 47 120 :=
  @Fills.splitB 12 13 13 13 13 13 0 0 47 60 60 (box_868) (box_868)

private theorem box_870 : Fills 12 26 26 52 0 94 94 :=
  @Fills.splitC 12 26 13 13 26 26 0 0 47 47 94 (box_869) (box_869)

private theorem box_871 : Fills 12 26 38 77 0 136 69 :=
  @Fills.splitC 12 26 12 26 25 52 0 0 42 94 69 (box_858.swap23) (box_870)

private theorem box_872 : Fills 12 52 38 154 0 59 138 :=
  @Fills.splitB 12 26 26 38 77 77 0 0 59 69 69 (box_871) (box_871)

private theorem box_873 : Fills 12 64 38 191 0 22 168 :=
  @Fills.splitB 12 12 52 38 37 154 0 0 22 30 138 (box_859) (box_872)

private theorem box_874 : Fills 12 71 38 213 0 0 185 :=
  @Fills.splitB 12 7 64 38 22 191 0 0 0 17 168 (box_837) (box_873)

private theorem box_875 : Fills 12 71 71 398 0 0 0 :=
  @Fills.splitC 12 71 33 38 185 213 0 0 0 0 0 (box_828) (box_874)

private theorem box_876 : Fills 5 5 5 0 1 10 14 :=
  check_sound
    (Der.P 1 2 0 0 6 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 1 0 0 3 Der.U (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_877 : Fills 2 5 5 1 0 4 4 :=
  check_sound
    (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_878 : Fills 7 5 5 1 0 18 14 :=
  @Fills.splitA 2 5 5 5 1 0 0 4 14 4 10 (box_877) (box_876.swap23)

private theorem box_879 : Fills 12 5 5 1 0 28 28 :=
  @Fills.splitA 5 7 5 5 0 1 0 10 18 14 14 (box_876) (box_878)

private theorem box_880 : Fills 6 10 5 1 1 14 27 :=
  @Fills.splitB 6 5 5 5 0 1 0 1 14 15 12 (box_751) (box_532.swap23)

private theorem box_881 : Fills 6 10 5 1 1 13 29 :=
  @Fills.splitB 6 4 6 5 1 0 0 1 13 11 18 (box_443.swap23) (box_722.swap23)

private theorem box_882 : Fills 12 10 5 2 0 27 56 :=
  @Fills.splitA 6 6 10 5 1 1 0 14 13 27 29 (box_880) (box_881)

private theorem box_883 : Fills 12 15 5 3 0 26 84 :=
  @Fills.splitB 12 5 10 5 1 2 0 0 26 28 56 (box_879) (box_882)

private theorem box_884 : Fills 12 30 5 6 0 23 168 :=
  @Fills.splitB 12 15 15 5 3 3 0 0 23 84 84 (box_883) (box_883)

private theorem box_885 : Fills 12 35 5 7 0 22 196 :=
  @Fills.splitB 12 5 30 5 1 6 0 0 22 28 168 (box_879) (box_884)

private theorem box_886 : Fills 12 70 5 14 0 15 392 :=
  @Fills.splitB 12 35 35 5 7 7 0 0 15 196 196 (box_885) (box_885)

private theorem box_887 : Fills 12 140 5 28 0 1 784 :=
  @Fills.splitB 12 70 70 5 14 14 0 0 1 392 392 (box_886) (box_886)

private theorem box_888 : Fills 12 145 5 29 0 0 812 :=
  @Fills.splitB 12 5 140 5 1 28 0 0 0 28 784 (box_879) (box_887)

private theorem box_889 : Fills 6 10 4 1 0 11 28 :=
  @Fills.splitB 6 5 5 4 0 1 0 0 11 15 13 (box_702) (box_443)

private theorem box_890 : Fills 6 6 6 0 1 17 18 :=
  @Fills.splitC 6 6 3 3 0 0 0 1 9 8 18 (box_690) (box_768.swap23)

private theorem box_891 : Fills 6 10 6 1 2 16 28 :=
  @Fills.splitB 6 4 6 6 1 0 1 1 16 10 18 (box_539.swap23) (box_890)

private theorem box_892 : Fills 6 10 10 2 2 27 27 :=
  @Fills.splitC 6 10 4 6 1 1 0 2 11 16 27 (box_889) (box_891)

private theorem box_893 : Fills 12 10 10 4 0 54 54 :=
  @Fills.splitA 6 6 10 10 2 2 0 27 27 27 27 (box_892) (box_892)

private theorem box_894 : Fills 12 15 10 6 0 52 81 :=
  @Fills.splitB 12 5 10 10 2 4 0 0 52 27 54 (box_882.swap23) (box_893)

private theorem box_895 : Fills 12 15 15 9 0 78 78 :=
  @Fills.splitC 12 15 5 10 3 6 0 0 26 52 78 (box_883) (box_894)

private theorem box_896 : Fills 12 30 15 18 0 69 156 :=
  @Fills.splitB 12 15 15 15 9 9 0 0 69 78 78 (box_895) (box_895)

private theorem box_897 : Fills 12 30 30 36 0 138 138 :=
  @Fills.splitC 12 30 15 15 18 18 0 0 69 69 138 (box_896) (box_896)

private theorem box_898 : Fills 12 35 30 42 0 132 161 :=
  @Fills.splitB 12 5 30 30 6 36 0 0 132 23 138 (box_884.swap23) (box_897)

private theorem box_899 : Fills 12 35 35 49 0 154 154 :=
  @Fills.splitC 12 35 5 30 7 42 0 0 22 132 154 (box_885) (box_898)

private theorem box_900 : Fills 12 70 35 98 0 105 308 :=
  @Fills.splitB 12 35 35 35 49 49 0 0 105 154 154 (box_899) (box_899)

private theorem box_901 : Fills 12 70 70 196 0 210 210 :=
  @Fills.splitC 12 70 35 35 98 98 0 0 105 105 210 (box_900) (box_900)

private theorem box_902 : Fills 12 140 70 392 0 14 420 :=
  @Fills.splitB 12 70 70 70 196 196 0 0 14 210 210 (box_901) (box_901)

private theorem box_903 : Fills 12 140 140 784 0 28 28 :=
  @Fills.splitC 12 140 70 70 392 392 0 0 14 14 28 (box_902) (box_902)

private theorem box_904 : Fills 12 145 140 812 0 0 29 :=
  @Fills.splitB 12 5 140 140 28 784 0 0 0 1 28 (box_887.swap23) (box_903)

private theorem box_905 : Fills 12 145 145 841 0 0 0 :=
  @Fills.splitC 12 145 5 140 29 812 0 0 0 0 0 (box_888) (box_904)

private theorem box_906 : Fills 6 9 4 2 0 10 23 :=
  @Fills.splitB 6 4 5 4 1 1 0 0 10 10 13 (box_283.swap23) (box_443)

private theorem box_907 : Fills 6 9 5 1 1 14 24 :=
  @Fills.splitB 6 4 5 5 0 1 0 1 14 12 12 (box_702.swap23) (box_532.swap23)

private theorem box_908 : Fills 6 9 9 3 1 24 22 :=
  @Fills.splitC 6 9 4 5 2 1 0 1 10 14 22 (box_906) (box_907)

private theorem box_909 : Fills 6 4 4 0 0 12 12 :=
  check_sound
    (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_910 : Fills 6 9 4 0 0 12 27 :=
  @Fills.splitB 6 4 5 4 0 0 0 0 12 12 15 (box_909) (box_702)

private theorem box_911 : Fills 6 9 5 0 0 15 27 :=
  @Fills.splitB 6 4 5 5 0 0 0 0 15 12 15 (box_702.swap23) (box_751)

private theorem box_912 : Fills 6 9 9 0 0 27 27 :=
  @Fills.splitC 6 9 4 5 0 0 0 0 12 15 27 (box_910) (box_911)

private theorem box_913 : Fills 6 18 9 3 1 24 49 :=
  @Fills.splitB 6 9 9 9 3 0 1 0 24 22 27 (box_908) (box_912)

private theorem box_914 : Fills 6 9 4 1 0 11 25 :=
  @Fills.splitB 6 4 5 4 0 1 0 0 11 12 13 (box_909) (box_443)

private theorem box_915 : Fills 3 9 5 0 3 9 9 :=
  check_sound
    (Der.P 1 3 0 1 3 (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 1 3 0 1 3 (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_916 : Fills 3 9 5 2 1 3 15 :=
  check_sound
    (Der.P 1 4 0 0 8 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 2 0 0 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_917 : Fills 6 9 5 2 1 12 24 :=
  @Fills.splitA 3 3 9 5 0 2 1 9 3 9 15 (box_915) (box_916)

private theorem box_918 : Fills 6 9 9 3 1 23 23 :=
  @Fills.splitC 6 9 4 5 1 2 0 1 11 12 23 (box_914) (box_917)

private theorem box_919 : Fills 6 18 9 6 2 20 46 :=
  @Fills.splitB 6 9 9 9 3 3 1 1 20 23 23 (box_918) (box_918)

private theorem box_920 : Fills 6 18 18 9 3 44 43 :=
  @Fills.splitC 6 18 9 9 3 6 1 2 24 20 43 (box_913) (box_919)

private theorem box_921 : Fills 6 9 3 0 2 8 26 :=
  check_sound
    (Der.P 1 3 0 1 8 (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 2 1 0 0 3 Der.U (Der.P 1 2 0 0 7 (Der.P 0 3 0 2 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) Der.W) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_922 : Fills 6 9 6 0 1 18 26 :=
  @Fills.splitB 6 4 5 6 0 0 0 1 18 12 14 (box_728) (box_722)

private theorem box_923 : Fills 6 9 9 0 3 26 26 :=
  @Fills.splitC 6 9 3 6 0 0 2 1 8 18 26 (box_921) (box_922)

private theorem box_924 : Fills 6 18 9 3 4 23 49 :=
  @Fills.splitB 6 9 9 9 3 0 1 3 23 23 26 (box_918) (box_923)

private theorem box_925 : Fills 6 18 18 6 5 47 46 :=
  @Fills.splitC 6 18 9 9 3 3 1 4 24 23 46 (box_913) (box_924)

private theorem box_926 : Fills 6 36 18 15 8 38 89 :=
  @Fills.splitB 6 18 18 18 9 6 3 5 38 43 46 (box_920) (box_925)

private theorem box_927 : Fills 6 36 18 12 10 41 92 :=
  @Fills.splitB 6 18 18 18 6 6 5 5 41 46 46 (box_925) (box_925)

private theorem box_928 : Fills 6 36 36 27 18 79 77 :=
  @Fills.splitC 6 36 18 18 15 12 8 10 38 41 77 (box_926) (box_927)

private theorem box_929 : Fills 6 36 72 54 36 158 50 :=
  @Fills.splitC 6 36 36 36 27 27 18 18 79 79 50 (box_928) (box_928)

private theorem box_930 : Fills 6 18 36 12 10 94 40 :=
  @Fills.splitC 6 18 18 18 6 6 5 5 47 47 40 (box_925) (box_925)

private theorem box_931 : Fills 6 4 8 0 0 24 12 :=
  check_sound
    (Der.P 2 4 0 0 12 (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_932 : Fills 6 9 8 2 0 22 24 :=
  @Fills.splitB 6 4 5 8 0 2 0 0 22 12 12 (box_931) (box_699)

private theorem box_933 : Fills 6 9 10 1 1 29 25 :=
  @Fills.splitC 6 9 4 6 1 0 0 1 11 18 25 (box_914) (box_922)

private theorem box_934 : Fills 6 9 18 3 1 51 23 :=
  @Fills.splitC 6 9 8 10 2 1 0 1 22 29 23 (box_932) (box_933)

private theorem box_935 : Fills 6 10 8 2 0 22 27 :=
  @Fills.splitB 6 5 5 8 0 2 0 0 22 15 12 (box_703) (box_699)

private theorem box_936 : Fills 6 5 6 0 0 18 15 :=
  @Fills.splitC 6 5 3 3 0 0 0 0 9 9 15 (box_712) (box_712)

private theorem box_937 : Fills 6 10 6 0 1 18 29 :=
  @Fills.splitB 6 5 5 6 0 0 0 1 18 15 14 (box_936) (box_722)

private theorem box_938 : Fills 6 10 10 1 1 29 28 :=
  @Fills.splitC 6 10 4 6 1 0 0 1 11 18 28 (box_889) (box_937)

private theorem box_939 : Fills 6 10 18 3 1 51 26 :=
  @Fills.splitC 6 10 8 10 2 1 0 1 22 29 26 (box_935) (box_938)

private theorem box_940 : Fills 6 19 18 6 2 48 49 :=
  @Fills.splitB 6 9 10 18 3 3 1 1 48 23 26 (box_934) (box_939)

private theorem box_941 : Fills 6 10 10 3 3 25 26 :=
  @Fills.splitC 6 10 4 6 1 2 0 3 11 14 26 (box_889) (box_749)

private theorem box_942 : Fills 6 10 18 5 3 47 24 :=
  @Fills.splitC 6 10 8 10 2 3 0 3 22 25 24 (box_935) (box_941)

private theorem box_943 : Fills 6 19 18 8 7 44 47 :=
  @Fills.splitB 6 9 10 18 3 5 4 3 44 23 24 (box_924.swap23) (box_942)

private theorem box_944 : Fills 6 19 36 14 9 92 41 :=
  @Fills.splitC 6 19 18 18 6 8 2 7 48 44 41 (box_940) (box_943)

private theorem box_945 : Fills 6 37 36 26 19 80 81 :=
  @Fills.splitB 6 18 19 36 12 14 10 9 80 40 41 (box_930) (box_944)

private theorem box_946 : Fills 6 37 72 52 38 160 55 :=
  @Fills.splitC 6 37 36 36 26 26 19 19 80 80 55 (box_945) (box_945)

private theorem box_947 : Fills 6 73 72 106 74 106 105 :=
  @Fills.splitB 6 36 37 72 54 52 36 38 106 50 55 (box_929) (box_946)

private theorem box_948 : Fills 6 146 72 212 148 0 210 :=
  @Fills.splitB 6 73 73 72 106 106 74 74 0 105 105 (box_947) (box_947)

private theorem box_949 : Fills 6 17 9 2 3 24 48 :=
  @Fills.splitB 6 8 9 9 2 0 0 3 24 22 26 (box_932.swap23) (box_923)

private theorem box_950 : Fills 6 17 18 4 6 48 46 :=
  @Fills.splitC 6 17 9 9 2 2 3 3 24 24 46 (box_949) (box_949)

private theorem box_951 : Fills 6 18 18 6 8 46 46 :=
  @Fills.splitC 6 18 9 9 3 3 4 4 23 23 46 (box_924) (box_924)

private theorem box_952 : Fills 6 35 18 10 14 42 92 :=
  @Fills.splitB 6 17 18 18 4 6 6 8 42 46 46 (box_950) (box_951)

private theorem box_953 : Fills 6 8 4 1 0 11 22 :=
  check_sound
    (Der.P 1 4 0 0 12 (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 0 2 1 3 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_954 : Fills 6 8 6 1 3 15 22 :=
  @Fills.splitB 6 3 5 6 0 1 1 2 15 9 13 (box_183.swap23) (box_542)

private theorem box_955 : Fills 6 8 10 2 3 26 21 :=
  @Fills.splitC 6 8 4 6 1 1 0 3 11 15 21 (box_953) (box_954)

private theorem box_956 : Fills 6 9 5 3 1 10 24 :=
  @Fills.splitB 6 4 5 5 2 1 0 1 10 10 14 (box_603) (box_532)

private theorem box_957 : Fills 6 9 10 3 1 25 24 :=
  @Fills.splitC 6 9 5 5 3 0 1 0 10 15 24 (box_956) (box_911)

private theorem box_958 : Fills 6 17 10 5 4 23 45 :=
  @Fills.splitB 6 8 9 10 2 3 3 1 23 21 24 (box_955) (box_957)

private theorem box_959 : Fills 6 17 19 7 7 47 43 :=
  @Fills.splitC 6 17 9 10 2 5 3 4 24 23 43 (box_949) (box_958)

private theorem box_960 : Fills 6 9 9 3 4 22 22 :=
  @Fills.splitC 6 9 4 5 2 1 3 1 8 14 22 (box_474) (box_907)

private theorem box_961 : Fills 6 3 5 0 1 13 9 :=
  check_sound
    (Der.P 0 3 0 4 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_962 : Fills 6 9 5 0 3 13 27 :=
  @Fills.splitB 6 3 6 5 0 0 1 2 13 9 18 (box_961) (box_864)

private theorem box_963 : Fills 6 9 9 0 3 25 27 :=
  @Fills.splitC 6 9 4 5 0 0 0 3 12 13 27 (box_910) (box_962)

private theorem box_964 : Fills 6 18 9 3 7 22 49 :=
  @Fills.splitB 6 9 9 9 3 0 4 3 22 22 27 (box_960) (box_963)

private theorem box_965 : Fills 6 2 4 0 1 11 5 :=
  check_sound
    (Der.P 0 2 0 3 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_966 : Fills 6 8 4 0 2 11 23 :=
  @Fills.splitB 6 2 6 4 0 0 1 1 11 5 18 (box_965) (box_765.swap23)

private theorem box_967 : Fills 6 8 6 0 1 18 23 :=
  @Fills.splitB 6 4 4 6 0 0 0 1 18 12 11 (box_728) (box_765)

private theorem box_968 : Fills 6 8 10 0 3 29 23 :=
  @Fills.splitC 6 8 4 6 0 0 2 1 11 18 23 (box_966) (box_967)

private theorem box_969 : Fills 6 18 10 2 5 27 50 :=
  @Fills.splitB 6 8 10 10 0 2 3 2 27 23 27 (box_968) (box_892)

private theorem box_970 : Fills 6 18 19 5 12 49 47 :=
  @Fills.splitC 6 18 9 10 3 2 7 5 22 27 47 (box_964) (box_969)

private theorem box_971 : Fills 6 35 19 12 19 42 90 :=
  @Fills.splitB 6 17 18 19 7 5 7 12 42 43 47 (box_959) (box_970)

private theorem box_972 : Fills 6 35 37 22 33 84 80 :=
  @Fills.splitC 6 35 18 19 10 12 14 19 42 42 80 (box_952) (box_971)

private theorem box_973 : Fills 6 9 4 1 3 9 25 :=
  @Fills.splitB 6 4 5 4 0 1 0 3 9 14 11 (box_802) (box_156)

private theorem box_974 : Fills 6 9 10 1 4 27 25 :=
  @Fills.splitC 6 9 4 6 1 0 3 1 9 18 25 (box_973) (box_922)

private theorem box_975 : Fills 6 9 10 4 2 24 22 :=
  @Fills.splitC 6 9 5 5 2 2 1 1 12 12 22 (box_917) (box_917)

private theorem box_976 : Fills 6 18 10 5 6 23 47 :=
  @Fills.splitB 6 9 9 10 1 4 4 2 23 25 22 (box_974) (box_975)

private theorem box_977 : Fills 6 18 19 8 10 46 44 :=
  @Fills.splitC 6 18 9 10 3 5 4 6 23 23 44 (box_924) (box_976)

private theorem box_978 : Fills 6 18 37 14 18 92 38 :=
  @Fills.splitC 6 18 18 19 6 8 8 10 46 46 38 (box_951) (box_977)

private theorem box_979 : Fills 6 20 18 7 8 45 51 :=
  @Fills.splitB 6 10 10 18 5 2 3 5 45 24 27 (box_942) (box_969.swap23)

private theorem box_980 : Fills 6 9 19 4 5 50 22 :=
  @Fills.splitC 6 9 9 10 3 1 1 4 23 27 22 (box_918) (box_974)

private theorem box_981 : Fills 6 11 9 2 2 24 30 :=
  @Fills.splitB 6 5 6 9 2 0 1 1 24 12 18 (box_917.swap23) (box_922.swap23)

private theorem box_982 : Fills 6 6 10 1 3 27 16 :=
  @Fills.splitC 6 6 4 6 1 0 1 2 10 17 16 (box_539) (box_851)

private theorem box_983 : Fills 6 11 10 2 4 26 30 :=
  @Fills.splitB 6 5 6 10 1 1 1 3 26 14 16 (box_880.swap23) (box_982)

private theorem box_984 : Fills 6 11 19 4 6 50 28 :=
  @Fills.splitC 6 11 9 10 2 2 2 4 24 26 28 (box_981) (box_983)

private theorem box_985 : Fills 6 20 19 8 11 46 50 :=
  @Fills.splitB 6 9 11 19 4 4 5 6 46 22 28 (box_980) (box_984)

private theorem box_986 : Fills 6 20 37 15 19 91 43 :=
  @Fills.splitC 6 20 18 19 7 8 8 11 45 46 43 (box_979) (box_985)

private theorem box_987 : Fills 6 38 37 29 37 77 81 :=
  @Fills.splitB 6 18 20 37 14 15 18 19 77 38 43 (box_978) (box_986)

private theorem box_988 : Fills 6 73 37 51 70 55 161 :=
  @Fills.splitB 6 35 38 37 22 29 33 37 55 80 81 (box_972) (box_987)

private theorem box_989 : Fills 6 35 19 15 17 39 87 :=
  @Fills.splitB 6 17 18 19 7 8 7 10 39 43 44 (box_959) (box_977)

private theorem box_990 : Fills 6 35 37 25 31 81 77 :=
  @Fills.splitC 6 35 18 19 10 15 14 17 42 39 77 (box_952) (box_989)

private theorem box_991 : Fills 6 73 37 54 68 52 158 :=
  @Fills.splitB 6 35 38 37 25 29 31 37 52 77 81 (box_990) (box_987)

private theorem box_992 : Fills 6 73 74 105 138 107 107 :=
  @Fills.splitC 6 73 37 37 51 54 70 68 55 52 107 (box_988) (box_991)

private theorem box_993 : Fills 6 9 8 0 0 24 27 :=
  @Fills.splitB 6 4 5 8 0 0 0 0 24 12 15 (box_931) (box_703)

private theorem box_994 : Fills 6 9 17 3 1 46 24 :=
  @Fills.splitC 6 9 8 9 0 3 0 1 24 22 24 (box_993) (box_908.swap23)

private theorem box_995 : Fills 6 5 4 0 1 11 15 :=
  check_sound
    (Der.P 0 1 0 0 5 Der.U (Der.P 2 2 0 0 6 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_996 : Fills 6 5 8 0 1 23 15 :=
  @Fills.splitC 6 5 4 4 0 0 0 1 12 11 15 (box_702) (box_995)

private theorem box_997 : Fills 6 9 8 0 3 23 26 :=
  @Fills.splitB 6 4 5 8 0 0 2 1 23 11 15 (box_966.swap23) (box_996)

private theorem box_998 : Fills 6 9 17 3 4 46 23 :=
  @Fills.splitC 6 9 8 9 0 3 3 1 23 23 23 (box_997) (box_918)

private theorem box_999 : Fills 6 18 17 6 5 43 47 :=
  @Fills.splitB 6 9 9 17 3 3 1 4 43 24 23 (box_994) (box_998)

private theorem box_1000 : Fills 6 9 17 0 3 49 27 :=
  @Fills.splitC 6 9 8 9 0 0 0 3 24 25 27 (box_993) (box_963)

private theorem box_1001 : Fills 6 5 8 1 2 23 12 :=
  @Fills.splitC 6 5 3 5 0 1 1 1 9 14 12 (box_961.swap23) (box_532.swap23)

private theorem box_1002 : Fills 6 9 8 1 2 23 24 :=
  @Fills.splitB 6 4 5 8 0 1 0 2 23 12 12 (box_931) (box_1001)

private theorem box_1003 : Fills 6 9 17 4 6 45 21 :=
  @Fills.splitC 6 9 8 9 1 3 2 4 23 22 21 (box_1002) (box_960)

private theorem box_1004 : Fills 6 18 17 4 9 45 48 :=
  @Fills.splitB 6 9 9 17 0 4 3 6 45 27 21 (box_1000) (box_1003)

private theorem box_1005 : Fills 6 36 17 10 14 39 95 :=
  @Fills.splitB 6 18 18 17 6 4 5 9 39 47 48 (box_999) (box_1004)

private theorem box_1006 : Fills 6 18 10 4 5 24 49 :=
  @Fills.splitB 6 9 9 10 3 1 1 4 24 24 25 (box_957) (box_974)

private theorem box_1007 : Fills 6 18 10 4 2 25 49 :=
  @Fills.splitB 6 8 10 10 2 2 0 2 25 22 27 (box_935.swap23) (box_892)

private theorem box_1008 : Fills 6 18 20 8 7 49 45 :=
  @Fills.splitC 6 18 10 10 4 4 5 2 24 25 45 (box_1006) (box_1007)

private theorem box_1009 : Fills 6 18 20 7 11 50 45 :=
  @Fills.splitC 6 18 10 10 5 2 6 5 23 27 45 (box_976) (box_969)

private theorem box_1010 : Fills 6 36 20 15 18 42 90 :=
  @Fills.splitB 6 18 18 20 8 7 7 11 42 45 45 (box_1008) (box_1009)

private theorem box_1011 : Fills 6 36 37 25 32 81 80 :=
  @Fills.splitC 6 36 17 20 10 15 14 18 39 42 80 (box_1005) (box_1010)

private theorem box_1012 : Fills 6 8 8 0 0 24 24 :=
  check_sound
    (Der.P 2 4 0 0 12 (Der.P 1 4 0 0 12 (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)))) (Der.P 1 4 0 0 12 (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 0 3 0 6 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1013 : Fills 6 8 17 1 2 48 23 :=
  @Fills.splitC 6 8 8 9 0 1 0 2 24 24 23 (box_1012) (box_1002.swap23)

private theorem box_1014 : Fills 6 10 17 6 5 43 22 :=
  @Fills.splitC 6 10 8 9 2 4 3 2 21 22 22 (box_955.swap23) (box_975.swap23)

private theorem box_1015 : Fills 6 18 17 7 7 42 45 :=
  @Fills.splitB 6 8 10 17 1 6 2 5 42 23 22 (box_1013) (box_1014)

private theorem box_1016 : Fills 6 6 8 1 2 23 15 :=
  @Fills.splitC 6 6 3 5 0 1 1 1 9 14 15 (box_183) (box_557.swap23)

private theorem box_1017 : Fills 6 11 8 1 2 23 30 :=
  @Fills.splitB 6 5 6 8 0 1 0 2 23 15 15 (box_703) (box_1016)

private theorem box_1018 : Fills 6 11 9 4 4 21 27 :=
  @Fills.splitB 6 5 6 9 1 3 1 3 21 14 13 (box_907.swap23) (box_810)

private theorem box_1019 : Fills 6 11 17 5 6 44 26 :=
  @Fills.splitC 6 11 8 9 1 4 2 4 23 21 26 (box_1017) (box_1018)

private theorem box_1020 : Fills 6 19 17 6 8 43 49 :=
  @Fills.splitB 6 8 11 17 1 5 2 6 43 23 26 (box_1013) (box_1019)

private theorem box_1021 : Fills 6 37 17 13 15 36 94 :=
  @Fills.splitB 6 18 19 17 7 6 7 8 36 45 49 (box_1015) (box_1020)

private theorem box_1022 : Fills 6 19 10 4 7 24 51 :=
  @Fills.splitB 6 9 10 10 1 3 4 3 24 25 26 (box_974) (box_941)

private theorem box_1023 : Fills 6 5 5 0 1 15 14 :=
  check_sound
    (Der.P 0 1 0 0 5 Der.U (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 7 (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1024 : Fills 6 9 5 0 1 15 26 :=
  @Fills.splitB 6 4 5 5 0 0 0 1 15 12 14 (box_702.swap23) (box_1023)

private theorem box_1025 : Fills 6 9 10 2 2 27 24 :=
  @Fills.splitC 6 9 5 5 0 2 1 1 15 12 24 (box_1024) (box_917)

private theorem box_1026 : Fills 6 19 10 4 4 25 51 :=
  @Fills.splitB 6 9 10 10 2 2 2 2 25 24 27 (box_1025) (box_892)

private theorem box_1027 : Fills 6 19 20 8 11 49 47 :=
  @Fills.splitC 6 19 10 10 4 4 7 4 24 25 47 (box_1022) (box_1026)

private theorem box_1028 : Fills 6 37 20 15 22 42 92 :=
  @Fills.splitB 6 18 19 20 7 8 11 11 42 45 47 (box_1009) (box_1027)

private theorem box_1029 : Fills 6 37 37 28 37 78 79 :=
  @Fills.splitC 6 37 17 20 13 15 15 22 36 42 79 (box_1021) (box_1028)

private theorem box_1030 : Fills 6 73 37 53 69 53 159 :=
  @Fills.splitB 6 36 37 37 25 28 32 37 53 80 79 (box_1011) (box_1029)

private theorem box_1031 : Fills 6 73 74 107 137 105 105 :=
  @Fills.splitC 6 73 37 37 54 53 68 69 52 53 105 (box_991) (box_1030)

private theorem box_1032 : Fills 6 146 74 212 275 0 212 :=
  @Fills.splitB 6 73 73 74 105 107 138 137 0 107 105 (box_992) (box_1031)

private theorem box_1033 : Fills 6 12 8 2 2 21 33 :=
  @Fills.splitB 6 6 6 8 0 2 1 1 21 18 15 (box_967.swap23) (box_742)

private theorem box_1034 : Fills 6 12 10 1 3 28 34 :=
  @Fills.splitB 6 6 6 10 0 1 1 2 28 18 16 (box_937.swap23) (box_891.swap23)

private theorem box_1035 : Fills 6 12 18 3 5 49 32 :=
  @Fills.splitC 6 12 8 10 2 1 2 3 21 28 32 (box_1033) (box_1034)

private theorem box_1036 : Fills 6 6 8 0 0 24 18 :=
  @Fills.splitC 6 6 4 4 0 0 0 0 12 12 18 (box_728.swap23) (box_728.swap23)

private theorem box_1037 : Fills 6 12 8 2 0 22 33 :=
  @Fills.splitB 6 6 6 8 0 2 0 0 22 18 15 (box_1036) (box_700)

private theorem box_1038 : Fills 6 6 10 3 0 25 15 :=
  @Fills.splitC 6 6 5 5 3 0 0 0 10 15 15 (box_729.swap23) (box_936.swap23)

private theorem box_1039 : Fills 6 12 10 4 3 24 31 :=
  @Fills.splitB 6 6 6 10 1 3 3 0 24 16 15 (box_982) (box_1038)

private theorem box_1040 : Fills 6 12 18 6 3 46 29 :=
  @Fills.splitC 6 12 8 10 2 4 0 3 22 24 29 (box_1037) (box_1039)

private theorem box_1041 : Fills 6 24 18 9 8 43 61 :=
  @Fills.splitB 6 12 12 18 3 6 5 3 43 32 29 (box_1035) (box_1040)

private theorem box_1042 : Fills 6 24 18 6 10 46 64 :=
  @Fills.splitB 6 12 12 18 3 3 5 5 46 32 32 (box_1035) (box_1035)

private theorem box_1043 : Fills 6 24 36 15 18 89 55 :=
  @Fills.splitC 6 24 18 18 9 6 8 10 43 46 55 (box_1041) (box_1042)

private theorem box_1044 : Fills 6 24 36 18 16 86 52 :=
  @Fills.splitC 6 24 18 18 9 9 8 8 43 43 52 (box_1041) (box_1041)

private theorem box_1045 : Fills 6 48 36 33 34 71 107 :=
  @Fills.splitB 6 24 24 36 15 18 18 16 71 55 52 (box_1043) (box_1044)

private theorem box_1046 : Fills 6 48 72 66 68 142 74 :=
  @Fills.splitC 6 48 36 36 33 33 34 34 71 71 74 (box_1045) (box_1045)

private theorem box_1047 : Fills 6 8 8 2 0 22 21 :=
  @Fills.splitC 6 8 4 4 1 1 0 0 11 11 21 (box_953) (box_953)

private theorem box_1048 : Fills 6 16 8 2 0 22 45 :=
  @Fills.splitB 6 8 8 8 0 2 0 0 22 24 21 (box_1012) (box_1047)

private theorem box_1049 : Fills 6 8 10 1 2 27 23 :=
  @Fills.splitC 6 8 5 5 0 1 0 2 15 12 23 (box_703.swap23) (box_1001.swap23)

private theorem box_1050 : Fills 6 16 10 3 5 25 44 :=
  @Fills.splitB 6 8 8 10 2 1 3 2 25 21 23 (box_955) (box_1049)

private theorem box_1051 : Fills 6 16 18 5 5 47 42 :=
  @Fills.splitC 6 16 8 10 2 3 0 5 22 25 42 (box_1048) (box_1050)

private theorem box_1052 : Fills 6 16 9 4 3 22 42 :=
  @Fills.splitB 6 8 8 9 2 2 3 0 22 20 22 (box_814) (box_932.swap23)

private theorem box_1053 : Fills 6 16 18 8 6 44 38 :=
  @Fills.splitC 6 16 9 9 4 4 3 3 22 22 38 (box_1052) (box_1052)

private theorem box_1054 : Fills 6 32 18 13 11 39 80 :=
  @Fills.splitB 6 16 16 18 5 8 5 6 39 42 38 (box_1051) (box_1053)

private theorem box_1055 : Fills 6 16 9 1 5 25 45 :=
  @Fills.splitB 6 7 9 9 1 0 2 3 25 19 26 (box_821) (box_923)

private theorem box_1056 : Fills 6 16 18 5 8 47 41 :=
  @Fills.splitC 6 16 9 9 1 4 5 3 25 22 41 (box_1055) (box_1052)

private theorem box_1057 : Fills 6 32 18 10 13 42 83 :=
  @Fills.splitB 6 16 16 18 5 5 5 8 42 42 41 (box_1051) (box_1056)

private theorem box_1058 : Fills 6 32 36 23 24 81 70 :=
  @Fills.splitC 6 32 18 18 13 10 11 13 39 42 70 (box_1054) (box_1057)

private theorem box_1059 : Fills 6 32 72 46 48 162 47 :=
  @Fills.splitC 6 32 36 36 23 23 24 24 81 81 47 (box_1058) (box_1058)

private theorem box_1060 : Fills 6 33 18 12 12 40 84 :=
  @Fills.splitB 6 16 17 18 5 7 5 7 40 42 42 (box_1051) (box_1015.swap23)

private theorem box_1061 : Fills 6 33 36 24 24 80 72 :=
  @Fills.splitC 6 33 18 18 12 12 12 12 40 40 72 (box_1060) (box_1060)

private theorem box_1062 : Fills 6 66 36 48 48 56 144 :=
  @Fills.splitB 6 33 33 36 24 24 24 24 56 72 72 (box_1061) (box_1061)

private theorem box_1063 : Fills 6 66 72 96 96 112 96 :=
  @Fills.splitC 6 66 36 36 48 48 48 48 56 56 96 (box_1062) (box_1062)

private theorem box_1064 : Fills 6 98 72 142 144 66 143 :=
  @Fills.splitB 6 32 66 72 46 96 48 96 66 47 96 (box_1059) (box_1063)

private theorem box_1065 : Fills 6 146 72 208 212 0 217 :=
  @Fills.splitB 6 48 98 72 66 142 68 144 0 74 143 (box_1046) (box_1064)

private theorem box_1066 : Fills 6 12 6 3 1 14 32 :=
  @Fills.splitB 6 6 6 6 3 0 0 1 14 14 18 (box_575) (box_890)

private theorem box_1067 : Fills 6 6 6 0 0 18 18 :=
  @Fills.splitC 6 6 3 3 0 0 0 0 9 9 18 (box_690) (box_690)

private theorem box_1068 : Fills 6 12 6 0 1 18 35 :=
  @Fills.splitB 6 6 6 6 0 0 0 1 18 18 17 (box_1067) (box_890.swap23)

private theorem box_1069 : Fills 6 12 12 3 2 32 32 :=
  @Fills.splitC 6 12 6 6 3 0 1 1 14 18 32 (box_1066) (box_1068)

private theorem box_1070 : Fills 6 12 6 0 3 17 35 :=
  @Fills.splitB 6 6 6 6 0 0 2 1 17 17 18 (box_851) (box_890)

private theorem box_1071 : Fills 6 12 12 0 4 35 35 :=
  @Fills.splitC 6 12 6 6 0 0 1 3 18 17 35 (box_1068) (box_1070)

private theorem box_1072 : Fills 6 24 12 3 6 32 67 :=
  @Fills.splitB 6 12 12 12 3 0 2 4 32 32 35 (box_1069) (box_1071)

private theorem box_1073 : Fills 6 24 12 6 4 29 64 :=
  @Fills.splitB 6 12 12 12 3 3 2 2 29 32 32 (box_1069) (box_1069)

private theorem box_1074 : Fills 6 24 24 9 10 61 61 :=
  @Fills.splitC 6 24 12 12 3 6 6 4 32 29 61 (box_1072) (box_1073)

private theorem box_1075 : Fills 6 12 6 3 2 14 31 :=
  @Fills.splitB 6 6 6 6 3 0 1 1 14 13 18 (box_853.swap23) (box_890)

private theorem box_1076 : Fills 6 12 6 0 2 18 34 :=
  @Fills.splitB 6 6 6 6 0 0 1 1 18 17 17 (box_890.swap23) (box_890.swap23)

private theorem box_1077 : Fills 6 12 12 3 4 32 31 :=
  @Fills.splitC 6 12 6 6 3 0 2 2 14 18 31 (box_1075) (box_1076)

private theorem box_1078 : Fills 6 24 12 6 6 29 63 :=
  @Fills.splitB 6 12 12 12 3 3 2 4 29 32 31 (box_1069) (box_1077)

private theorem box_1079 : Fills 6 24 24 12 12 58 57 :=
  @Fills.splitC 6 24 12 12 6 6 6 6 29 29 57 (box_1078) (box_1078)

private theorem box_1080 : Fills 6 48 24 21 22 49 118 :=
  @Fills.splitB 6 24 24 24 9 12 10 12 49 61 57 (box_1074) (box_1079)

private theorem box_1081 : Fills 6 12 2 0 0 6 36 :=
  check_sound
    (Der.P 1 6 0 0 18 (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1082 : Fills 6 24 2 0 0 6 72 :=
  @Fills.splitB 6 12 12 2 0 0 0 0 6 36 36 (box_1081) (box_1081)

private theorem box_1083 : Fills 6 6 2 0 0 6 18 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1084 : Fills 6 6 2 1 1 5 12 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1085 : Fills 6 12 2 1 1 5 30 :=
  @Fills.splitB 6 6 6 2 0 1 0 1 5 18 12 (box_1083) (box_1084)

private theorem box_1086 : Fills 6 24 2 1 1 5 66 :=
  @Fills.splitB 6 12 12 2 0 1 0 1 5 36 30 (box_1081) (box_1085)

private theorem box_1087 : Fills 6 48 2 1 1 5 138 :=
  @Fills.splitB 6 24 24 2 0 1 0 1 5 72 66 (box_1082) (box_1086)

private theorem box_1088 : Fills 6 2 11 0 0 33 6 :=
  check_sound
    (Der.P 2 5 0 0 15 (Der.P 0 3 0 10 2 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 2 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 3 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1089 : Fills 6 2 23 0 0 69 6 :=
  @Fills.splitC 6 2 11 12 0 0 0 0 33 36 6 (box_1088) (box_1081.swap23)

private theorem box_1090 : Fills 6 2 23 1 1 63 5 :=
  @Fills.splitC 6 2 11 12 0 1 0 1 33 30 5 (box_1088) (box_1085.swap23)

private theorem box_1091 : Fills 6 2 46 1 1 132 5 :=
  @Fills.splitC 6 2 23 23 0 1 0 1 69 63 5 (box_1089) (box_1090)

private theorem box_1092 : Fills 6 2 22 0 0 66 6 :=
  @Fills.splitC 6 2 11 11 0 0 0 0 33 33 6 (box_1088) (box_1088)

private theorem box_1093 : Fills 6 2 22 1 1 60 5 :=
  @Fills.splitC 6 2 11 11 0 1 0 1 33 27 5 (box_1088) (box_404)

private theorem box_1094 : Fills 6 2 44 1 1 126 5 :=
  @Fills.splitC 6 2 22 22 0 1 0 1 66 60 5 (box_1092) (box_1093)

private theorem box_1095 : Fills 6 7 10 1 1 29 19 :=
  @Fills.splitC 6 7 4 6 1 0 0 1 11 18 19 (box_332.swap23) (box_766)

private theorem box_1096 : Fills 6 14 10 2 2 28 38 :=
  @Fills.splitB 6 7 7 10 1 1 1 1 28 19 19 (box_1095) (box_1095)

private theorem box_1097 : Fills 6 7 5 0 0 15 21 :=
  @Fills.splitB 6 3 4 5 0 0 0 0 15 9 12 (box_712.swap23) (box_702.swap23)

private theorem box_1098 : Fills 6 7 6 2 1 14 19 :=
  @Fills.splitB 6 3 4 6 0 2 1 0 14 9 10 (box_183.swap23) (box_566.swap23)

private theorem box_1099 : Fills 6 7 11 2 1 29 19 :=
  @Fills.splitC 6 7 5 6 0 2 0 1 15 14 19 (box_1097) (box_1098)

private theorem box_1100 : Fills 6 7 6 2 3 14 17 :=
  check_sound
    (Der.P 1 3 0 1 9 (Der.P 2 3 0 0 9 (Der.P 0 3 0 3 6 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 0 5 3 (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 3 1 1 7 (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1101 : Fills 6 7 11 3 4 28 16 :=
  @Fills.splitC 6 7 5 6 1 2 1 3 14 14 16 (box_713.swap23) (box_1100)

private theorem box_1102 : Fills 6 14 11 5 5 26 35 :=
  @Fills.splitB 6 7 7 11 2 3 1 4 26 19 16 (box_1099) (box_1101)

private theorem box_1103 : Fills 6 14 21 7 7 54 33 :=
  @Fills.splitC 6 14 10 11 2 5 2 5 28 26 33 (box_1096) (box_1102)

private theorem box_1104 : Fills 6 14 10 4 3 25 36 :=
  @Fills.splitB 6 6 8 10 2 2 3 0 25 14 22 (box_749.swap23) (box_935.swap23)

private theorem box_1105 : Fills 6 14 21 9 8 51 31 :=
  @Fills.splitC 6 14 10 11 4 5 3 5 25 26 31 (box_1104) (box_1102)

private theorem box_1106 : Fills 6 14 42 16 15 105 24 :=
  @Fills.splitC 6 14 21 21 7 9 7 8 54 51 24 (box_1103) (box_1105)

private theorem box_1107 : Fills 6 7 10 0 0 30 21 :=
  @Fills.splitC 6 7 5 5 0 0 0 0 15 15 21 (box_1097) (box_1097)

private theorem box_1108 : Fills 6 8 10 1 1 29 22 :=
  @Fills.splitC 6 8 4 6 1 0 0 1 11 18 22 (box_953) (box_967)

private theorem box_1109 : Fills 6 15 10 1 1 29 43 :=
  @Fills.splitB 6 7 8 10 0 1 0 1 29 21 22 (box_1107) (box_1108)

private theorem box_1110 : Fills 6 7 10 2 1 26 19 :=
  @Fills.splitC 6 7 5 5 0 2 0 1 15 11 19 (box_1097) (box_818)

private theorem box_1111 : Fills 6 15 10 4 4 24 40 :=
  @Fills.splitB 6 7 8 10 2 2 1 3 24 19 21 (box_1110) (box_955)

private theorem box_1112 : Fills 6 15 20 5 5 53 39 :=
  @Fills.splitC 6 15 10 10 1 4 1 4 29 24 39 (box_1109) (box_1111)

private theorem box_1113 : Fills 6 15 10 5 5 23 38 :=
  @Fills.splitB 6 7 8 10 2 3 1 4 23 19 19 (box_1110) (box_745.swap23)

private theorem box_1114 : Fills 6 15 10 2 2 28 41 :=
  @Fills.splitB 6 7 8 10 1 1 1 1 28 19 22 (box_1095) (box_1108)

private theorem box_1115 : Fills 6 15 20 7 7 51 36 :=
  @Fills.splitC 6 15 10 10 5 2 5 2 23 28 36 (box_1113) (box_1114)

private theorem box_1116 : Fills 6 30 20 12 12 46 75 :=
  @Fills.splitB 6 15 15 20 5 7 5 7 46 39 36 (box_1112) (box_1115)

private theorem box_1117 : Fills 6 14 10 3 2 26 38 :=
  @Fills.splitB 6 6 8 10 1 2 2 0 26 16 22 (box_891.swap23) (box_935.swap23)

private theorem box_1118 : Fills 6 7 6 0 0 18 21 :=
  @Fills.splitB 6 3 4 6 0 0 0 0 18 9 12 (box_690.swap23) (box_728)

private theorem box_1119 : Fills 6 7 12 2 1 32 19 :=
  @Fills.splitC 6 7 6 6 0 2 0 1 18 14 19 (box_1118) (box_1098)

private theorem box_1120 : Fills 6 7 12 2 3 32 18 :=
  @Fills.splitC 6 7 6 6 0 2 1 2 18 14 18 (box_766) (box_582.swap23)

private theorem box_1121 : Fills 6 14 12 4 4 30 37 :=
  @Fills.splitB 6 7 7 12 2 2 1 3 30 19 18 (box_1119) (box_1120)

private theorem box_1122 : Fills 6 14 22 7 6 56 34 :=
  @Fills.splitC 6 14 10 12 3 4 2 4 26 30 34 (box_1117) (box_1121)

private theorem box_1123 : Fills 6 8 11 2 0 30 22 :=
  @Fills.splitC 6 8 5 6 0 2 0 0 15 15 22 (box_703.swap23) (box_700.swap23)

private theorem box_1124 : Fills 6 8 11 3 3 29 19 :=
  @Fills.splitC 6 8 5 6 1 2 1 2 14 15 19 (box_744.swap23) (box_675.swap23)

private theorem box_1125 : Fills 6 16 11 5 3 27 41 :=
  @Fills.splitB 6 8 8 11 2 3 0 3 27 22 19 (box_1123) (box_1124)

private theorem box_1126 : Fills 6 3 6 0 2 16 8 :=
  check_sound
    (Der.P 2 3 0 1 8 (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1127 : Fills 6 8 6 1 4 15 21 :=
  @Fills.splitB 6 3 5 6 0 1 2 2 15 8 13 (box_1126) (box_542)

private theorem box_1128 : Fills 6 8 11 2 5 29 20 :=
  @Fills.splitC 6 8 5 6 1 1 1 4 14 15 20 (box_744.swap23) (box_1127)

private theorem box_1129 : Fills 6 16 11 3 7 28 43 :=
  @Fills.splitB 6 8 8 11 2 1 5 2 28 20 23 (box_1128) (box_1017.swap23)

private theorem box_1130 : Fills 6 16 22 8 10 55 38 :=
  @Fills.splitC 6 16 11 11 5 3 3 7 27 28 38 (box_1125) (box_1129)

private theorem box_1131 : Fills 6 30 22 15 16 48 72 :=
  @Fills.splitB 6 14 16 22 7 8 6 10 48 34 38 (box_1122) (box_1130)

private theorem box_1132 : Fills 6 30 42 27 28 94 60 :=
  @Fills.splitC 6 30 20 22 12 15 12 16 46 48 60 (box_1116) (box_1131)

private theorem box_1133 : Fills 6 44 42 43 43 78 84 :=
  @Fills.splitB 6 14 30 42 16 27 15 28 78 24 60 (box_1106) (box_1132)

private theorem box_1134 : Fills 6 44 44 44 44 83 83 :=
  @Fills.splitC 6 44 2 42 1 43 1 43 5 78 83 (box_1094.swap23) (box_1133)

private theorem box_1135 : Fills 6 46 44 45 45 82 88 :=
  @Fills.splitB 6 2 44 44 1 44 1 44 82 5 83 (box_1094) (box_1134)

private theorem box_1136 : Fills 6 46 46 46 46 87 87 :=
  @Fills.splitC 6 46 2 44 1 45 1 45 5 82 87 (box_1091.swap23) (box_1135)

private theorem box_1137 : Fills 6 48 46 47 47 86 92 :=
  @Fills.splitB 6 2 46 46 1 46 1 46 86 5 87 (box_1091) (box_1136)

private theorem box_1138 : Fills 6 48 48 48 48 91 91 :=
  @Fills.splitC 6 48 2 46 1 47 1 47 5 86 91 (box_1087) (box_1137)

private theorem box_1139 : Fills 6 48 50 49 49 96 90 :=
  @Fills.splitC 6 48 2 48 1 48 1 48 5 91 90 (box_1087) (box_1138)

private theorem box_1140 : Fills 6 48 74 70 71 145 69 :=
  @Fills.splitC 6 48 24 50 21 49 22 49 49 96 69 (box_1080) (box_1139)

private theorem box_1141 : Fills 6 24 24 12 8 58 58 :=
  @Fills.splitC 6 24 12 12 6 6 4 4 29 29 58 (box_1073) (box_1073)

private theorem box_1142 : Fills 6 48 24 24 20 46 115 :=
  @Fills.splitB 6 24 24 24 12 12 8 12 46 58 57 (box_1141) (box_1079)

private theorem box_1143 : Fills 6 48 74 73 69 142 66 :=
  @Fills.splitC 6 48 24 50 24 49 20 49 46 96 66 (box_1142) (box_1139)

private theorem box_1144 : Fills 6 12 18 3 3 50 32 :=
  @Fills.splitC 6 12 8 10 2 1 0 3 22 28 32 (box_1037) (box_1034)

private theorem box_1145 : Fills 6 24 18 6 6 47 64 :=
  @Fills.splitB 6 12 12 18 3 3 3 3 47 32 32 (box_1144) (box_1144)

private theorem box_1146 : Fills 6 24 36 15 14 90 55 :=
  @Fills.splitC 6 24 18 18 9 6 8 6 43 47 55 (box_1041) (box_1145)

private theorem box_1147 : Fills 6 7 9 0 0 27 21 :=
  @Fills.splitC 6 7 4 5 0 0 0 0 12 15 21 (box_715.swap23) (box_1097)

private theorem box_1148 : Fills 6 14 9 3 1 24 37 :=
  @Fills.splitB 6 7 7 9 3 0 1 0 24 16 21 (box_714.swap23) (box_1147)

private theorem box_1149 : Fills 6 14 9 2 4 24 38 :=
  @Fills.splitB 6 7 7 9 1 1 2 2 24 19 19 (box_821) (box_821)

private theorem box_1150 : Fills 6 14 18 5 5 48 35 :=
  @Fills.splitC 6 14 9 9 3 2 1 4 24 24 35 (box_1148) (box_1149)

private theorem box_1151 : Fills 6 26 18 8 8 45 67 :=
  @Fills.splitB 6 12 14 18 3 5 3 5 45 32 35 (box_1144) (box_1150)

private theorem box_1152 : Fills 6 6 9 0 0 27 18 :=
  @Fills.splitC 6 6 4 5 0 0 0 0 12 15 18 (box_728.swap23) (box_936.swap23)

private theorem box_1153 : Fills 6 7 9 0 3 27 19 :=
  @Fills.splitC 6 7 3 6 0 0 1 2 9 18 19 (box_798) (box_769)

private theorem box_1154 : Fills 6 13 9 0 3 27 37 :=
  @Fills.splitB 6 6 7 9 0 0 0 3 27 18 19 (box_1152) (box_1153)

private theorem box_1155 : Fills 6 13 9 5 4 20 32 :=
  @Fills.splitB 6 6 7 9 3 2 3 1 20 13 19 (box_810) (box_819)

private theorem box_1156 : Fills 6 13 18 5 7 47 32 :=
  @Fills.splitC 6 13 9 9 0 5 3 4 27 20 32 (box_1154) (box_1155)

private theorem box_1157 : Fills 6 13 9 1 3 25 37 :=
  @Fills.splitB 6 6 7 9 0 1 1 2 25 18 19 (box_922.swap23) (box_821)

private theorem box_1158 : Fills 6 7 9 4 0 22 16 :=
  @Fills.splitC 6 7 4 5 1 3 0 0 11 11 16 (box_332.swap23) (box_764)

private theorem box_1159 : Fills 6 13 9 4 1 22 34 :=
  @Fills.splitB 6 6 7 9 0 4 1 0 22 18 16 (box_922.swap23) (box_1158)

private theorem box_1160 : Fills 6 13 18 5 4 47 33 :=
  @Fills.splitC 6 13 9 9 1 4 3 1 25 22 33 (box_1157) (box_1159)

private theorem box_1161 : Fills 6 26 18 10 11 42 65 :=
  @Fills.splitB 6 13 13 18 5 5 7 4 42 32 33 (box_1156) (box_1160)

private theorem box_1162 : Fills 6 26 36 18 19 87 57 :=
  @Fills.splitC 6 26 18 18 8 10 8 11 45 42 57 (box_1151) (box_1161)

private theorem box_1163 : Fills 6 50 36 33 33 72 112 :=
  @Fills.splitB 6 24 26 36 15 18 14 19 72 55 57 (box_1146) (box_1162)

private theorem box_1164 : Fills 6 6 9 3 2 23 13 :=
  @Fills.splitC 6 6 4 5 2 1 1 1 9 14 13 (box_284) (box_557.swap23)

private theorem box_1165 : Fills 6 12 9 3 3 23 31 :=
  @Fills.splitB 6 6 6 9 3 0 2 1 23 13 18 (box_1164) (box_922.swap23)

private theorem box_1166 : Fills 6 12 18 6 6 46 28 :=
  @Fills.splitC 6 12 9 9 3 3 3 3 23 23 28 (box_1165) (box_1165)

private theorem box_1167 : Fills 6 25 18 11 10 41 61 :=
  @Fills.splitB 6 12 13 18 6 5 6 4 41 28 33 (box_1166) (box_1160)

private theorem box_1168 : Fills 6 6 10 0 0 30 18 :=
  @Fills.splitC 6 6 5 5 0 0 0 0 15 15 18 (box_936.swap23) (box_936.swap23)

private theorem box_1169 : Fills 6 6 10 1 1 29 16 :=
  @Fills.splitC 6 6 4 6 1 0 0 1 11 18 16 (box_574) (box_890.swap23)

private theorem box_1170 : Fills 6 12 10 1 1 29 34 :=
  @Fills.splitB 6 6 6 10 0 1 0 1 29 18 16 (box_1168) (box_1169)

private theorem box_1171 : Fills 6 12 20 5 4 53 30 :=
  @Fills.splitC 6 12 10 10 1 4 1 3 29 24 30 (box_1170) (box_1039)

private theorem box_1172 : Fills 6 13 10 2 2 28 35 :=
  @Fills.splitB 6 6 7 10 1 1 1 1 28 16 19 (box_1169) (box_1095)

private theorem box_1173 : Fills 6 7 10 3 2 25 17 :=
  @Fills.splitC 6 7 4 6 1 2 0 2 11 14 17 (box_332.swap23) (box_582.swap23)

private theorem box_1174 : Fills 6 13 10 4 5 24 33 :=
  @Fills.splitB 6 6 7 10 1 3 3 2 24 16 17 (box_982) (box_1173)

private theorem box_1175 : Fills 6 13 20 6 7 52 31 :=
  @Fills.splitC 6 13 10 10 2 4 2 5 28 24 31 (box_1172) (box_1174)

private theorem box_1176 : Fills 6 25 20 11 11 47 61 :=
  @Fills.splitB 6 12 13 20 5 6 4 7 47 30 31 (box_1171) (box_1175)

private theorem box_1177 : Fills 6 25 38 22 21 88 50 :=
  @Fills.splitC 6 25 18 20 11 11 10 11 41 47 50 (box_1167) (box_1176)

private theorem box_1178 : Fills 6 11 9 0 0 27 33 :=
  @Fills.splitB 6 5 6 9 0 0 0 0 27 15 18 (box_911.swap23) (box_1152)

private theorem box_1179 : Fills 6 6 10 0 2 28 18 :=
  @Fills.splitC 6 6 5 5 0 0 1 1 14 14 18 (box_722.swap23) (box_722.swap23)

private theorem box_1180 : Fills 6 11 10 1 3 27 32 :=
  @Fills.splitB 6 5 6 10 1 0 1 2 27 14 18 (box_880.swap23) (box_1179)

private theorem box_1181 : Fills 6 11 19 1 3 54 32 :=
  @Fills.splitC 6 11 9 10 0 1 0 3 27 27 32 (box_1178) (box_1180)

private theorem box_1182 : Fills 6 7 5 0 4 13 19 :=
  @Fills.splitB 6 3 4 5 0 0 1 3 13 9 10 (box_961) (box_602)

private theorem box_1183 : Fills 6 7 10 1 5 27 18 :=
  @Fills.splitC 6 7 5 5 1 0 1 4 14 13 18 (box_713.swap23) (box_1182)

private theorem box_1184 : Fills 6 14 10 3 6 25 37 :=
  @Fills.splitB 6 7 7 10 2 1 1 5 25 19 18 (box_1110) (box_1183)

private theorem box_1185 : Fills 6 14 19 6 7 49 34 :=
  @Fills.splitC 6 14 9 10 3 3 1 6 24 25 34 (box_1148) (box_1184)

private theorem box_1186 : Fills 6 25 19 7 10 48 66 :=
  @Fills.splitB 6 11 14 19 1 6 3 7 48 32 34 (box_1181) (box_1185)

private theorem box_1187 : Fills 6 12 9 0 0 27 36 :=
  @Fills.splitB 6 6 6 9 0 0 0 0 27 18 18 (box_1152) (box_1152)

private theorem box_1188 : Fills 6 12 10 3 2 25 33 :=
  @Fills.splitB 6 6 6 10 3 0 0 2 25 15 18 (box_1038) (box_1179)

private theorem box_1189 : Fills 6 12 19 3 2 52 33 :=
  @Fills.splitC 6 12 9 10 0 3 0 2 27 25 33 (box_1187) (box_1188)

private theorem box_1190 : Fills 6 13 9 3 1 24 34 :=
  @Fills.splitB 6 6 7 9 0 3 0 1 24 18 16 (box_1152) (box_714.swap23)

private theorem box_1191 : Fills 6 13 19 7 6 48 30 :=
  @Fills.splitC 6 13 9 10 3 4 1 5 24 24 30 (box_1190) (box_1174)

private theorem box_1192 : Fills 6 25 19 10 8 45 63 :=
  @Fills.splitB 6 12 13 19 3 7 2 6 45 33 30 (box_1189) (box_1191)

private theorem box_1193 : Fills 6 25 38 17 18 93 56 :=
  @Fills.splitC 6 25 19 19 7 10 10 8 48 45 56 (box_1186) (box_1192)

private theorem box_1194 : Fills 6 50 38 39 39 71 106 :=
  @Fills.splitB 6 25 25 38 22 17 21 18 71 50 56 (box_1177) (box_1193)

private theorem box_1195 : Fills 6 50 74 72 72 143 73 :=
  @Fills.splitC 6 50 36 38 33 39 33 39 72 71 73 (box_1163) (box_1194)

private theorem box_1196 : Fills 6 98 74 145 141 70 139 :=
  @Fills.splitB 6 48 50 74 73 72 69 72 70 66 73 (box_1143) (box_1195)

private theorem box_1197 : Fills 6 146 74 215 212 0 208 :=
  @Fills.splitB 6 48 98 74 70 145 71 141 0 69 139 (box_1140) (box_1196)

private theorem box_1198 : Fills 12 146 146 847 0 0 0 :=
  (@Fills.diag 6 6 146 72 74 212 210 148 215 60 2 (box_948) (box_1032) (box_1065) (box_1197))


theorem finiteWitnesses : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro m hm
  change m ∈ ([13, 14, 15, 17, 18, 20, 21, 25, 26, 33, 34, 45, 46, 70, 71, 145, 146] : List ℕ) at hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fills_iff_spans.mp (box_25)
  · exact fills_iff_spans.mp (box_41)
  · exact fills_iff_spans.mp (box_73)
  · exact fills_iff_spans.mp (box_108)
  · exact fills_iff_spans.mp (box_147)
  · exact fills_iff_spans.mp (box_152)
  · exact fills_iff_spans.mp (box_177)
  · exact fills_iff_spans.mp (box_220)
  · exact fills_iff_spans.mp (box_322)
  · exact fills_iff_spans.mp (box_454)
  · exact fills_iff_spans.mp (box_527)
  · exact fills_iff_spans.mp (box_553)
  · exact fills_iff_spans.mp (box_649)
  · exact fills_iff_spans.mp (box_665)
  · exact fills_iff_spans.mp (box_875)
  · exact fills_iff_spans.mp (box_905)
  · exact fills_iff_spans.mp (box_1198)

end OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2.finiteWitnesses
