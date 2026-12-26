import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3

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






-- Preorder data uses a fixed base per chunk. Each split records its axis, cut, and point counts.
private def decodeTree (base : ℕ) : ℕ → ℕ → Der × ℕ
  | 0, data => (Der.U, data)
  | fuel + 1, data =>
      let tag := data % base
      let rest := data / base
      if tag = 0 then (Der.U, rest)
      else if tag = 1 then (Der.W, rest)
      else
        let left := decodeTree base fuel (rest / base ^ 4)
        let right := decodeTree base fuel left.2
        (Der.P (tag - 2) (rest % base) (rest / base % base)
          (rest / base ^ 2 % base) (rest / base ^ 3 % base) left.1 right.1, right.2)

private theorem box_1 : Fills 7 7 3 2 3 6 18 :=
  check_sound (decodeTree 16 63 1284604853822222673408991592254166378734154519932556992264471036932242601806329572004998122081469960435443804511142263744396928793709133943509874898203461842005733478012430709606843022100483522754981971628339).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2 : Fills 7 3 4 2 1 7 8 :=
  check_sound (decodeTree 8 63 260107844186873940882470732276899804791516201761293747078901342695642241928860261700755994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_3 : Fills 7 4 4 3 3 6 7 :=
  check_sound (decodeTree 8 63 5800427772572382863902067160880486687860357396961836709019495940745073092113909476713514013124096934143206783646049959943101125113434).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_4 : Fills 7 7 4 5 4 4 15 :=
  @Fills.splitB 7 3 4 4 2 3 1 3 4 8 7 (box_2) (box_3)

private theorem box_5 : Fills 7 7 7 7 7 10 13 :=
  @Fills.splitC 7 7 3 4 2 5 3 4 6 4 13 (box_1) (box_4)

private theorem box_6 : Fills 7 7 3 4 3 3 15 :=
  check_sound (decodeTree 8 63 820748285756469103968270759507444395213794204608200731907405831742971383220841297157735548114740355458248472572189600577568658125039281868473354765467).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_7 : Fills 7 3 4 1 2 10 7 :=
  check_sound (decodeTree 8 63 2043011646719201231508639484408453741429920511793677051970233983198459288595723846966458906).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_8 : Fills 7 4 4 2 2 9 9 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501389028154011548823796057999855654590558869492332531579783449907966611315067569544595921139581840020837390362).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_9 : Fills 7 7 4 3 4 8 16 :=
  @Fills.splitB 7 3 4 4 1 2 2 2 8 7 9 (box_7) (box_8)

private theorem box_10 : Fills 7 7 7 7 7 11 12 :=
  @Fills.splitC 7 7 3 4 4 3 3 4 3 8 12 (box_6) (box_9)

private theorem box_11 : Fills 14 7 7 14 0 21 25 :=
  @Fills.splitA 7 7 7 7 7 7 0 10 11 13 12 (box_5) (box_10)

private theorem box_12 : Fills 7 4 3 2 4 2 8 :=
  check_sound (decodeTree 8 63 68316081506454183532144164533384101796724538888073499807029138695365626192497954301759455572570).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_13 : Fills 7 4 4 2 2 10 8 :=
  check_sound (decodeTree 8 63 398605152357339491711725087051751193682518399567821347485886365505650320412609617617028669382625855283183524336429903649836338676026435261061146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_14 : Fills 7 4 7 4 6 12 6 :=
  @Fills.splitC 7 4 3 4 2 2 4 2 2 10 6 (box_12) (box_13)

private theorem box_15 : Fills 7 4 4 2 6 4 7 :=
  check_sound (decodeTree 8 63 398602361376136182040520480403425534390349353581617192678726970448028162060373322094511382101695690687556130077759067749580167863493415391609882).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_16 : Fills 7 4 7 4 7 12 5 :=
  @Fills.splitC 7 4 3 4 2 2 1 6 8 4 5 (box_2.swap23) (box_15)

private theorem box_17 : Fills 7 8 7 8 13 8 11 :=
  @Fills.splitB 7 4 4 7 4 4 6 7 8 6 5 (box_14) (box_16)

private theorem box_18 : Fills 7 5 3 4 0 7 6 :=
  check_sound (decodeTree 8 63 19267448034902906706799984631964388458781092634933658668878394245373490278117788748714207258772481610577020044890).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_19 : Fills 7 5 4 5 5 3 5 :=
  check_sound (decodeTree 8 63 6252644369384500830600260422163490597062716370219986174565196726061803986853962870736692066973146896941772835061704462253040961284179973414437018).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_20 : Fills 7 5 7 9 5 10 1 :=
  @Fills.splitC 7 5 3 4 4 5 0 5 7 3 1 (box_18) (box_19)

private theorem box_21 : Fills 7 8 7 13 8 6 4 :=
  @Fills.splitB 7 3 5 7 4 9 3 5 6 3 1 (box_6.swap23) (box_20)

private theorem box_22 : Fills 14 8 7 21 0 14 15 :=
  @Fills.splitA 7 7 8 7 8 13 0 8 6 11 4 (box_17) (box_21)

private theorem box_23 : Fills 14 15 7 35 0 0 40 :=
  @Fills.splitB 14 7 8 7 14 21 0 0 0 25 15 (box_11) (box_22)

private theorem box_24 : Fills 7 7 2 4 2 0 14 :=
  check_sound (decodeTree 16 63 3615826237017679771141986809318487327113070455307589095481507877219503250997278708032532661575715276062849581813443198787703193950216845823318161755621902374142515).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_25 : Fills 7 3 6 2 2 14 7 :=
  check_sound (decodeTree 8 63 3130906238534252542039993232382347835193609907066062486039850632412361215020036984367762108130816873088741081127220864917914158591282267797998618).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_26 : Fills 3 4 6 1 7 7 2 :=
  check_sound (decodeTree 8 63 210113441716554238183765109114952846678310288691106598135390748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_27 : Fills 4 4 6 2 6 6 4 :=
  check_sound (decodeTree 8 63 17908183640268541578365816917273969476472704491540409016927904363781293987029816245783204487154480732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_28 : Fills 7 4 6 3 5 13 6 :=
  @Fills.splitA 3 4 4 6 1 2 5 7 6 2 4 (box_26) (box_27)

private theorem box_29 : Fills 7 7 6 5 7 11 13 :=
  @Fills.splitB 7 3 4 6 2 3 2 5 11 7 6 (box_25) (box_28)

private theorem box_30 : Fills 7 7 8 9 9 11 9 :=
  @Fills.splitC 7 7 2 6 4 5 2 7 0 11 9 (box_24) (box_29)

private theorem box_31 : Fills 14 7 8 18 0 22 18 :=
  @Fills.splitA 7 7 7 8 9 9 0 11 11 9 9 (box_30) (box_30)

private theorem box_32 : Fills 7 8 4 5 5 5 16 :=
  @Fills.splitB 7 4 4 4 2 3 2 3 5 10 6 (box_13.swap23) (box_3.swap23)

private theorem box_33 : Fills 7 4 4 2 2 6 12 :=
  check_sound (decodeTree 8 63 1230636900329397590321214246215696986128571526789923497140321491092588269082997876086179973692551343039262123546).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_34 : Fills 7 4 4 2 6 6 5 :=
  check_sound (decodeTree 8 63 5800446715213800544574582643861544841368029648578119338001659477377491589370200042525395747474255419260761702314620704807106424485402).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_35 : Fills 7 8 4 4 8 4 17 :=
  @Fills.splitB 7 4 4 4 2 2 2 6 4 12 5 (box_33) (box_34)

private theorem box_36 : Fills 7 8 8 9 13 9 12 :=
  @Fills.splitC 7 8 4 4 5 4 5 8 5 4 12 (box_32) (box_35)

private theorem box_37 : Fills 7 4 4 4 0 8 7 :=
  check_sound (decodeTree 8 63 5800446715213800820465583139954447708282214502273546878074674166501129956433862275336354648652765219460492789023514114399579153249946).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_38 : Fills 7 4 4 3 3 9 4 :=
  check_sound (decodeTree 8 63 5800446715213800544574582643861544841368045944873822106265129727560517360956678287471963304604676888663077510254765161362687886239834).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_39 : Fills 7 8 4 7 3 5 11 :=
  @Fills.splitB 7 4 4 4 4 3 0 3 5 7 4 (box_37) (box_38)

private theorem box_40 : Fills 7 8 4 6 6 4 12 :=
  @Fills.splitB 7 4 4 4 3 3 3 3 4 6 6 (box_3.swap23) (box_3.swap23)

private theorem box_41 : Fills 7 8 8 13 9 9 5 :=
  @Fills.splitC 7 8 4 4 7 6 3 6 5 4 5 (box_39) (box_40)

private theorem box_42 : Fills 14 8 8 22 0 18 17 :=
  @Fills.splitA 7 7 8 8 9 13 0 9 9 12 5 (box_36) (box_41)

private theorem box_43 : Fills 14 15 8 40 0 0 35 :=
  @Fills.splitB 14 7 8 8 18 22 0 0 0 18 17 (box_31) (box_42)

private theorem box_44 : Fills 14 15 15 75 0 0 0 :=
  @Fills.splitC 14 15 7 8 35 40 0 0 0 0 0 (box_23) (box_43)

private theorem box_45 : Fills 7 8 8 10 10 10 11 :=
  @Fills.splitC 7 8 4 4 5 5 5 5 5 5 11 (box_32) (box_32)

private theorem box_46 : Fills 14 8 8 20 0 21 21 :=
  @Fills.splitA 7 7 8 8 10 10 0 10 11 11 10 (box_45) (box_45.swap23)

private theorem box_47 : Fills 7 4 4 2 3 8 9 :=
  check_sound (decodeTree 8 63 3130895790273202595497884574307432603364736111164667982299414123574249432792361186687165837475232949884247130450813823210805384217914921863235162).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_48 : Fills 7 4 4 3 3 7 7 :=
  check_sound (decodeTree 8 63 45560530128906285906820042499856682892492042609434074865436921099879565325854556499479210257819771796326274592197021139176429336540762).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_49 : Fills 7 8 4 5 6 5 16 :=
  @Fills.splitB 7 4 4 4 2 3 3 3 5 9 7 (box_47) (box_48)

private theorem box_50 : Fills 7 8 8 10 11 10 11 :=
  @Fills.splitC 7 8 4 4 5 5 6 5 5 5 11 (box_49) (box_32)

private theorem box_51 : Fills 7 4 4 3 2 7 8 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501389029273883919912698163278572626347200158277238075068022575239121535825663557448373173305640991974983616090).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_52 : Fills 7 8 4 6 5 4 14 :=
  @Fills.splitB 7 4 4 4 3 3 2 3 4 8 6 (box_51) (box_3.swap23)

private theorem box_53 : Fills 7 4 4 3 3 8 6 :=
  check_sound (decodeTree 8 63 45560532847251061568344105421648945985434363959052655903122069034892401199594600997414565482903943541185639391582662985137986845947482).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_54 : Fills 7 8 4 5 5 6 15 :=
  @Fills.splitB 7 4 4 4 2 3 2 3 6 9 6 (box_8) (box_53)

private theorem box_55 : Fills 7 8 8 11 10 10 9 :=
  @Fills.splitC 7 8 4 4 6 5 5 5 4 6 9 (box_52) (box_54)

private theorem box_56 : Fills 14 8 8 21 0 20 20 :=
  @Fills.splitA 7 7 8 8 10 11 0 10 10 11 9 (box_50) (box_55)

private theorem box_57 : Fills 14 16 8 41 0 0 41 :=
  @Fills.splitB 14 8 8 8 20 21 0 0 0 21 20 (box_46) (box_56)

private theorem box_58 : Fills 14 16 16 82 0 0 0 :=
  @Fills.splitC 14 16 8 8 41 41 0 0 0 0 0 (box_57) (box_57)

private theorem box_59 : Fills 7 8 4 4 4 8 16 :=
  @Fills.splitB 7 4 4 4 2 2 2 2 8 8 8 (box_13) (box_13)

private theorem box_60 : Fills 7 4 4 2 5 6 7 :=
  check_sound (decodeTree 8 63 398602361376136182040520480403425534390349355494335177450404028202605672161516191779251207082019197182768248007514758580447377667889685483636250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_61 : Fills 7 4 4 3 3 5 8 :=
  check_sound (decodeTree 8 63 398602361376136163092003158444436174222777523757164454805296052670477484860141387347075163301013244017609817530819717517901280266609521630790746).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_62 : Fills 7 8 4 5 8 3 15 :=
  @Fills.splitB 7 4 4 4 2 3 5 3 3 7 8 (box_60) (box_61)

private theorem box_63 : Fills 7 8 8 9 12 11 11 :=
  @Fills.splitC 7 8 4 4 4 5 4 8 8 3 11 (box_59) (box_62)

private theorem box_64 : Fills 7 5 4 6 1 5 6 :=
  check_sound (decodeTree 8 63 27391837132395344210271280639172780130776608405527465917775968752555020853660358392699739724120326882095732198928372993440635371614561705450482176268805338).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_65 : Fills 7 5 4 1 6 8 11 :=
  check_sound (decodeTree 8 63 398614111365592330335773215744642274337616772211793545996634845590569704413708877854135888049113744338530259954726069475139086955502135532971546).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_66 : Fills 7 5 8 7 7 13 5 :=
  @Fills.splitC 7 5 4 4 6 1 1 6 5 8 5 (box_64) (box_65)

private theorem box_67 : Fills 7 9 8 11 11 9 13 :=
  @Fills.splitB 7 4 5 8 4 7 4 7 9 8 5 (box_59.swap23) (box_66)

private theorem box_68 : Fills 7 17 8 20 23 0 24 :=
  @Fills.splitB 7 8 9 8 9 11 12 11 0 11 13 (box_63) (box_67)

private theorem box_69 : Fills 7 4 4 2 2 11 7 :=
  check_sound (decodeTree 8 63 398605152357339491711725087051751193682518399567821347485886365505650320412609617617029355940627979086363486577662597445428374501036972202150426).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_70 : Fills 7 5 4 3 0 10 12 :=
  check_sound (decodeTree 8 63 27392553152287695390168408209597476721635378901470153301744059476702886366636355327626550437433403242703772729049233180230261200822744987816698717154207834).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_71 : Fills 7 9 4 5 2 8 19 :=
  @Fills.splitB 7 4 5 4 2 3 2 0 8 7 12 (box_69) (box_70)

private theorem box_72 : Fills 7 4 5 4 3 7 7 :=
  check_sound (decodeTree 8 63 27444211573718999756198935623850863259940267029555116301309036306547053200877786907621036863787308975370756759655661463234359392189748846782921978749273690).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_73 : Fills 7 5 5 4 5 7 9 :=
  check_sound (decodeTree 8 63 27392553153027546807398314190444981065841007762546770329860853373755103624082064808783084719473178562690477846740858181711145532353538227212826831565248090).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_74 : Fills 7 9 5 8 8 3 16 :=
  @Fills.splitB 7 4 5 5 4 4 3 5 3 7 9 (box_72) (box_73)

private theorem box_75 : Fills 7 9 9 13 10 11 11 :=
  @Fills.splitC 7 9 4 5 5 8 2 8 8 3 11 (box_71) (box_74)

private theorem box_76 : Fills 7 17 9 24 21 0 20 :=
  @Fills.splitB 7 8 9 9 11 13 11 10 0 9 11 (box_67.swap23) (box_75)

private theorem box_77 : Fills 7 17 17 44 44 0 0 :=
  @Fills.splitC 7 17 8 9 20 24 23 21 0 0 0 (box_68) (box_76)

private theorem box_78 : Fills 14 17 17 88 0 0 0 :=
  @Fills.splitA 7 7 17 17 44 44 0 0 0 0 0 (box_77) (box_77)

private theorem box_79 : Fills 3 5 4 2 4 4 2 :=
  check_sound (decodeTree 8 63 210113441719548876448329839833112933100472118633239114353873491).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_80 : Fills 4 5 4 2 4 2 8 :=
  check_sound (decodeTree 8 63 17874474947451059753861343930051891329664383617977112686725209938999188573865595976354590595893314579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_81 : Fills 7 5 4 4 2 6 10 :=
  @Fills.splitA 3 4 5 4 2 2 2 4 2 2 8 (box_79) (box_80)

private theorem box_82 : Fills 3 5 4 1 5 3 5 :=
  check_sound (decodeTree 8 63 210113443246806395447592763279065674450604902621137248845447187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_83 : Fills 4 5 4 2 4 4 6 :=
  check_sound (decodeTree 8 63 140394691328097199753160501231817771605925581984534803804762807701992241442933075020122101009858831443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_84 : Fills 7 5 4 3 3 7 11 :=
  @Fills.splitA 3 4 5 4 1 2 3 3 4 5 6 (box_82) (box_83)

private theorem box_85 : Fills 7 5 8 7 5 13 7 :=
  @Fills.splitC 7 5 4 4 4 3 2 3 6 7 7 (box_81) (box_84)

private theorem box_86 : Fills 7 9 8 11 9 9 15 :=
  @Fills.splitB 7 4 5 8 4 7 4 5 9 8 7 (box_59.swap23) (box_85)

private theorem box_87 : Fills 7 4 8 4 4 18 7 :=
  @Fills.splitC 7 4 4 4 2 2 2 2 9 9 7 (box_8) (box_8)

private theorem box_88 : Fills 7 5 3 2 2 7 10 :=
  check_sound (decodeTree 8 63 2385337126943394637433332998529364399921212362773909017384853045613334297946801044492307775405985021045622362).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_89 : Fills 3 5 5 2 6 4 3 :=
  check_sound (decodeTree 8 63 29715159312236520773658295759193321343665680608957600842924151742676771472512596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_90 : Fills 4 5 5 1 7 6 6 :=
  check_sound (decodeTree 8 63 625301815805449243835323645566481701252946293627003605453334916789992659720691780560125929504650580009601003530260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_91 : Fills 7 5 5 3 5 10 9 :=
  @Fills.splitA 3 4 5 5 2 1 5 4 6 3 6 (box_89) (box_90)

private theorem box_92 : Fills 7 5 8 5 7 17 7 :=
  @Fills.splitC 7 5 3 5 2 3 2 5 7 10 7 (box_88) (box_91)

private theorem box_93 : Fills 7 9 8 9 11 13 14 :=
  @Fills.splitB 7 4 5 8 4 5 4 7 13 7 7 (box_87) (box_92)

private theorem box_94 : Fills 14 9 8 20 0 22 29 :=
  @Fills.splitA 7 7 9 8 11 9 0 9 13 15 14 (box_86) (box_93)

private theorem box_95 : Fills 7 5 4 3 2 9 10 :=
  check_sound (decodeTree 8 63 398614111365592330335773215153536276445521788095400226092755221467367693382751022316601837187301557257140014569882655254495657740808694564251226).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_96 : Fills 7 5 4 3 4 6 10 :=
  check_sound (decodeTree 8 63 27391747625620910852632047779653362251141814791077648999772659992248784338582680396548719459086309356508413821848800637178560306534042691713441168691411034).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_97 : Fills 7 5 8 6 6 15 7 :=
  @Fills.splitC 7 5 4 4 3 3 2 4 9 6 7 (box_95) (box_96)

private theorem box_98 : Fills 7 9 8 11 11 10 12 :=
  @Fills.splitB 7 4 5 8 5 6 5 6 10 5 7 (box_32.swap23) (box_97)

private theorem box_99 : Fills 14 9 8 22 0 20 24 :=
  @Fills.splitA 7 7 9 8 11 11 0 10 10 12 12 (box_98) (box_98)

private theorem box_100 : Fills 14 18 8 42 0 0 53 :=
  @Fills.splitB 14 9 9 8 20 22 0 0 0 29 24 (box_94) (box_99)

private theorem box_101 : Fills 3 5 5 1 5 5 5 :=
  check_sound (decodeTree 8 63 801519171758684801560791127616289788087057773333546906132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_102 : Fills 4 5 5 2 4 6 6 :=
  check_sound (decodeTree 8 63 4694645373894269890113978154734578017663822167375855485983952209358825219602877329071402348662300479166036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_103 : Fills 7 5 5 3 3 11 11 :=
  @Fills.splitA 3 4 5 5 1 2 3 5 6 5 6 (box_101) (box_102)

private theorem box_104 : Fills 7 9 5 6 6 8 18 :=
  @Fills.splitB 7 4 5 5 3 3 3 3 8 7 11 (box_84.swap23) (box_103)

private theorem box_105 : Fills 3 4 5 1 5 4 4 :=
  check_sound (decodeTree 8 63 55185290368798994100964949909362699412580017522144762385188734477332).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_106 : Fills 7 4 5 3 3 10 8 :=
  @Fills.splitA 3 4 4 5 1 2 3 4 6 4 4 (box_105) (box_83.swap23)

private theorem box_107 : Fills 4 5 5 2 6 5 6 :=
  check_sound (decodeTree 8 63 84571527233660029248404031561137399919009741411037072796941782021887708550596155289572142518898719943507870756595214951508).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_108 : Fills 7 5 5 4 4 9 9 :=
  @Fills.splitA 3 4 5 5 2 2 4 4 5 3 6 (box_89) (box_107)

private theorem box_109 : Fills 7 9 5 7 7 6 17 :=
  @Fills.splitB 7 4 5 5 3 4 3 4 6 8 9 (box_106) (box_108)

private theorem box_110 : Fills 7 9 10 13 13 14 11 :=
  @Fills.splitC 7 9 5 5 6 7 6 7 8 6 11 (box_104) (box_109)

private theorem box_111 : Fills 7 4 5 2 0 13 12 :=
  check_sound (decodeTree 8 63 45560682213422970752618221780539502713201136468173104159172950599428958211733798046457294363766474659439690115966679377580966313356314).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_112 : Fills 7 5 5 3 5 12 7 :=
  check_sound (decodeTree 8 63 958268652447835861806080096901181523650364337471100358421875430370765334339188433985908186280597551289009442273170847307798145124919246821385154398188270897257266162330).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_113 : Fills 7 9 5 5 5 10 19 :=
  @Fills.splitB 7 4 5 5 2 3 0 5 10 12 7 (box_111) (box_112)

private theorem box_114 : Fills 7 9 10 13 13 13 11 :=
  @Fills.splitC 7 9 5 5 5 8 5 8 10 3 11 (box_113) (box_74)

private theorem box_115 : Fills 14 9 10 26 0 27 22 :=
  @Fills.splitA 7 7 9 10 13 13 0 14 13 11 11 (box_110) (box_114)

private theorem box_116 : Fills 3 5 5 3 4 4 2 :=
  check_sound (decodeTree 8 63 27662067011534939520521172251642977913896564043286130991843625178601044).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_117 : Fills 4 5 5 1 6 6 7 :=
  check_sound (decodeTree 8 63 17908717491631157221087611503930057111788821140890783673763334189693521315368675159547016442962100756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_118 : Fills 7 5 5 4 3 10 9 :=
  @Fills.splitA 3 4 5 5 3 1 3 4 6 2 7 (box_116) (box_117)

private theorem box_119 : Fills 7 9 5 7 6 7 16 :=
  @Fills.splitB 7 4 5 5 3 4 3 3 7 7 9 (box_84.swap23) (box_118)

private theorem box_120 : Fills 7 9 5 7 7 6 16 :=
  @Fills.splitB 7 4 5 5 3 4 2 5 6 9 7 (box_95.swap23) (box_73.swap23)

private theorem box_121 : Fills 7 9 10 14 13 13 9 :=
  @Fills.splitC 7 9 5 5 7 7 6 7 7 6 9 (box_119) (box_120)

private theorem box_122 : Fills 7 9 5 6 7 7 18 :=
  @Fills.splitB 7 4 5 5 3 3 2 5 7 9 9 (box_95.swap23) (box_91)

private theorem box_123 : Fills 7 9 10 13 14 13 11 :=
  @Fills.splitC 7 9 5 5 6 7 7 7 7 6 11 (box_122) (box_109)

private theorem box_124 : Fills 14 9 10 27 0 26 20 :=
  @Fills.splitA 7 7 9 10 14 13 0 13 13 9 11 (box_121) (box_123)

private theorem box_125 : Fills 14 18 10 53 0 0 42 :=
  @Fills.splitB 14 9 9 10 26 27 0 0 0 22 20 (box_115) (box_124)

private theorem box_126 : Fills 14 18 18 95 0 0 0 :=
  @Fills.splitC 14 18 8 10 42 53 0 0 0 0 0 (box_100) (box_125)

private theorem box_127 : Fills 7 5 5 4 0 11 12 :=
  check_sound (decodeTree 8 63 200190533243017140268696676985248119247234565244485192262651440554481449833082287574408685859022569889550791694556860986007453186146786719094696538).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_128 : Fills 7 10 5 7 5 8 19 :=
  @Fills.splitB 7 5 5 5 4 3 0 5 8 12 7 (box_127) (box_112)

private theorem box_129 : Fills 7 10 5 7 8 6 19 :=
  @Fills.splitB 7 5 5 5 4 3 3 5 6 10 9 (box_118.swap23) (box_91)

private theorem box_130 : Fills 7 10 10 14 13 14 12 :=
  @Fills.splitC 7 10 5 5 7 7 5 8 8 6 12 (box_128) (box_129)

private theorem box_131 : Fills 7 10 5 6 6 8 22 :=
  @Fills.splitB 7 5 5 5 3 3 3 3 8 11 11 (box_103) (box_103)

private theorem box_132 : Fills 7 5 5 4 3 8 11 :=
  check_sound (decodeTree 8 63 215153520475589440465534837175852012159671506198790199649421504881382378354580529659171695765722199165282577445951099180015974772913023835877113988708447962).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_133 : Fills 7 10 5 7 8 5 21 :=
  @Fills.splitB 7 5 5 5 4 3 3 5 5 11 10 (box_132) (box_91.swap23)

private theorem box_134 : Fills 7 10 10 13 14 13 15 :=
  @Fills.splitC 7 10 5 5 6 7 6 8 8 5 15 (box_131) (box_133)

private theorem box_135 : Fills 14 10 10 27 0 27 27 :=
  @Fills.splitA 7 7 10 10 14 13 0 14 13 12 15 (box_130) (box_134)

private theorem box_136 : Fills 14 20 10 54 0 0 54 :=
  @Fills.splitB 14 10 10 10 27 27 0 0 0 27 27 (box_135) (box_135)

private theorem box_137 : Fills 14 20 20 108 0 0 0 :=
  @Fills.splitC 14 20 10 10 54 54 0 0 0 0 0 (box_136) (box_136)

private theorem box_138 : Fills 3 5 5 1 5 4 6 :=
  check_sound (decodeTree 8 63 55079978077128928427534329090842910538026918173428377826460229542932).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_139 : Fills 7 5 5 3 3 10 12 :=
  @Fills.splitA 3 4 5 5 1 2 3 4 6 6 6 (box_138) (box_102)

private theorem box_140 : Fills 7 10 5 7 7 6 21 :=
  @Fills.splitB 7 5 5 5 4 3 4 3 6 9 12 (box_108) (box_139)

private theorem box_141 : Fills 7 10 10 13 13 14 15 :=
  @Fills.splitC 7 10 5 5 6 7 6 7 8 6 15 (box_131) (box_140)

private theorem box_142 : Fills 14 10 10 26 0 29 29 :=
  @Fills.splitA 7 7 10 10 13 13 0 14 15 15 14 (box_141) (box_141.swap23)

private theorem box_143 : Fills 7 5 10 6 8 21 7 :=
  @Fills.splitC 7 5 5 5 3 3 3 5 12 9 7 (box_139.swap23) (box_91.swap23)

private theorem box_144 : Fills 3 6 5 2 6 4 5 :=
  check_sound (decodeTree 8 63 3785067271713213597175402375166330744467156977758139426769012374165738977113179).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_145 : Fills 4 6 5 2 6 5 8 :=
  check_sound (decodeTree 8 63 42970574974838506845557168171484798998801525048776239899573727314504904166748223673648708179204509471392079896233237486913115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_146 : Fills 7 6 5 4 4 9 13 :=
  @Fills.splitA 3 4 6 5 2 2 4 4 5 5 8 (box_144) (box_145)

private theorem box_147 : Fills 3 6 5 1 6 5 6 :=
  check_sound (decodeTree 8 63 29715258255672253675120817509489194169391001931028221393060938585457445516752923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_148 : Fills 4 6 5 3 4 5 7 :=
  check_sound (decodeTree 8 63 84409821390736047502393856941934620867537478029691578518391776264073331028267721269423080815578788800601555426131590129307).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_149 : Fills 7 6 5 4 3 10 13 :=
  @Fills.splitA 3 4 6 5 1 3 3 5 5 6 7 (box_147) (box_148)

private theorem box_150 : Fills 7 6 10 8 7 19 9 :=
  @Fills.splitC 7 6 5 5 4 4 4 3 9 10 9 (box_146) (box_149)

private theorem box_151 : Fills 7 11 10 14 15 13 16 :=
  @Fills.splitB 7 5 6 10 6 8 8 7 13 7 9 (box_143) (box_150)

private theorem box_152 : Fills 3 5 5 2 5 4 4 :=
  check_sound (decodeTree 8 63 55079978077128928426813562383982833227082781854677401864150287229524).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_153 : Fills 4 5 5 2 5 6 6 :=
  check_sound (decodeTree 8 63 84409821401432480108097040993245824593510071398117833149058541828592549461345237731965571876321456599960925874545140278356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_154 : Fills 7 5 5 4 3 10 10 :=
  @Fills.splitA 3 4 5 5 2 2 3 4 6 4 6 (box_152) (box_153)

private theorem box_155 : Fills 7 5 10 7 6 21 7 :=
  @Fills.splitC 7 5 5 5 4 3 3 3 10 11 7 (box_154) (box_103)

private theorem box_156 : Fills 4 6 5 2 6 6 7 :=
  check_sound (decodeTree 8 63 22126949799690936944930998624126531013443925322502411960094401735189634750931023748048380761338049642778587017886709800933937755).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_157 : Fills 7 6 5 4 4 10 12 :=
  @Fills.splitA 3 4 6 5 2 2 4 4 6 5 7 (box_144) (box_156)

private theorem box_158 : Fills 7 6 10 8 8 20 8 :=
  @Fills.splitC 7 6 5 5 4 4 4 4 10 10 8 (box_157) (box_157)

private theorem box_159 : Fills 7 11 10 15 14 13 15 :=
  @Fills.splitB 7 5 6 10 7 8 6 8 13 7 8 (box_155) (box_158)

private theorem box_160 : Fills 14 11 10 29 0 26 31 :=
  @Fills.splitA 7 7 11 10 14 15 0 13 13 16 15 (box_151) (box_159)

private theorem box_161 : Fills 14 21 10 55 0 0 60 :=
  @Fills.splitB 14 10 11 10 26 29 0 0 0 29 31 (box_142) (box_160)

private theorem box_162 : Fills 3 5 5 2 1 3 7 :=
  check_sound (decodeTree 8 63 27662172323425560322146904364743978246612495526867766450262176615202964).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_163 : Fills 4 5 5 1 2 9 7 :=
  check_sound (decodeTree 8 63 322613573555097301437392798192695042339626024499826199237172177922988612079146996902843183432086377381216710369591828).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_164 : Fills 7 5 5 3 0 12 14 :=
  @Fills.splitA 3 4 5 5 2 1 0 3 9 7 7 (box_162) (box_163)

private theorem box_165 : Fills 7 10 5 6 5 9 21 :=
  @Fills.splitB 7 5 5 5 3 3 0 5 9 14 7 (box_164) (box_112)

private theorem box_166 : Fills 3 5 6 2 5 3 6 :=
  check_sound (decodeTree 8 63 535561457987479350073534951354425332461675425279683588311032928278082533347484751655566574195284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_167 : Fills 7 5 6 5 2 10 11 :=
  @Fills.splitA 3 4 5 6 2 3 2 3 7 6 5 (box_166) (box_148.swap23)

private theorem box_168 : Fills 3 5 6 2 9 3 4 :=
  check_sound (decodeTree 8 63 27661958819610295845732209063577607957452952397692587189266461412144220).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_169 : Fills 4 5 6 2 9 8 3 :=
  check_sound (decodeTree 8 63 662670506319790117065060141495000644261564531464633415118337577964595923895686055319931921463394898428471481422310068053084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_170 : Fills 7 5 6 4 7 11 7 :=
  @Fills.splitA 3 4 5 6 2 2 7 3 8 4 3 (box_168) (box_169)

private theorem box_171 : Fills 7 10 6 9 9 6 18 :=
  @Fills.splitB 7 5 5 6 5 4 2 7 6 11 7 (box_167) (box_170)

private theorem box_172 : Fills 7 10 11 15 14 15 12 :=
  @Fills.splitC 7 10 5 6 6 9 5 9 9 6 12 (box_165) (box_171)

private theorem box_173 : Fills 14 10 11 29 0 31 25 :=
  @Fills.splitA 7 7 10 11 14 15 0 16 15 13 12 (box_151.swap23) (box_172)

private theorem box_174 : Fills 3 6 5 2 6 4 6 :=
  check_sound (decodeTree 8 63 260107842348628501700617152386763781957929574398760298720399702752947471691133890008331867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_175 : Fills 7 6 5 4 4 10 13 :=
  @Fills.splitA 3 4 6 5 2 2 4 4 6 6 7 (box_174) (box_156)

private theorem box_176 : Fills 7 11 5 7 7 7 24 :=
  @Fills.splitB 7 5 6 5 3 4 3 4 7 11 13 (box_103) (box_175)

private theorem box_177 : Fills 4 5 6 2 5 9 5 :=
  check_sound (decodeTree 8 63 11264436098622062962611405370565997051411574260068070018603698452703540408334102552903263459810953240364155510541879579314708141148).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_178 : Fills 7 5 6 4 3 12 11 :=
  @Fills.splitA 3 4 5 6 2 2 3 3 9 6 5 (box_166) (box_177)

private theorem box_179 : Fills 3 6 6 3 7 5 3 :=
  check_sound (decodeTree 8 63 9643120521736725997018163422405490953391246791122384942484812888425191778437925956885507527114121095023709230812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_180 : Fills 4 6 6 2 8 6 8 :=
  check_sound (decodeTree 8 63 27392553152287792147069280795988666420999129812798360669196903324375124153263343246230608491002166997063825985922813204066812728249039833929773556878391388).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_181 : Fills 7 6 6 5 5 11 11 :=
  @Fills.splitA 3 4 6 6 3 2 5 5 6 3 8 (box_179) (box_180)

private theorem box_182 : Fills 7 11 6 9 8 7 22 :=
  @Fills.splitB 7 5 6 6 4 5 3 5 7 11 11 (box_178) (box_181)

private theorem box_183 : Fills 7 11 11 16 15 14 15 :=
  @Fills.splitC 7 11 5 6 7 9 7 8 7 7 15 (box_176) (box_182)

private theorem box_184 : Fills 3 6 5 2 7 5 3 :=
  check_sound (decodeTree 8 63 59372408195751222025170868976720704377513096712966178749498329316858217752049179).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_185 : Fills 4 6 5 2 7 6 6 :=
  check_sound (decodeTree 8 63 321997914851135435113501956718195422620916282767072977136199097881226797272430232838359961592534559501366413532732507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_186 : Fills 7 6 5 4 5 11 9 :=
  @Fills.splitA 3 4 6 5 2 2 5 5 6 3 6 (box_184) (box_185)

private theorem box_187 : Fills 7 11 5 7 5 8 23 :=
  @Fills.splitB 7 5 6 5 3 4 0 5 8 14 9 (box_164) (box_186)

private theorem box_188 : Fills 3 5 6 1 8 6 4 :=
  check_sound (decodeTree 8 63 29715159312236520773658295759193321343665691242741636433289728360633568122747420).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_189 : Fills 7 5 6 3 6 12 10 :=
  @Fills.splitA 3 4 5 6 1 2 6 6 6 4 6 (box_188) (box_185.swap23)

private theorem box_190 : Fills 3 6 6 3 7 4 4 :=
  check_sound (decodeTree 8 63 130629920778933521442270422528974952136910927678135093713982048086960154599047341348993209564).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_191 : Fills 7 6 6 5 5 10 12 :=
  @Fills.splitA 3 4 6 6 3 2 5 4 6 4 8 (box_190) (box_180)

private theorem box_192 : Fills 7 11 6 8 11 7 22 :=
  @Fills.splitB 7 5 6 6 3 5 6 5 7 10 12 (box_189) (box_191)

private theorem box_193 : Fills 7 11 11 15 16 15 15 :=
  @Fills.splitC 7 11 5 6 7 8 5 11 8 7 15 (box_187) (box_192)

private theorem box_194 : Fills 14 11 11 31 0 29 30 :=
  @Fills.splitA 7 7 11 11 16 15 0 14 15 15 15 (box_183) (box_193)

private theorem box_195 : Fills 14 21 11 60 0 0 55 :=
  @Fills.splitB 14 10 11 11 29 31 0 0 0 25 30 (box_173) (box_194)

private theorem box_196 : Fills 14 21 21 115 0 0 0 :=
  @Fills.splitC 14 21 10 11 55 60 0 0 0 0 0 (box_161) (box_195)

private theorem box_197 : Fills 6 5 5 2 2 9 13 :=
  check_sound (decodeTree 8 63 9643152630717384033697604041501358128965131356745749596214866435454280214102085478545516977087243672772017813594).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_198 : Fills 6 5 5 2 7 9 7 :=
  check_sound (decodeTree 8 63 3129371524467895648617616041993397734939126440442207180522262179495648426636209186186734859353242592281431085164772402264963616678009525479557210).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_199 : Fills 6 10 5 4 9 7 20 :=
  @Fills.splitB 6 5 5 5 2 2 2 7 7 13 7 (box_197) (box_198)

private theorem box_200 : Fills 2 5 5 1 5 3 3 :=
  check_sound (decodeTree 8 63 801519177444861560704148975460006806535942978147023692308).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_201 : Fills 6 5 5 3 3 9 9 :=
  @Fills.splitA 2 4 5 5 1 2 3 3 6 3 6 (box_200) (box_102)

private theorem box_202 : Fills 6 10 5 6 6 6 18 :=
  @Fills.splitB 6 5 5 5 3 3 3 3 6 9 9 (box_201) (box_201)

private theorem box_203 : Fills 6 10 10 10 15 13 14 :=
  @Fills.splitC 6 10 5 5 4 6 9 6 7 6 14 (box_199) (box_202)

private theorem box_204 : Fills 4 5 4 1 3 5 8 :=
  check_sound (decodeTree 8 63 140394691328097199753160501231817771605925581984534803804762807701992252217963176960072053314372125203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_205 : Fills 8 5 4 2 2 10 16 :=
  @Fills.splitA 4 4 5 4 1 1 2 5 5 8 8 (box_204) (box_204)

private theorem box_206 : Fills 4 5 4 2 5 2 7 :=
  check_sound (decodeTree 8 63 260100195253838472226823247226221056358346702491070348761775349761710249913968979117491219).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_207 : Fills 4 5 4 2 5 6 2 :=
  check_sound (decodeTree 8 63 17874007700286888068009779762303807202848783608593912499692523148509625164458921803930171382644220947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_208 : Fills 8 5 4 4 3 8 9 :=
  @Fills.splitA 4 4 5 4 2 2 3 2 6 7 2 (box_206) (box_207)

private theorem box_209 : Fills 8 10 4 6 5 6 25 :=
  @Fills.splitB 8 5 5 4 2 4 2 3 6 16 9 (box_205) (box_208)

private theorem box_210 : Fills 4 5 6 2 3 8 7 :=
  check_sound (decodeTree 8 63 215154238421551834301866176914296193917647238064485403024537840302752754639754685645311130291768212360420646544914443549996868785985663427964985125901021268).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_211 : Fills 8 5 6 4 1 16 14 :=
  @Fills.splitA 4 4 5 6 2 2 1 8 8 7 7 (box_210) (box_210)

private theorem box_212 : Fills 4 5 6 3 6 9 2 :=
  check_sound (decodeTree 8 63 84409821391787892410648921942542402267766504673031238257961163114683824719855273359331772450698533982364539200645355911324).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_213 : Fills 8 5 6 5 4 15 8 :=
  @Fills.splitA 4 4 5 6 2 3 4 6 9 6 2 (box_185.swap23) (box_212)

private theorem box_214 : Fills 8 10 6 9 5 11 22 :=
  @Fills.splitB 8 5 5 6 4 5 1 4 11 14 8 (box_211) (box_213)

private theorem box_215 : Fills 8 10 10 15 10 17 16 :=
  @Fills.splitC 8 10 4 6 6 9 5 5 6 11 16 (box_209) (box_214)

private theorem box_216 : Fills 14 10 10 25 0 30 30 :=
  @Fills.splitA 6 8 10 10 10 15 0 13 17 14 16 (box_203) (box_215)

private theorem box_217 : Fills 7 5 5 2 5 8 14 :=
  check_sound (decodeTree 8 63 13944750376855605450525460019750976470566602418130552739668453420425357957077560369446606688682006469509397607643566857367575448295564405860629392793472210578).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_218 : Fills 7 5 10 6 5 19 10 :=
  @Fills.splitC 7 5 5 5 4 2 0 5 11 8 10 (box_127) (box_217)

private theorem box_219 : Fills 3 4 6 1 5 7 3 :=
  check_sound (decodeTree 8 63 14466492965819222322155349181178316399598324253937607360697819881819201564).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_220 : Fills 4 4 6 1 5 7 6 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469041895350631578390942221780805319456822356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_221 : Fills 7 4 6 2 4 14 9 :=
  @Fills.splitA 3 4 4 6 1 1 4 7 7 3 6 (box_219) (box_220)

private theorem box_222 : Fills 7 7 6 4 6 12 16 :=
  @Fills.splitB 7 3 4 6 2 2 2 4 12 7 9 (box_25) (box_221)

private theorem box_223 : Fills 7 7 10 9 10 16 11 :=
  @Fills.splitC 7 7 4 6 5 4 4 6 4 12 11 (box_4) (box_222)

private theorem box_224 : Fills 7 12 10 15 15 10 21 :=
  @Fills.splitB 7 5 7 10 6 9 5 10 10 10 11 (box_218) (box_223)

private theorem box_225 : Fills 2 5 5 1 0 4 4 :=
  check_sound (decodeTree 8 63 6295515691517581007168709141450837656818879607331963379732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_226 : Fills 5 5 5 0 1 15 9 :=
  check_sound (decodeTree 8 63 36794544173833404439906328897131518826199433367707201316459515317955626262837799768325472628294866141069331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_227 : Fills 7 5 5 1 0 19 13 :=
  @Fills.splitA 2 5 5 5 1 0 0 4 15 4 9 (box_225) (box_226)

private theorem box_228 : Fills 7 5 5 4 5 6 10 :=
  check_sound (decodeTree 8 63 104494297608519714916493533309893013526537487935352342864958335020608084852530983440788833610210326334210235930294632805168075922485169911668989908570).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_229 : Fills 7 5 10 5 5 25 9 :=
  @Fills.splitC 7 5 5 5 1 4 0 5 19 6 9 (box_227) (box_228)

private theorem box_230 : Fills 7 3 5 2 0 13 8 :=
  check_sound (decodeTree 8 63 140326339616402154660301556350603802741398291332311669919659206111133335970080298810498551045736240786).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_231 : Fills 7 4 5 3 5 12 3 :=
  check_sound (decodeTree 8 63 5811537853589446105510194954379411085377574793011124096765083837892218850092213554562471365050226808599183799303795462224700003458138).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_232 : Fills 7 7 5 5 5 10 11 :=
  @Fills.splitB 7 3 4 5 2 3 0 5 10 8 3 (box_230) (box_231)

private theorem box_233 : Fills 7 7 10 10 10 20 6 :=
  @Fills.splitC 7 7 5 5 5 5 5 5 10 10 6 (box_232) (box_232)

private theorem box_234 : Fills 7 12 10 15 15 15 15 :=
  @Fills.splitB 7 5 7 10 5 10 5 10 15 9 6 (box_229) (box_233)

private theorem box_235 : Fills 14 12 10 30 0 25 36 :=
  @Fills.splitA 7 7 12 10 15 15 0 10 15 21 15 (box_224) (box_234)

private theorem box_236 : Fills 14 22 10 55 0 0 66 :=
  @Fills.splitB 14 10 12 10 25 30 0 0 0 30 36 (box_216) (box_235)

private theorem box_237 : Fills 3 6 5 2 6 3 6 :=
  check_sound (decodeTree 8 63 2042016998404901376464710542029018504364047180924197046497085814494651803713685885050041947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_238 : Fills 4 6 5 3 5 6 5 :=
  check_sound (decodeTree 8 63 68185710707373796756877034636399559368018221599211661743141010402538290899542119037743235674779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_239 : Fills 7 6 5 5 3 9 11 :=
  @Fills.splitA 3 4 6 5 2 3 3 3 6 6 5 (box_237) (box_238)

private theorem box_240 : Fills 7 12 5 9 6 5 24 :=
  @Fills.splitB 7 6 6 5 4 5 3 3 5 13 11 (box_149) (box_239)

private theorem box_241 : Fills 7 5 3 1 0 10 14 :=
  check_sound (decodeTree 8 63 1900922558153923510499519868357374259176813306561029438567292582926964489787655250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_242 : Fills 7 5 4 1 5 7 14 :=
  check_sound (decodeTree 16 63 286475284737846854024310579227866652400091727812618816910624862186283630894461938869752518446674151036504709915044734215954659681430999287208979968918960839551623078815797484491744873650069554).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_243 : Fills 7 5 7 2 5 17 13 :=
  @Fills.splitC 7 5 3 4 1 1 0 5 10 7 13 (box_241) (box_242)

private theorem box_244 : Fills 7 12 7 9 12 10 24 :=
  @Fills.splitB 7 5 7 7 2 7 5 7 10 13 11 (box_243) (box_10.swap23)

private theorem box_245 : Fills 7 12 12 18 18 15 15 :=
  @Fills.splitC 7 12 5 7 9 9 6 12 5 10 15 (box_240) (box_244)

private theorem box_246 : Fills 14 12 12 36 0 30 30 :=
  @Fills.splitA 7 7 12 12 18 18 0 15 15 15 15 (box_245) (box_245)

private theorem box_247 : Fills 14 22 12 66 0 0 55 :=
  @Fills.splitB 14 10 12 12 30 36 0 0 0 25 30 (box_235.swap23) (box_246)

private theorem box_248 : Fills 14 22 22 121 0 0 0 :=
  @Fills.splitC 14 22 10 12 55 66 0 0 0 0 0 (box_236) (box_247)

private theorem box_249 : Fills 7 10 6 8 10 5 22 :=
  @Fills.splitB 7 5 5 6 4 4 5 5 5 11 11 (box_186.swap23) (box_186.swap23)

private theorem box_250 : Fills 7 10 11 13 15 14 17 :=
  @Fills.splitC 7 10 5 6 5 8 5 10 9 5 17 (box_229.swap23) (box_249)

private theorem box_251 : Fills 7 5 5 3 5 13 6 :=
  check_sound (decodeTree 8 63 958268652447835861806080096901181523650364337471100358421875430370765334339188433985908186280597551289022606359944304607245273166949508930807449103380629215116582853786).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_252 : Fills 7 10 5 7 5 9 17 :=
  @Fills.splitB 7 5 5 5 4 3 0 5 9 11 6 (box_127.swap23) (box_251)

private theorem box_253 : Fills 7 5 6 4 4 14 8 :=
  @Fills.splitA 3 4 5 6 2 2 4 6 8 3 5 (box_237.swap23) (box_145.swap23)

private theorem box_254 : Fills 7 10 6 8 8 10 16 :=
  @Fills.splitB 7 5 5 6 4 4 4 4 10 8 8 (box_253) (box_253)

private theorem box_255 : Fills 7 10 11 15 13 19 9 :=
  @Fills.splitC 7 10 5 6 7 8 5 8 9 10 9 (box_252) (box_254)

private theorem box_256 : Fills 14 10 11 28 0 33 26 :=
  @Fills.splitA 7 7 10 11 13 15 0 14 19 17 9 (box_250) (box_255)

private theorem box_257 : Fills 6 6 5 4 3 7 12 :=
  check_sound (decodeTree 8 63 14778088406463556454495911572914636664579941089463318288805516497607526985865897968834539636115694723856803968459241445357466125495315906433989440784727512681724864091).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_258 : Fills 6 6 6 3 4 11 13 :=
  check_sound (decodeTree 16 63 328839129619180300230037177356051364695271685562890500169749374524487540539413869863130125478968590279988944689496248977267686106851824199148209620254689058166476818592399956666171775935621479006185886072382260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_259 : Fills 6 6 11 7 7 18 9 :=
  @Fills.splitC 6 6 5 6 4 3 3 4 7 11 9 (box_257) (box_258)

private theorem box_260 : Fills 6 3 5 1 3 10 6 :=
  check_sound (decodeTree 8 63 2042016998404901376464710542029018504364047180924158934871950104722543485054736255781846042).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_261 : Fills 6 7 5 3 6 8 14 :=
  @Fills.splitB 6 3 4 5 1 2 3 3 8 6 8 (box_260) (box_169.swap12.swap13)

private theorem box_262 : Fills 6 3 6 3 3 11 3 :=
  check_sound (decodeTree 8 63 27662067011585156340345578688154305092866287981922042884685675210020060).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_263 : Fills 6 4 6 1 3 13 10 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402725619982193771834274759652610323854199027659707601161928114226742006206754709400924319801674513334699451034364706113040320909844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_264 : Fills 6 7 6 4 6 10 13 :=
  @Fills.splitB 6 3 4 6 3 1 3 3 10 3 10 (box_262) (box_263)

private theorem box_265 : Fills 6 7 11 7 12 18 10 :=
  @Fills.splitC 6 7 5 6 3 4 6 6 8 10 10 (box_261) (box_264)

private theorem box_266 : Fills 6 13 11 14 19 11 19 :=
  @Fills.splitB 6 6 7 11 7 7 7 12 11 9 10 (box_259) (box_265)

private theorem box_267 : Fills 8 6 5 4 4 11 15 :=
  @Fills.splitA 4 4 6 5 2 2 4 6 5 7 8 (box_156) (box_145)

private theorem box_268 : Fills 4 6 6 2 5 8 8 :=
  check_sound (decodeTree 8 63 27392553152287792147069280795988666420999129812798360669196903324375124153263344150859769168183342783337992918649013302256067134498031181027430298244993628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_269 : Fills 4 6 2 1 1 3 8 :=
  check_sound (decodeTree 8 63 801519177433206595624008715317799108769101134976088891419).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_270 : Fills 4 6 4 1 4 6 8 :=
  check_sound (decodeTree 8 63 9645468986943556418257211617156737827407583147750852239752386163053520950315166187225212070789178508577061085779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_271 : Fills 4 6 6 2 5 9 7 :=
  @Fills.splitC 4 6 2 4 1 1 1 4 3 6 7 (box_269) (box_270)

private theorem box_272 : Fills 8 6 6 4 3 17 15 :=
  @Fills.splitA 4 4 6 6 2 2 3 8 9 8 7 (box_268) (box_271)

private theorem box_273 : Fills 8 6 11 8 7 28 11 :=
  @Fills.splitC 8 6 5 6 4 4 4 3 11 17 11 (box_267) (box_272)

private theorem box_274 : Fills 4 7 5 3 4 6 8 :=
  check_sound (decodeTree 8 63 3130906241441608825562556303052690106253792589600375106458304716799949439177396129525258255918952671555534995631246932961835724109775206428783259).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_275 : Fills 8 7 5 6 1 12 16 :=
  @Fills.splitA 4 4 7 5 3 3 1 6 6 8 8 (box_274) (box_274)

private theorem box_276 : Fills 4 3 6 1 4 7 4 :=
  check_sound (decodeTree 8 63 2043011646719201231508639484408453741429920511793677051970193972976395340489953054839874580).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_277 : Fills 4 7 6 2 9 6 10 :=
  @Fills.splitB 4 3 4 6 1 1 4 5 6 4 6 (box_276) (box_220)

private theorem box_278 : Fills 4 3 6 1 4 9 3 :=
  check_sound (decodeTree 8 63 14466492966179176444069357156915423762926698595053650702398145490171020828).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_279 : Fills 4 4 6 2 4 8 4 :=
  check_sound (decodeTree 8 63 662995185316292492681797328770721177616899916431283319999723984259733930826032214135987786463760024808770363196156269937756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_280 : Fills 4 7 6 3 8 7 7 :=
  @Fills.splitB 4 3 4 6 1 2 4 4 7 3 4 (box_278) (box_279)

private theorem box_281 : Fills 8 7 6 5 6 13 17 :=
  @Fills.splitA 4 4 7 6 2 3 6 6 7 10 7 (box_277) (box_280)

private theorem box_282 : Fills 8 7 11 11 7 25 11 :=
  @Fills.splitC 8 7 5 6 6 5 1 6 12 13 11 (box_275) (box_281)

private theorem box_283 : Fills 8 13 11 19 14 17 22 :=
  @Fills.splitB 8 6 7 11 8 11 7 7 17 11 11 (box_273) (box_282)

private theorem box_284 : Fills 14 13 11 33 0 28 41 :=
  @Fills.splitA 6 8 13 11 14 19 0 11 17 19 22 (box_266) (box_283)

private theorem box_285 : Fills 14 23 11 61 0 0 67 :=
  @Fills.splitB 14 10 13 11 28 33 0 0 0 26 41 (box_256) (box_284)

private theorem box_286 : Fills 3 6 6 3 5 6 3 :=
  check_sound (decodeTree 8 63 2042010199063771349435039143599946898082601235144513906011497285785735606813256890868146908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_287 : Fills 4 6 6 1 7 7 10 :=
  check_sound (decodeTree 8 63 14785237343086863778299496535005495402725619982193771834274759652610323854198999809606125071790473654937375956840911195088688130775405295094710510675287563544958710804).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_288 : Fills 7 6 6 4 4 13 13 :=
  @Fills.splitA 3 4 6 6 3 1 4 6 7 3 10 (box_286) (box_287)

private theorem box_289 : Fills 7 11 6 8 8 9 22 :=
  @Fills.splitB 7 5 6 6 4 4 4 4 9 9 13 (box_146.swap23) (box_288)

private theorem box_290 : Fills 7 11 12 16 16 18 14 :=
  @Fills.splitC 7 11 6 6 8 8 8 8 9 9 14 (box_289) (box_289)

private theorem box_291 : Fills 7 11 6 8 7 9 23 :=
  @Fills.splitB 7 5 6 6 4 4 3 4 9 10 13 (box_149.swap23) (box_288)

private theorem box_292 : Fills 3 6 6 1 8 5 7 :=
  check_sound (decodeTree 8 63 17874474821127731924122095933892236365699912012265830697857474461810217111216114716687342655484311580).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_293 : Fills 4 6 4 2 5 4 7 :=
  check_sound (decodeTree 8 63 1228292457877155155595301807036155614030046910072847196332801917299530541237232209300629269912861445621832893531).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_294 : Fills 4 6 6 3 6 7 6 :=
  @Fills.splitC 4 6 2 4 1 2 1 5 3 4 6 (box_269) (box_293)

private theorem box_295 : Fills 7 6 6 4 5 12 13 :=
  @Fills.splitA 3 4 6 6 1 3 5 5 7 7 6 (box_292) (box_294)

private theorem box_296 : Fills 7 11 6 8 9 8 23 :=
  @Fills.splitB 7 5 6 6 4 4 4 5 8 10 13 (box_157.swap23) (box_295)

private theorem box_297 : Fills 7 11 12 16 16 17 15 :=
  @Fills.splitC 7 11 6 6 8 8 7 9 9 8 15 (box_291) (box_296)

private theorem box_298 : Fills 14 11 12 32 0 35 29 :=
  @Fills.splitA 7 7 11 12 16 16 0 18 17 14 15 (box_290) (box_297)

private theorem box_299 : Fills 4 6 6 1 7 8 9 :=
  check_sound (decodeTree 8 63 398614111360625133195852406730244786318495313939614580437728776078076395108169327678535383594638828007332886502611127362483598041859752070862364).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_300 : Fills 7 6 6 4 4 14 12 :=
  @Fills.splitA 3 4 6 6 3 1 4 6 8 3 9 (box_286) (box_299)

private theorem box_301 : Fills 3 6 6 2 6 6 5 :=
  check_sound (decodeTree 8 63 17874474821127738723463218711576055117203903068638802530423296600361567325395046533977925441058354780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_302 : Fills 4 6 6 3 5 7 7 :=
  check_sound (decodeTree 8 63 27392553155758982985576914740642628043436598991140678662116911892062871550092460830693288279613092036564793212472195723445057942467644180389280005405389980).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_303 : Fills 7 6 6 5 3 13 12 :=
  @Fills.splitA 3 4 6 6 2 3 3 6 7 5 7 (box_301) (box_302)

private theorem box_304 : Fills 7 12 6 9 7 9 24 :=
  @Fills.splitB 7 6 6 6 4 5 4 3 9 12 12 (box_300) (box_303)

private theorem box_305 : Fills 7 12 6 9 10 7 24 :=
  @Fills.splitB 7 6 6 6 4 5 5 5 7 13 11 (box_295) (box_181)

private theorem box_306 : Fills 7 12 12 18 17 16 15 :=
  @Fills.splitC 7 12 6 6 9 9 7 10 9 7 15 (box_304) (box_305)

private theorem box_307 : Fills 3 6 6 2 7 6 5 :=
  check_sound (decodeTree 8 63 17874474821127738723463218711576055117203903068641422262117478394755343951010713511545338848244250716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_308 : Fills 4 6 6 2 7 7 8 :=
  check_sound (decodeTree 8 63 1520592160839605743481823526588460506938449367583292485390614371946805150358923068008066128089007537397728165309656139085462854548029552732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_309 : Fills 7 6 6 4 5 13 13 :=
  @Fills.splitA 3 4 6 6 2 2 5 6 7 5 8 (box_307) (box_308)

private theorem box_310 : Fills 7 12 6 8 9 9 26 :=
  @Fills.splitB 7 6 6 6 4 4 4 5 9 13 13 (box_288) (box_309)

private theorem box_311 : Fills 7 12 6 9 9 7 25 :=
  @Fills.splitB 7 6 6 6 4 5 4 5 7 14 11 (box_300.swap23) (box_181)

private theorem box_312 : Fills 7 12 12 17 18 16 17 :=
  @Fills.splitC 7 12 6 6 8 9 9 9 9 7 17 (box_310) (box_311)

private theorem box_313 : Fills 14 12 12 35 0 32 32 :=
  @Fills.splitA 7 7 12 12 18 17 0 16 16 15 17 (box_306) (box_312)

private theorem box_314 : Fills 14 23 12 67 0 0 61 :=
  @Fills.splitB 14 11 12 12 32 35 0 0 0 29 32 (box_298) (box_313)

private theorem box_315 : Fills 14 23 23 128 0 0 0 :=
  @Fills.splitC 14 23 11 12 61 67 0 0 0 0 0 (box_285) (box_314)

private theorem box_316 : Fills 7 13 6 8 10 8 30 :=
  @Fills.splitB 7 6 7 6 4 4 4 6 8 14 16 (box_300.swap23) (box_222)

private theorem box_317 : Fills 7 6 3 2 2 6 16 :=
  check_sound (decodeTree 16 63 4563833236027728451521282665674186698134045485391244029445342665000291766142229055617568403784274032962194638490955422631574822712685468169382048711924388047851650953250483587629502562366402610).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_318 : Fills 3 6 4 1 3 4 7 :=
  check_sound (decodeTree 8 63 55079978065344782950747623315855560140699776584102425535745691886611).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_319 : Fills 4 6 4 1 3 6 9 :=
  check_sound (decodeTree 8 63 9647817530768722838954426605115771002142920988926320945840482158292150687509905085179569484437034091503480873555).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_320 : Fills 7 6 4 2 2 10 16 :=
  @Fills.splitA 3 4 6 4 1 1 2 4 6 7 9 (box_318) (box_319)

private theorem box_321 : Fills 7 6 7 4 4 16 14 :=
  @Fills.splitC 7 6 3 4 2 2 2 2 6 10 14 (box_317) (box_320)

private theorem box_322 : Fills 7 7 3 2 2 7 18 :=
  check_sound (decodeTree 8 63 399376259920794072297543292874352084356131000034963331297890366345481407019774715865463956327094750561542034954670167721070520482167213704180315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_323 : Fills 7 3 4 2 1 9 7 :=
  check_sound (decodeTree 8 63 140394691328097199753160501231817771605925581984534803804762769579879062139266819209610916780424443994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_324 : Fills 7 7 4 4 3 7 16 :=
  @Fills.splitB 7 3 4 4 2 2 1 2 7 7 9 (box_323) (box_8)

private theorem box_325 : Fills 7 7 7 6 5 14 14 :=
  @Fills.splitC 7 7 3 4 2 4 2 3 7 7 14 (box_322) (box_324)

private theorem box_326 : Fills 7 13 7 10 9 10 28 :=
  @Fills.splitB 7 6 7 7 4 6 4 5 10 14 14 (box_321) (box_325)

private theorem box_327 : Fills 7 13 13 18 19 18 20 :=
  @Fills.splitC 7 13 6 7 8 10 10 9 8 10 20 (box_316) (box_326)

private theorem box_328 : Fills 7 13 6 8 8 10 28 :=
  @Fills.splitB 7 6 7 6 4 4 4 4 10 12 16 (box_300) (box_321.swap23)

private theorem box_329 : Fills 7 6 3 3 0 7 14 :=
  check_sound (decodeTree 8 63 2043011646745215552684589951639291607181347918428154747410278268450360314285636530721120986).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_330 : Fills 3 6 4 0 6 3 9 :=
  check_sound (decodeTree 8 63 402534476737543879520753730678174649782526313736462406410779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_331 : Fills 7 6 4 1 5 9 16 :=
  @Fills.splitA 3 4 6 4 0 1 5 3 6 9 7 (box_330) (box_220.swap23)

private theorem box_332 : Fills 7 6 7 4 5 16 13 :=
  @Fills.splitC 7 6 3 4 3 1 0 5 7 9 13 (box_329) (box_331)

private theorem box_333 : Fills 7 7 3 4 2 4 15 :=
  check_sound (decodeTree 8 63 1523499526653730789755933216869844339178726530271839439044630493592318075749765319493879467864927221068787167721765418190303860646109590683).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_334 : Fills 7 3 4 1 1 11 8 :=
  check_sound (decodeTree 8 63 3785067298840656580347827324248261672484015999495163864740127714661377153580058).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_335 : Fills 7 7 4 3 3 9 16 :=
  @Fills.splitB 7 3 4 4 1 2 1 2 9 8 8 (box_334) (box_13)

private theorem box_336 : Fills 7 7 7 7 5 13 12 :=
  @Fills.splitC 7 7 3 4 4 3 2 3 4 9 12 (box_333) (box_335)

private theorem box_337 : Fills 7 13 7 11 10 9 25 :=
  @Fills.splitB 7 6 7 7 4 7 5 5 9 13 12 (box_332) (box_336)

private theorem box_338 : Fills 7 13 13 19 18 19 17 :=
  @Fills.splitC 7 13 6 7 8 11 8 10 10 9 17 (box_328) (box_337)

private theorem box_339 : Fills 14 13 13 37 0 37 37 :=
  @Fills.splitA 7 7 13 13 18 19 0 18 19 20 17 (box_327) (box_338)

private theorem box_340 : Fills 14 26 13 74 0 0 74 :=
  @Fills.splitB 14 13 13 13 37 37 0 0 0 37 37 (box_339) (box_339)

private theorem box_341 : Fills 14 26 26 148 0 0 0 :=
  @Fills.splitC 14 26 13 13 74 74 0 0 0 0 0 (box_340) (box_340)

private theorem box_342 : Fills 3 6 6 0 6 6 9 :=
  check_sound (decodeTree 8 63 1900930007446865833851778657810812856192938468199986602191469262727160776058844700).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_343 : Fills 4 6 6 3 3 9 6 :=
  check_sound (decodeTree 8 63 7180793453553305620360307201696720937716384766746991867132394727460799152037726926874302987913664751856878626201516591821425025213432617119228323257068542603860).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_344 : Fills 7 6 6 3 3 15 15 :=
  @Fills.splitA 3 4 6 6 0 3 3 6 9 9 6 (box_342) (box_343)

private theorem box_345 : Fills 7 6 12 7 7 27 11 :=
  @Fills.splitC 7 6 6 6 4 3 4 3 12 15 11 (box_300.swap23) (box_344)

private theorem box_346 : Fills 7 3 6 2 2 15 7 :=
  check_sound (decodeTree 8 63 1230677695037739311350801021924961241607168175765951211212157170714990053949100982715214738109557910954935467098).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_347 : Fills 3 4 6 1 5 6 4 :=
  check_sound (decodeTree 8 63 55185290368798994100964949909362699412580017522162077661520791454748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_348 : Fills 7 4 6 3 3 14 8 :=
  @Fills.splitA 3 4 4 6 1 2 3 6 8 4 4 (box_347) (box_279)

private theorem box_349 : Fills 7 7 6 5 5 12 15 :=
  @Fills.splitB 7 3 4 6 2 3 2 3 12 7 8 (box_346) (box_348)

private theorem box_350 : Fills 7 7 12 9 10 25 11 :=
  @Fills.splitC 7 7 6 6 4 5 5 5 13 12 11 (box_332.swap23) (box_349)

private theorem box_351 : Fills 7 13 12 16 17 18 22 :=
  @Fills.splitB 7 6 7 12 7 9 7 10 18 11 11 (box_345) (box_350)

private theorem box_352 : Fills 3 6 6 2 4 6 6 :=
  check_sound (decodeTree 8 63 1956502748913230033745254094350808224004835950622391900569954754927593373647615068).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_353 : Fills 4 6 6 2 4 9 8 :=
  check_sound (decodeTree 8 63 1520592160839605743481823526588460506938449367583292485390614372851434311036104243794340295021733737495917419715905130432560511289396154972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_354 : Fills 7 6 6 4 2 15 14 :=
  @Fills.splitA 3 4 6 6 2 2 2 6 9 6 8 (box_352) (box_353)

private theorem box_355 : Fills 7 6 12 8 6 27 10 :=
  @Fills.splitC 7 6 6 6 4 4 2 4 15 12 10 (box_354) (box_300.swap23)

private theorem box_356 : Fills 7 3 5 1 1 15 8 :=
  check_sound (decodeTree 16 63 12846007482415929112036289766744091878843094676896304115523008525140393824731690165279954355206016101259826418906416839084904157295177292187724939300).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_357 : Fills 3 4 5 0 4 7 4 :=
  check_sound (decodeTree 8 63 432413919125570836852907325072270187979496388565508591420311475961876).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_358 : Fills 7 4 5 1 3 15 9 :=
  @Fills.splitA 3 4 4 5 0 1 3 7 8 4 5 (box_357) (box_204.swap23)

private theorem box_359 : Fills 7 7 5 2 4 14 17 :=
  @Fills.splitB 7 3 4 5 1 1 1 3 14 8 9 (box_356) (box_358)

private theorem box_360 : Fills 7 7 7 7 6 12 12 :=
  @Fills.splitC 7 7 3 4 4 3 3 3 3 9 12 (box_6) (box_335)

private theorem box_361 : Fills 7 7 12 9 10 26 10 :=
  @Fills.splitC 7 7 5 7 2 7 4 6 14 12 10 (box_359) (box_360)

private theorem box_362 : Fills 7 13 12 17 16 18 20 :=
  @Fills.splitB 7 6 7 12 8 9 6 10 18 10 10 (box_355) (box_361)

private theorem box_363 : Fills 14 13 12 33 0 36 42 :=
  @Fills.splitA 7 7 13 12 16 17 0 18 18 22 20 (box_351) (box_362)

private theorem box_364 : Fills 7 7 12 9 9 27 10 :=
  @Fills.splitC 7 7 5 7 2 7 4 5 14 13 10 (box_359) (box_336)

private theorem box_365 : Fills 7 3 6 1 2 17 8 :=
  check_sound (decodeTree 8 63 36803503149133050817011060437543896822344504148510320813714755590567985974099272780019679344968897968094810).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_366 : Fills 7 7 6 3 4 15 18 :=
  @Fills.splitB 7 3 4 6 1 2 2 2 15 8 10 (box_365) (box_320.swap23)

private theorem box_367 : Fills 7 3 6 3 2 12 6 :=
  check_sound (decodeTree 8 63 17874474947933772192888122306433065571994470852851952871532033321610017780038748815538174792955738714).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_368 : Fills 3 4 6 1 5 4 5 :=
  check_sound (decodeTree 8 63 3057552992199718153207156364608165165889939665695772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_369 : Fills 7 4 6 3 3 12 9 :=
  @Fills.splitA 3 4 4 6 1 2 3 4 8 5 4 (box_368) (box_279)

private theorem box_370 : Fills 7 7 6 6 5 9 15 :=
  @Fills.splitB 7 3 4 6 3 3 2 3 9 6 9 (box_367) (box_369)

private theorem box_371 : Fills 7 7 12 9 9 24 12 :=
  @Fills.splitC 7 7 6 6 3 6 4 5 15 9 12 (box_366) (box_370)

private theorem box_372 : Fills 14 7 12 18 0 51 22 :=
  @Fills.splitA 7 7 7 12 9 9 0 27 24 10 12 (box_364) (box_371)

private theorem box_373 : Fills 14 14 12 36 0 33 44 :=
  @Fills.splitB 14 7 7 12 18 18 0 0 33 22 22 (box_372) (box_372)

private theorem box_374 : Fills 14 27 12 69 0 0 86 :=
  @Fills.splitB 14 13 14 12 33 36 0 0 0 42 44 (box_363) (box_373)

private theorem box_375 : Fills 7 8 7 6 6 13 18 :=
  @Fills.splitB 7 4 4 7 3 3 3 3 13 9 9 (box_335.swap23) (box_335.swap23)

private theorem box_376 : Fills 7 13 7 8 10 11 32 :=
  @Fills.splitB 7 5 8 7 2 6 4 6 11 14 18 (box_359.swap23) (box_375)

private theorem box_377 : Fills 7 6 3 0 3 9 17 :=
  check_sound (decodeTree 16 63 727060581206663172820764818718694050310406494285056256921680582774536324908859553996434537142343502762135203983234510197406936608616498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_378 : Fills 4 6 4 2 2 6 7 :=
  check_sound (decodeTree 8 63 68185710706523882358694407641995622427267223194512588034251513579675747897627177188836143125019).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_379 : Fills 7 6 4 3 1 10 14 :=
  @Fills.splitA 3 4 6 4 1 2 1 4 6 7 7 (box_318) (box_378)

private theorem box_380 : Fills 7 6 7 3 4 19 14 :=
  @Fills.splitC 7 6 3 4 0 3 3 1 9 10 14 (box_377) (box_379)

private theorem box_381 : Fills 7 7 2 4 1 1 14 :=
  check_sound (decodeTree 8 63 17874006431444607606905393205515754035063572016206740046290697419932927321867880529682704548729008795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_382 : Fills 7 3 5 1 2 16 6 :=
  check_sound (decodeTree 8 63 17908650870873527107673561686456977898456328696967460237745187960957258314801558720102309286348733978).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_383 : Fills 7 4 5 2 1 15 9 :=
  check_sound (decodeTree 8 63 27444927602537697453897728384631872631984253795871077831734224129475015252511310508517969240558671656097870349127316718908142836844102980849004214187838554).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_384 : Fills 7 7 5 3 3 14 15 :=
  @Fills.splitB 7 3 4 5 1 2 2 1 14 6 9 (box_382) (box_383)

private theorem box_385 : Fills 7 7 7 7 4 15 11 :=
  @Fills.splitC 7 7 2 5 4 3 1 3 1 14 11 (box_381) (box_384)

private theorem box_386 : Fills 7 13 7 10 8 12 25 :=
  @Fills.splitB 7 6 7 7 3 7 4 4 12 14 11 (box_380) (box_385)

private theorem box_387 : Fills 14 13 7 18 0 23 57 :=
  @Fills.splitA 7 7 13 7 8 10 0 11 12 32 25 (box_376) (box_386)

private theorem box_388 : Fills 3 6 4 1 4 3 8 :=
  check_sound (decodeTree 8 63 5857692837641730346500911184123004125681327425051).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_389 : Fills 4 6 4 2 3 6 6 :=
  check_sound (decodeTree 8 63 84409821390735749347173510347373712663809264504179666869895048172169159587926717482700913587049375315494519308776502871067).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_390 : Fills 7 6 4 3 2 9 14 :=
  @Fills.splitA 3 4 6 4 1 2 2 3 6 8 6 (box_388) (box_389)

private theorem box_391 : Fills 7 6 8 6 5 17 11 :=
  @Fills.splitC 7 6 4 4 3 3 2 3 9 8 11 (box_390) (box_348.swap23)

private theorem box_392 : Fills 7 3 4 0 2 13 8 :=
  check_sound (decodeTree 8 63 1649924438438469074569585143046827617436560784226527987402161178).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_393 : Fills 7 4 4 1 1 12 11 :=
  check_sound (decodeTree 8 63 662992972358834213327960593654472683968463865045608425855754529643780518661743328270565687469306519076613026849228765907546).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_394 : Fills 7 7 4 1 3 12 19 :=
  @Fills.splitB 7 3 4 4 0 1 2 1 12 8 11 (box_392) (box_393)

private theorem box_395 : Fills 7 3 4 2 0 8 9 :=
  check_sound (decodeTree 8 63 3785067298840656580347827324248261672484015999495163864740127716701603239446106).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_396 : Fills 7 7 4 5 3 5 15 :=
  @Fills.splitB 7 3 4 4 2 3 0 3 5 9 6 (box_395) (box_3.swap23)

private theorem box_397 : Fills 7 7 8 6 6 17 14 :=
  @Fills.splitC 7 7 4 4 1 5 3 3 12 5 14 (box_394) (box_396)

private theorem box_398 : Fills 7 13 8 12 11 11 25 :=
  @Fills.splitB 7 6 7 8 6 6 5 6 11 11 14 (box_391) (box_397)

private theorem box_399 : Fills 7 6 4 3 3 7 15 :=
  @Fills.splitA 3 4 6 4 1 2 3 3 4 7 8 (box_219.swap23) (box_279.swap23)

private theorem box_400 : Fills 7 6 8 5 5 17 13 :=
  @Fills.splitC 7 6 4 4 2 3 2 3 10 7 13 (box_320) (box_399)

private theorem box_401 : Fills 7 3 4 0 3 12 7 :=
  check_sound (decodeTree 8 63 2042514323482791444866484102160357922041747354770786457226499367644913935689599481417447962).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_402 : Fills 7 7 4 1 4 11 19 :=
  @Fills.splitB 7 3 4 4 0 1 3 1 11 7 12 (box_401) (box_393.swap23)

private theorem box_403 : Fills 7 7 8 6 7 16 14 :=
  @Fills.splitC 7 7 4 4 1 5 4 3 11 5 14 (box_402) (box_396)

private theorem box_404 : Fills 7 13 8 11 12 11 27 :=
  @Fills.splitB 7 6 7 8 5 6 5 7 11 13 14 (box_400) (box_403)

private theorem box_405 : Fills 14 13 8 23 0 22 52 :=
  @Fills.splitA 7 7 13 8 12 11 0 11 11 25 27 (box_398) (box_404)

private theorem box_406 : Fills 14 13 15 41 0 45 34 :=
  @Fills.splitC 14 13 7 8 18 23 0 0 23 22 34 (box_387) (box_405)

private theorem box_407 : Fills 14 6 7 8 0 32 28 :=
  @Fills.splitA 7 7 6 7 4 4 0 16 16 14 14 (box_321) (box_321)

private theorem box_408 : Fills 7 8 7 6 7 13 17 :=
  @Fills.splitB 7 4 4 7 3 3 4 3 13 8 9 (box_9.swap23) (box_335.swap23)

private theorem box_409 : Fills 7 2 7 0 2 21 6 :=
  check_sound (decodeTree 16 63 204649348726882605930278762825456470544026581967087357023485623486032661560481457906958915887053208370356325634987956372929572543514675336904140652596).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_410 : Fills 7 6 3 3 0 8 12 :=
  check_sound (decodeTree 8 63 36794544170164329356639882090456950272322011475689554861471627315498312460741678889655627460449930526188250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_411 : Fills 7 6 4 4 4 6 11 :=
  check_sound (decodeTree 8 63 7180605753234645454098602283308037593539237921571584625209479585331259032639123881738585581639875166948446104571573767191645446399271868786380653507225288823962).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_412 : Fills 7 6 7 7 4 14 8 :=
  @Fills.splitC 7 6 3 4 3 4 0 4 8 6 8 (box_410) (box_411)

private theorem box_413 : Fills 7 8 7 7 6 14 14 :=
  @Fills.splitB 7 2 6 7 0 7 2 4 14 6 8 (box_409) (box_412)

private theorem box_414 : Fills 14 8 7 13 0 27 31 :=
  @Fills.splitA 7 7 8 7 6 7 0 13 14 17 14 (box_408) (box_413)

private theorem box_415 : Fills 14 14 7 21 0 19 59 :=
  @Fills.splitB 14 6 8 7 8 13 0 0 19 28 31 (box_407) (box_414)

private theorem box_416 : Fills 14 7 8 12 0 34 28 :=
  @Fills.splitA 7 7 7 8 6 6 0 17 17 14 14 (box_397) (box_397)

private theorem box_417 : Fills 14 14 8 24 0 22 56 :=
  @Fills.splitB 14 7 7 8 12 12 0 0 22 28 28 (box_416) (box_416)

private theorem box_418 : Fills 14 14 15 45 0 41 35 :=
  @Fills.splitC 14 14 7 8 21 24 0 0 19 22 35 (box_415) (box_417)

private theorem box_419 : Fills 14 27 15 86 0 0 69 :=
  @Fills.splitB 14 13 14 15 41 45 0 0 0 34 35 (box_406) (box_418)

private theorem box_420 : Fills 14 27 27 155 0 0 0 :=
  @Fills.splitC 14 27 12 15 69 86 0 0 0 0 0 (box_374) (box_419)

private theorem box_421 : Fills 6 6 2 0 1 6 15 :=
  check_sound (decodeTree 16 63 29650045530879536945188237349413969958261960678798682485755481606626546800984115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_422 : Fills 6 6 4 3 3 6 12 :=
  check_sound (decodeTree 8 63 1882346549987696474856110756560126959577973578148778361173510909798911228832712492917510947985019452703770160788380801498773746406450949986427291729812229292714443347).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_423 : Fills 6 6 6 3 4 12 12 :=
  @Fills.splitC 6 6 2 4 0 3 1 3 6 6 12 (box_421) (box_422)

private theorem box_424 : Fills 8 6 6 4 3 16 16 :=
  @Fills.splitA 4 4 6 6 2 2 3 8 8 8 8 (box_268) (box_268)

private theorem box_425 : Fills 14 6 6 7 0 28 28 :=
  @Fills.splitA 6 8 6 6 3 4 0 12 16 12 16 (box_423) (box_424)

private theorem box_426 : Fills 4 6 3 2 2 3 8 :=
  check_sound (decodeTree 8 63 2043011648616339726201976070140152546220943348635032542378367991923433702448864288395833427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_427 : Fills 4 6 3 1 1 5 9 :=
  check_sound (decodeTree 8 63 14466492966179176444069357156915423773560523036701952845001607127201570843).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_428 : Fills 4 6 6 3 3 8 7 :=
  @Fills.splitC 4 6 3 3 2 1 2 1 3 5 7 (box_426) (box_427)

private theorem box_429 : Fills 7 6 6 3 3 14 16 :=
  @Fills.splitA 3 4 6 6 0 3 3 6 8 9 7 (box_342) (box_428)

private theorem box_430 : Fills 7 12 6 7 7 10 29 :=
  @Fills.splitB 7 6 6 6 4 3 4 3 10 13 16 (box_288) (box_429)

private theorem box_431 : Fills 14 12 6 14 0 21 56 :=
  @Fills.splitA 7 7 12 6 7 7 0 10 11 29 27 (box_430) (box_345.swap23)

private theorem box_432 : Fills 14 24 6 28 0 7 112 :=
  @Fills.splitB 14 12 12 6 14 14 0 0 7 56 56 (box_431) (box_431)

private theorem box_433 : Fills 14 30 6 35 0 0 140 :=
  @Fills.splitB 14 6 24 6 7 28 0 0 0 28 112 (box_425) (box_432)

private theorem box_434 : Fills 7 3 6 3 0 16 6 :=
  check_sound (decodeTree 8 63 535561457933116628803124483056947018810671639927172812367131054496974494699897887981392009764058).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_435 : Fills 3 4 6 0 4 9 4 :=
  check_sound (decodeTree 8 63 29715258255672250585833416379267860701563348919024594879187856324987494863593500).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_436 : Fills 7 4 6 1 3 18 10 :=
  @Fills.splitA 3 4 4 6 0 1 3 9 9 4 6 (box_435) (box_319.swap23)

private theorem box_437 : Fills 7 7 6 4 3 15 16 :=
  @Fills.splitB 7 3 4 6 3 1 0 3 15 6 10 (box_434) (box_436)

private theorem box_438 : Fills 7 7 12 8 7 29 12 :=
  @Fills.splitC 7 7 6 6 4 4 4 3 14 15 12 (box_321.swap23) (box_437)

private theorem box_439 : Fills 7 7 2 0 1 7 21 :=
  check_sound (decodeTree 8 63 2043004829418382547612408419635869047239532757848641849814928233160335290309184426915754523).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_440 : Fills 7 7 4 0 3 13 21 :=
  @Fills.splitC 7 7 2 2 0 0 2 1 6 7 21 (box_409.swap23) (box_439)

private theorem box_441 : Fills 7 7 8 7 5 15 14 :=
  @Fills.splitC 7 7 2 6 0 7 1 4 7 8 14 (box_439) (box_412.swap23)

private theorem box_442 : Fills 7 7 12 7 8 28 14 :=
  @Fills.splitC 7 7 4 8 0 7 3 5 13 15 14 (box_440) (box_441)

private theorem box_443 : Fills 14 7 12 15 0 57 26 :=
  @Fills.splitA 7 7 7 12 8 7 0 29 28 12 14 (box_438) (box_442)

private theorem box_444 : Fills 6 8 6 4 4 12 16 :=
  check_sound (decodeTree 16 63 92559986351111144098513875159156458284838507134990140412575877506831563985878158654401588171115452476885361792231967520115743849323530366749965166036196776926740447127901814739794086259092780668003647925996575149330396619331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_445 : Fills 6 4 2 0 1 5 11 :=
  check_sound (decodeTree 8 63 91611504950346247537435683694193563109360776210).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_446 : Fills 6 4 4 0 2 10 11 :=
  check_sound (decodeTree 8 63 662992972358834213327960593654472683968463865045608425855754529643780518661743328308687800660496034203671443851453687023122).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_447 : Fills 6 4 6 0 3 15 11 :=
  @Fills.splitC 6 4 2 4 0 0 1 2 5 10 11 (box_445) (box_446)

private theorem box_448 : Fills 6 8 6 3 6 12 17 :=
  @Fills.splitB 6 4 4 6 3 0 3 3 12 6 11 (box_422.swap23) (box_447)

private theorem box_449 : Fills 6 8 12 7 10 24 13 :=
  @Fills.splitC 6 8 6 6 4 3 4 6 12 12 13 (box_444) (box_448)

private theorem box_450 : Fills 8 4 6 2 2 18 12 :=
  @Fills.splitA 4 4 4 6 1 1 2 9 9 6 6 (box_319.swap23) (box_319.swap23)

private theorem box_451 : Fills 4 4 6 2 3 9 4 :=
  check_sound (decodeTree 8 63 84571212626027426988003896686943408216688548269960945497012964206504084772873248482883624690497083969783456100331761026140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_452 : Fills 8 4 6 3 2 17 10 :=
  @Fills.splitA 4 4 4 6 2 1 2 9 8 4 6 (box_451) (box_270.swap23)

private theorem box_453 : Fills 8 8 6 5 4 15 22 :=
  @Fills.splitB 8 4 4 6 2 3 2 2 15 12 10 (box_450) (box_452)

private theorem box_454 : Fills 4 4 6 1 4 11 4 :=
  check_sound (decodeTree 8 63 9647817529526334473374547412751227396729746654367273735231993731984038839834977198315417792135620650272301888084).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_455 : Fills 8 4 6 2 3 19 10 :=
  @Fills.splitA 4 4 4 6 1 1 3 11 8 4 6 (box_454) (box_270.swap23)

private theorem box_456 : Fills 4 4 6 2 1 8 6 :=
  check_sound (decodeTree 8 63 84571212623772821521633462087742587111028266710816464339765593690701155966751392900758587445615257543861500682652346867740).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_457 : Fills 4 4 6 1 2 10 6 :=
  check_sound (decodeTree 8 63 140394222828418925540966264274196357859992970284673943908700707957456354144553423636103466364130927188).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_458 : Fills 8 4 6 3 0 18 12 :=
  @Fills.splitA 4 4 4 6 2 1 0 8 10 6 6 (box_456) (box_457)

private theorem box_459 : Fills 8 8 6 5 3 16 22 :=
  @Fills.splitB 8 4 4 6 2 3 3 0 16 10 12 (box_455) (box_458)

private theorem box_460 : Fills 8 8 12 10 7 31 17 :=
  @Fills.splitC 8 8 6 6 5 5 4 3 15 16 17 (box_453) (box_459)

private theorem box_461 : Fills 14 8 12 17 0 55 30 :=
  @Fills.splitA 6 8 8 12 7 10 0 24 31 13 17 (box_449) (box_460)

private theorem box_462 : Fills 14 15 12 32 0 40 56 :=
  @Fills.splitB 14 7 8 12 15 17 0 0 40 26 30 (box_443) (box_461)

private theorem box_463 : Fills 6 6 2 0 2 5 15 :=
  check_sound (decodeTree 8 63 29729633084958164439963815391379873492523051087853520982509232328048001610760723).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_464 : Fills 6 6 6 3 5 11 12 :=
  @Fills.splitC 6 6 2 4 0 3 2 3 5 6 12 (box_463) (box_422)

private theorem box_465 : Fills 6 6 12 6 9 23 9 :=
  @Fills.splitC 6 6 6 6 3 3 4 5 12 11 9 (box_423) (box_464)

private theorem box_466 : Fills 4 6 4 3 3 4 6 :=
  check_sound (decodeTree 8 63 1228292369144767752614146957468606777821374460992899214726399015757667766328755087783721359400603851425741152851).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_467 : Fills 4 6 6 4 4 7 5 :=
  @Fills.splitC 4 6 2 4 1 3 1 3 3 4 5 (box_269) (box_466)

private theorem box_468 : Fills 8 6 6 5 3 14 15 :=
  @Fills.splitA 4 4 6 6 1 4 3 7 7 10 5 (box_287) (box_467)

private theorem box_469 : Fills 8 6 12 9 6 30 11 :=
  @Fills.splitC 8 6 6 6 4 5 3 3 16 14 11 (box_424) (box_468)

private theorem box_470 : Fills 14 6 12 15 0 53 20 :=
  @Fills.splitA 6 8 6 12 6 9 0 23 30 9 11 (box_465) (box_469)

private theorem box_471 : Fills 7 4 6 3 1 11 12 :=
  check_sound (decodeTree 8 63 7194523101247841540212211656716030052663940067781287932116308320214224196034196199670444185558739660060592258693985685355323765619343216034713433537755382442074).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_472 : Fills 3 5 6 1 9 3 6 :=
  check_sound (decodeTree 8 63 505116736987692172165765776447026173680145911507261112190261959281088436339804641797140).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_473 : Fills 4 5 6 3 7 7 3 :=
  check_sound (decodeTree 8 63 163918504771211456313368137344580269099193794154821425919796643143846191582023687414817122726935524669294056649383330972).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_474 : Fills 7 5 6 4 6 10 9 :=
  @Fills.splitA 3 4 5 6 1 3 6 3 7 6 3 (box_472) (box_473)

private theorem box_475 : Fills 7 9 6 7 7 7 21 :=
  @Fills.splitB 7 4 5 6 3 4 1 6 7 12 9 (box_471) (box_474)

private theorem box_476 : Fills 3 5 6 0 4 6 8 :=
  check_sound (decodeTree 8 63 5857692837652360778256310364126987604290808951836).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_477 : Fills 4 5 6 2 2 10 6 :=
  check_sound (decodeTree 8 63 5811689478589601237000072398345823795858758854654288864089775650118131222685858662127598881636436327617560747379013916090247594758748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_478 : Fills 7 5 6 2 2 16 14 :=
  @Fills.splitA 3 4 5 6 0 2 2 6 10 8 6 (box_476) (box_477)

private theorem box_479 : Fills 7 9 6 4 4 14 24 :=
  @Fills.splitB 7 4 5 6 2 2 2 2 14 10 14 (box_320.swap23) (box_478)

private theorem box_480 : Fills 7 9 12 11 11 21 17 :=
  @Fills.splitC 7 9 6 6 7 4 7 4 7 14 17 (box_475) (box_479)

private theorem box_481 : Fills 7 9 6 7 7 9 18 :=
  @Fills.splitB 7 4 5 6 2 5 4 3 9 9 9 (box_221) (box_239.swap23)

private theorem box_482 : Fills 7 4 6 2 0 18 11 :=
  check_sound (decodeTree 8 63 14785237343086863599285948427830879053372306986830369235679485187788110836775344931345434311636831729789166918286125751158197827681730649666739953296056101300769283674).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_483 : Fills 3 5 6 1 5 9 3 :=
  check_sound (decodeTree 8 63 432412479309081693262973954045959379572021981365994172217703323525660).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_484 : Fills 4 5 6 1 5 9 7 :=
  check_sound (decodeTree 8 63 1523499526675392426672146978791967633141598481194493899987950148036931869806873518869837976036177377053198779547433949125864319887941945372).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_485 : Fills 7 5 6 2 4 18 10 :=
  @Fills.splitA 3 4 5 6 1 1 4 9 9 3 7 (box_483) (box_484)

private theorem box_486 : Fills 7 9 6 4 4 16 21 :=
  @Fills.splitB 7 4 5 6 2 2 0 4 16 11 10 (box_482) (box_485)

private theorem box_487 : Fills 7 9 12 11 11 25 14 :=
  @Fills.splitC 7 9 6 6 7 4 7 4 9 16 14 (box_481) (box_486)

private theorem box_488 : Fills 14 9 12 22 0 46 31 :=
  @Fills.splitA 7 7 9 12 11 11 0 21 25 17 14 (box_480) (box_487)

private theorem box_489 : Fills 14 15 12 37 0 31 51 :=
  @Fills.splitB 14 6 9 12 15 22 0 0 31 20 31 (box_470) (box_488)

private theorem box_490 : Fills 14 15 24 69 0 71 19 :=
  @Fills.splitC 14 15 12 12 32 37 0 0 40 31 19 (box_462) (box_489)

private theorem box_491 : Fills 3 5 6 2 4 6 4 :=
  check_sound (decodeTree 8 63 432412479309081693262973960230931680685879926425747279244208575722588).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_492 : Fills 4 5 6 2 4 6 8 :=
  check_sound (decodeTree 8 63 5800598757350600982257345556430588281539738155357312249075873261006558989925781917491688997666044409265284125754611519681573170033756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_493 : Fills 7 5 6 4 2 12 12 :=
  @Fills.splitA 3 4 5 6 2 2 2 6 6 4 8 (box_491) (box_492)

private theorem box_494 : Fills 7 9 6 6 6 10 21 :=
  @Fills.splitB 7 4 5 6 2 4 4 2 10 9 12 (box_221) (box_493)

private theorem box_495 : Fills 7 9 6 7 4 10 20 :=
  @Fills.splitB 7 4 5 6 3 4 1 3 10 10 10 (box_379.swap23) (box_149.swap23)

private theorem box_496 : Fills 7 9 12 13 10 20 14 :=
  @Fills.splitC 7 9 6 6 6 7 6 4 10 10 14 (box_494) (box_495)

private theorem box_497 : Fills 7 9 6 6 9 9 19 :=
  @Fills.splitB 7 4 5 6 3 3 3 6 9 9 10 (box_369) (box_189)

private theorem box_498 : Fills 7 9 12 10 13 25 15 :=
  @Fills.splitC 7 9 6 6 4 6 4 9 16 9 15 (box_486) (box_497)

private theorem box_499 : Fills 14 9 12 23 0 45 29 :=
  @Fills.splitA 7 7 9 12 13 10 0 20 25 14 15 (box_496) (box_498)

private theorem box_500 : Fills 14 15 12 38 0 30 49 :=
  @Fills.splitB 14 6 9 12 15 23 0 0 30 20 29 (box_470) (box_499)

private theorem box_501 : Fills 7 4 6 4 0 15 8 :=
  check_sound (decodeTree 8 63 1886001063903793554746131378250956831257757018243682225913101325113118628781495564976237314668471382718513394400891570843490724610811829817063992108460672012933548698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_502 : Fills 7 8 6 5 3 14 18 :=
  @Fills.splitB 7 4 4 6 1 4 3 0 14 10 8 (box_436) (box_501)

private theorem box_503 : Fills 7 8 6 4 6 13 19 :=
  @Fills.splitB 7 4 4 6 3 1 1 5 13 10 9 (box_379.swap23) (box_331.swap23)

private theorem box_504 : Fills 7 8 12 9 9 27 14 :=
  @Fills.splitC 7 8 6 6 5 4 3 6 14 13 14 (box_502) (box_503)

private theorem box_505 : Fills 14 8 12 18 0 54 28 :=
  @Fills.splitA 7 7 8 12 9 9 0 27 27 14 14 (box_504) (box_504)

private theorem box_506 : Fills 14 15 12 33 0 39 54 :=
  @Fills.splitB 14 7 8 12 15 18 0 0 39 26 28 (box_443) (box_505)

private theorem box_507 : Fills 14 15 24 71 0 69 16 :=
  @Fills.splitC 14 15 12 12 38 33 0 0 30 39 16 (box_500) (box_506)

private theorem box_508 : Fills 14 30 24 140 0 0 35 :=
  @Fills.splitB 14 15 15 24 69 71 0 0 0 19 16 (box_490) (box_507)

private theorem box_509 : Fills 14 30 30 175 0 0 0 :=
  @Fills.splitC 14 30 6 24 35 140 0 0 0 0 0 (box_433) (box_508)

private theorem box_510 : Fills 7 7 3 1 3 7 21 :=
  check_sound (decodeTree 16 63 966429279172424435845237386879526600120687318698018102438710188993185223334523997366896865820007420308252273403086659906856073113103435213170602592609467055127948258119731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_511 : Fills 7 3 4 1 3 9 6 :=
  check_sound (decodeTree 8 63 260101045171478820983338954419963562700447036981930564384678602228595035967304202394941466).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_512 : Fills 7 4 4 1 1 9 14 :=
  check_sound (decodeTree 8 63 535561457933116635287481451929869528123507455941118468992149145079544001698954163319845843002970).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_513 : Fills 7 7 4 2 4 8 20 :=
  @Fills.splitB 7 3 4 4 1 1 3 1 8 6 14 (box_511) (box_512)

private theorem box_514 : Fills 7 7 7 3 7 15 19 :=
  @Fills.splitC 7 7 3 4 1 2 3 4 7 8 19 (box_510) (box_513)

private theorem box_515 : Fills 7 7 3 4 1 5 15 :=
  check_sound (decodeTree 8 63 820745212786728458048899668888497939243234934411927094461865540525967211717451891812792187107650935211658771659508658113232484034005415873128382165595).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_516 : Fills 7 3 4 1 0 12 9 :=
  check_sound (decodeTree 8 63 1538541045272823402344388947336476766691228048629065242).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_517 : Fills 7 7 4 3 2 10 16 :=
  @Fills.splitB 7 3 4 4 1 2 0 2 10 9 7 (box_516) (box_69)

private theorem box_518 : Fills 7 7 7 7 3 15 12 :=
  @Fills.splitC 7 7 3 4 4 3 1 2 5 10 12 (box_515) (box_517)

private theorem box_519 : Fills 14 7 7 10 0 30 31 :=
  @Fills.splitA 7 7 7 7 3 7 0 15 15 19 12 (box_514) (box_518)

private theorem box_520 : Fills 14 15 7 22 0 18 65 :=
  @Fills.splitB 14 7 8 7 10 12 0 0 18 31 34 (box_519) (box_416.swap23)

private theorem box_521 : Fills 7 4 4 1 1 10 13 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717580408738530228559935475157884094071521011683689143802963482531930).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_522 : Fills 7 7 4 2 3 9 20 :=
  @Fills.splitB 7 3 4 4 1 1 2 1 9 7 13 (box_7) (box_521)

private theorem box_523 : Fills 7 7 8 4 6 18 18 :=
  @Fills.splitC 7 7 4 4 2 2 3 3 9 9 18 (box_522) (box_522)

private theorem box_524 : Fills 7 7 8 6 4 20 13 :=
  @Fills.splitC 7 7 4 4 3 3 2 2 10 10 13 (box_517) (box_517)

private theorem box_525 : Fills 14 7 8 10 0 38 31 :=
  @Fills.splitA 7 7 7 8 4 6 0 18 20 18 13 (box_523) (box_524)

private theorem box_526 : Fills 7 8 4 3 3 9 20 :=
  @Fills.splitB 7 4 4 4 2 1 2 1 9 8 12 (box_13) (box_393.swap23)

private theorem box_527 : Fills 7 8 8 6 6 18 17 :=
  @Fills.splitC 7 8 4 4 3 3 3 3 9 9 17 (box_526) (box_526)

private theorem box_528 : Fills 14 8 8 12 0 36 34 :=
  @Fills.splitA 7 7 8 8 6 6 0 18 18 17 17 (box_527) (box_527)

private theorem box_529 : Fills 14 15 8 22 0 26 65 :=
  @Fills.splitB 14 7 8 8 10 12 0 0 26 31 34 (box_525) (box_528)

private theorem box_530 : Fills 14 15 15 44 0 44 43 :=
  @Fills.splitC 14 15 7 8 22 22 0 0 18 26 43 (box_520) (box_529)

private theorem box_531 : Fills 14 7 15 20 0 68 21 :=
  @Fills.splitC 14 7 7 8 10 10 0 0 30 38 21 (box_519) (box_525)

private theorem box_532 : Fills 3 5 7 0 4 6 9 :=
  check_sound (decodeTree 8 63 7793444936214354676100410162390304271054200936410915687121529696381399928502452072988).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_533 : Fills 4 5 7 1 3 13 7 :=
  check_sound (decodeTree 8 63 45560530134277385590550028135544799578031421949967904118320175904957027675311829337723942807225138608282129920690733460044694348747356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_534 : Fills 7 5 7 1 3 19 16 :=
  @Fills.splitA 3 4 5 7 0 1 3 6 13 9 7 (box_532) (box_533)

private theorem box_535 : Fills 7 9 7 6 6 14 21 :=
  @Fills.splitB 7 4 5 7 5 1 3 3 14 5 16 (box_396.swap23) (box_534)

private theorem box_536 : Fills 14 9 7 12 0 28 42 :=
  @Fills.splitA 7 7 9 7 6 6 0 14 14 21 21 (box_535) (box_535)

private theorem box_537 : Fills 7 4 8 2 2 22 11 :=
  @Fills.splitC 7 4 4 4 1 1 1 1 11 11 11 (box_393.swap23) (box_393.swap23)

private theorem box_538 : Fills 7 5 4 2 2 10 12 :=
  check_sound (decodeTree 8 63 820748284994323098380531985909638190908993675477925884340430604182253855284708731251949807326386308137580973828227026974617142906823979741972682885722).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_539 : Fills 7 5 8 4 4 20 10 :=
  @Fills.splitC 7 5 4 4 2 2 2 2 10 10 10 (box_538) (box_538)

private theorem box_540 : Fills 7 9 8 6 6 18 21 :=
  @Fills.splitB 7 4 5 8 2 4 2 4 18 11 10 (box_537) (box_539)

private theorem box_541 : Fills 14 9 8 12 0 36 42 :=
  @Fills.splitA 7 7 9 8 6 6 0 18 18 21 21 (box_540) (box_540)

private theorem box_542 : Fills 14 9 15 24 0 64 30 :=
  @Fills.splitC 14 9 7 8 12 12 0 0 28 36 30 (box_536) (box_541)

private theorem box_543 : Fills 14 16 15 44 0 44 51 :=
  @Fills.splitB 14 7 9 15 20 24 0 0 44 21 30 (box_531) (box_542)

private theorem box_544 : Fills 14 31 15 88 0 0 94 :=
  @Fills.splitB 14 15 16 15 44 44 0 0 0 43 51 (box_530) (box_543)

private theorem box_545 : Fills 7 3 4 0 1 14 9 :=
  check_sound (decodeTree 8 63 91611504950346246428241413355385923396522331162).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_546 : Fills 7 7 4 1 2 13 19 :=
  @Fills.splitB 7 3 4 4 0 1 1 1 13 9 10 (box_545) (box_521.swap23)

private theorem box_547 : Fills 7 7 4 5 2 6 15 :=
  @Fills.splitB 7 3 4 4 1 4 2 0 6 7 8 (box_7) (box_37.swap23)

private theorem box_548 : Fills 7 7 8 6 4 19 14 :=
  @Fills.splitC 7 7 4 4 1 5 2 2 13 6 14 (box_546) (box_547)

private theorem box_549 : Fills 14 7 8 10 0 37 32 :=
  @Fills.splitA 7 7 7 8 4 6 0 18 19 18 14 (box_523) (box_548)

private theorem box_550 : Fills 14 8 8 12 0 35 35 :=
  @Fills.splitA 7 7 8 8 6 6 0 18 17 17 18 (box_527) (box_527.swap23)

private theorem box_551 : Fills 14 15 8 22 0 25 67 :=
  @Fills.splitB 14 7 8 8 10 12 0 0 25 32 35 (box_549) (box_550)

private theorem box_552 : Fills 14 15 16 44 0 50 45 :=
  @Fills.splitC 14 15 8 8 22 22 0 0 25 25 45 (box_551) (box_551)

private theorem box_553 : Fills 7 4 4 1 4 8 10 :=
  check_sound (decodeTree 8 63 3130895791045468740051389997454306351720252473770461228984641297381815102886726728748204952142716073149953190993499877395172011216432576535873114).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_554 : Fills 7 8 4 3 6 6 21 :=
  @Fills.splitB 7 4 4 4 2 1 2 4 6 11 10 (box_69.swap23) (box_553)

private theorem box_555 : Fills 7 8 8 5 8 17 19 :=
  @Fills.splitC 7 8 4 4 2 3 2 6 11 6 19 (box_537.swap23) (box_554)

private theorem box_556 : Fills 7 4 4 2 1 11 9 :=
  check_sound (decodeTree 8 63 1228292369144767752614146957468606778715396051200459495632346762320434273166011184326493766941188306466954172954).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_557 : Fills 7 8 4 4 2 9 18 :=
  @Fills.splitB 7 4 4 4 2 2 1 1 9 9 9 (box_556) (box_556)

private theorem box_558 : Fills 7 4 4 2 1 10 10 :=
  check_sound (decodeTree 8 63 17874006431444544470492793443097715189147799555218945834095477208773655743977809734201851547761666074).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_559 : Fills 7 8 4 4 3 8 18 :=
  @Fills.splitB 7 4 4 4 2 2 2 1 8 8 10 (box_13) (box_558)

private theorem box_560 : Fills 7 8 8 8 5 17 14 :=
  @Fills.splitC 7 8 4 4 4 4 2 3 9 8 14 (box_557) (box_559)

private theorem box_561 : Fills 14 8 8 13 0 34 33 :=
  @Fills.splitA 7 7 8 8 5 8 0 17 17 19 14 (box_555) (box_560)

private theorem box_562 : Fills 14 16 8 25 0 22 68 :=
  @Fills.splitB 14 8 8 8 12 13 0 0 22 35 33 (box_550) (box_561)

private theorem box_563 : Fills 14 16 16 50 0 44 43 :=
  @Fills.splitC 14 16 8 8 25 25 0 0 22 22 43 (box_562) (box_562)

private theorem box_564 : Fills 14 31 16 94 0 0 88 :=
  @Fills.splitB 14 15 16 16 44 50 0 0 0 45 43 (box_552) (box_563)

private theorem box_565 : Fills 14 31 31 182 0 0 0 :=
  @Fills.splitC 14 31 15 16 88 94 0 0 0 0 0 (box_544) (box_564)

private theorem box_566 : Fills 4 4 4 0 3 6 7 :=
  check_sound (decodeTree 8 63 29729633088786463497043795379901927328759500128230662214110275827998948401493011).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_567 : Fills 4 9 4 1 6 5 15 :=
  @Fills.splitB 4 4 5 4 0 1 3 3 5 7 8 (box_566) (box_204)

private theorem box_568 : Fills 4 4 5 1 4 7 5 :=
  check_sound (decodeTree 8 63 140394691458467564404209304189224917159521281162499056150573193330483623611036736863198980453882770452).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_569 : Fills 4 9 5 2 6 6 14 :=
  @Fills.splitB 4 4 5 5 1 1 4 2 6 5 9 (box_568) (box_163.swap23)

private theorem box_570 : Fills 4 9 9 3 12 11 13 :=
  @Fills.splitC 4 9 4 5 1 2 6 6 5 6 13 (box_567) (box_569)

private theorem box_571 : Fills 5 5 4 2 1 7 9 :=
  check_sound (decodeTree 8 63 8961548029595961715328987786925442944891984924096459080515117272390456494672845547995238549500950328914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_572 : Fills 5 9 4 4 3 5 14 :=
  @Fills.splitB 5 4 5 4 2 2 2 1 5 5 9 (box_206.swap13.swap12) (box_571)

private theorem box_573 : Fills 5 4 5 2 2 9 6 :=
  check_sound (decodeTree 8 63 130630418102166759611225159873375112660206867976460727149357912528757951739663907424918123092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_574 : Fills 5 5 5 0 4 11 10 :=
  check_sound (decodeTree 8 63 173715015953529190631009982771095021179575036193283077122673989655993617264458677494548387101718694170842962709766093507324920852).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_575 : Fills 5 9 5 2 6 9 16 :=
  @Fills.splitB 5 4 5 5 2 0 2 4 9 6 10 (box_573) (box_574)

private theorem box_576 : Fills 5 9 9 6 9 14 12 :=
  @Fills.splitC 5 9 4 5 4 2 3 6 5 9 12 (box_572) (box_575)

private theorem box_577 : Fills 10 9 9 12 3 28 24 :=
  @Fills.splitA 5 5 9 9 6 6 3 14 14 12 12 (box_576) (box_576)

private theorem box_578 : Fills 14 9 9 15 0 39 37 :=
  @Fills.splitA 4 10 9 9 3 12 0 11 28 13 24 (box_570) (box_577)

private theorem box_579 : Fills 7 9 4 4 3 7 24 :=
  @Fills.splitB 7 4 5 4 2 2 2 1 7 9 15 (box_8) (box_383.swap23)

private theorem box_580 : Fills 3 6 5 0 3 6 9 :=
  check_sound (decodeTree 8 63 22345332843693066958917263756783405339652627).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_581 : Fills 4 6 5 1 2 9 9 :=
  check_sound (decodeTree 8 63 1523499526675392426672146978791967632021721838129482909020641069539869217666941619790744835396524439214210728946184685050642284537197518875).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_582 : Fills 7 6 5 1 2 15 18 :=
  @Fills.splitA 3 4 6 5 0 1 2 6 9 9 9 (box_580) (box_581)

private theorem box_583 : Fills 7 9 5 2 3 14 26 :=
  @Fills.splitB 7 3 6 5 1 1 1 2 14 8 18 (box_356) (box_582)

private theorem box_584 : Fills 7 9 9 6 6 21 22 :=
  @Fills.splitC 7 9 4 5 4 2 3 3 7 14 22 (box_579) (box_583)

private theorem box_585 : Fills 14 9 9 12 0 42 44 :=
  @Fills.splitA 7 7 9 9 6 6 0 21 21 22 22 (box_584) (box_584)

private theorem box_586 : Fills 14 18 9 27 0 27 81 :=
  @Fills.splitB 14 9 9 9 15 12 0 0 27 37 44 (box_578) (box_585)

private theorem box_587 : Fills 14 18 18 54 0 54 54 :=
  @Fills.splitC 14 18 9 9 27 27 0 0 27 27 54 (box_586) (box_586)

private theorem box_588 : Fills 14 36 18 108 0 0 108 :=
  @Fills.splitB 14 18 18 18 54 54 0 0 0 54 54 (box_587) (box_587)

private theorem box_589 : Fills 14 36 36 216 0 0 0 :=
  @Fills.splitC 14 36 18 18 108 108 0 0 0 0 0 (box_588) (box_588)

private theorem box_590 : Fills 2 9 4 1 3 3 7 :=
  check_sound (decodeTree 8 63 260107844190116119381540415533400280504567153456152344285834977422745600309091617766785571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_591 : Fills 2 9 5 1 7 3 7 :=
  check_sound (decodeTree 8 63 1228324565352745463206600113595570401530323035012557318337032157810062579988230527204765163841095858440582612003).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_592 : Fills 2 9 9 2 10 6 6 :=
  @Fills.splitC 2 9 4 5 1 1 3 7 3 3 6 (box_590) (box_591)

private theorem box_593 : Fills 2 9 4 1 4 3 7 :=
  check_sound (decodeTree 8 63 2043011646719202136134229021779195437633433511826731506734161342799744572794964937651401763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_594 : Fills 2 9 9 2 11 6 6 :=
  @Fills.splitC 2 9 4 5 1 1 4 7 3 3 6 (box_593) (box_591)

private theorem box_595 : Fills 2 18 9 4 21 4 12 :=
  @Fills.splitB 2 9 9 9 2 2 10 11 4 6 6 (box_592) (box_594)

private theorem box_596 : Fills 2 18 18 8 42 8 8 :=
  @Fills.splitC 2 18 9 9 4 4 21 21 4 4 8 (box_595) (box_595)

private theorem box_597 : Fills 2 8 8 1 8 6 6 :=
  check_sound (decodeTree 8 63 1885951709656457419656921832852878847582305611245646127564850911723748717169712544726725461922283374434004940468547201040095732929294620246297978398680492920429200420).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_598 : Fills 2 8 4 1 2 3 6 :=
  check_sound (decodeTree 8 63 3784968093996488878857072014359334059911270724943590948808602182191438449229859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_599 : Fills 2 8 6 1 7 4 6 :=
  check_sound (decodeTree 8 63 84571212624824968598853970345290978904186675659732948252939991552436263997485355768104190103893795574158292931777605024291).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_600 : Fills 2 8 10 2 9 7 5 :=
  @Fills.splitC 2 8 4 6 1 1 2 7 3 4 5 (box_598) (box_599)

private theorem box_601 : Fills 2 8 18 3 17 13 4 :=
  @Fills.splitC 2 8 8 10 1 2 8 9 6 7 4 (box_597) (box_600)

private theorem box_602 : Fills 2 11 2 1 2 1 8 :=
  check_sound (decodeTree 8 63 3057553014500463185619784150887495020847524081156651).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_603 : Fills 2 11 2 0 2 2 9 :=
  check_sound (decodeTree 8 63 24009640487276287420987809912708128390634973017260587).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_604 : Fills 2 11 4 4 4 0 5 :=
  check_sound (decodeTree 8 63 1228324565334884339600016432533898848914245861013601022429062751537815475320203835847468317567285629678722327723).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_605 : Fills 2 5 10 0 10 8 4 :=
  check_sound (decodeTree 8 63 662833794084482827575481394996560417370467310196856412979395923390800538440759022783700166287127882500188741424164905830956).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_606 : Fills 2 6 10 0 11 8 5 :=
  check_sound (decodeTree 8 63 215153520422910661559599944187941233879733789782634444320542077873276090467547785800076518875050501871482170025083708503616826096803048530357414333250124324).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_607 : Fills 2 11 10 0 21 8 9 :=
  @Fills.splitB 2 5 6 10 0 0 10 11 8 4 5 (box_605) (box_606)

private theorem box_608 : Fills 2 11 14 4 25 8 5 :=
  @Fills.splitC 2 11 4 10 4 0 4 21 0 8 5 (box_604) (box_607)

private theorem box_609 : Fills 2 11 16 4 27 10 5 :=
  @Fills.splitC 2 11 2 14 0 4 2 25 2 8 5 (box_603) (box_608)

private theorem box_610 : Fills 2 11 18 5 29 11 4 :=
  @Fills.splitC 2 11 2 16 1 4 2 27 1 10 4 (box_602) (box_609)

private theorem box_611 : Fills 2 19 18 8 46 8 8 :=
  @Fills.splitB 2 8 11 18 3 5 17 29 8 4 4 (box_601) (box_610)

private theorem box_612 : Fills 2 37 18 16 88 0 16 :=
  @Fills.splitB 2 18 19 18 8 8 42 46 0 8 8 (box_596) (box_611)

private theorem box_613 : Fills 2 2 19 2 3 14 0 :=
  check_sound (decodeTree 16 63 2720908950578591066707012946503608071511786829265013544117643677897835262147574996909723883468411035899319209821865318447255956).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_614 : Fills 2 14 8 2 15 5 10 :=
  @Fills.splitB 2 6 8 8 1 1 7 8 5 4 6 (box_599.swap23) (box_597)

private theorem box_615 : Fills 2 10 5 1 10 3 7 :=
  check_sound (decodeTree 8 63 84409821393015303492555500467885757520613212603110346105328227525695471108986595186659607152377008258546430902269467314731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_616 : Fills 2 10 6 2 11 3 6 :=
  check_sound (decodeTree 8 63 27444209403714302165563594213059388095022668294340937032412217661171394046518128124850278700533876822864717099612204037322061525953309742016694153699273315).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_617 : Fills 2 10 11 3 21 6 5 :=
  @Fills.splitC 2 10 5 6 1 2 10 11 3 3 5 (box_615) (box_616)

private theorem box_618 : Fills 2 12 11 3 23 6 7 :=
  @Fills.splitB 2 2 10 11 0 3 2 21 6 2 5 (box_603.swap23) (box_617)

private theorem box_619 : Fills 2 14 11 3 25 6 9 :=
  @Fills.splitB 2 2 12 11 0 3 2 23 6 2 7 (box_603.swap23) (box_618)

private theorem box_620 : Fills 2 14 19 5 40 11 7 :=
  @Fills.splitC 2 14 8 11 2 3 15 25 5 6 7 (box_614) (box_619)

private theorem box_621 : Fills 2 17 2 2 3 0 12 :=
  check_sound (decodeTree 16 63 9664261904768518760674803090179982770520218750700783618033109255380533024643951994054872778654579948179722473859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_622 : Fills 2 7 7 0 7 6 6 :=
  check_sound (decodeTree 8 63 662995185316292492681779864873965415302319574921908590034309758601707707168870611917601955509424915439698638433100531343892).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_623 : Fills 2 5 7 0 6 6 4 :=
  check_sound (decodeTree 8 63 7791573804789701251474114963118004499147804252295862400453195464601417833880834648092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_624 : Fills 2 5 7 1 6 5 3 :=
  check_sound (decodeTree 8 63 992232681999649503255998289235688325899380315613374076071852030515252835662604904476).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_625 : Fills 2 10 7 1 12 5 7 :=
  @Fills.splitB 2 5 5 7 0 1 6 6 5 4 3 (box_623) (box_624)

private theorem box_626 : Fills 2 17 7 1 19 5 13 :=
  @Fills.splitB 2 7 10 7 0 1 7 12 5 6 7 (box_622) (box_625)

private theorem box_627 : Fills 2 8 4 0 6 3 7 :=
  check_sound (decodeTree 8 63 29729633081507383209154574377897708369963315643554004351821207938366300056339491).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_628 : Fills 2 8 10 1 13 7 6 :=
  @Fills.splitC 2 8 4 6 0 1 6 7 3 4 6 (box_627) (box_599)

private theorem box_629 : Fills 2 9 2 0 2 2 7 :=
  check_sound (decodeTree 8 63 349386253034409163505120258362408073540131).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_630 : Fills 2 4 8 0 8 6 3 :=
  check_sound (decodeTree 8 63 29729633081507383209154574377897708369963315643543308549881708465814876801611812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_631 : Fills 2 5 8 1 9 5 3 :=
  check_sound (decodeTree 8 63 17874474947482888440887835049575688168856888384000505780947233290583296169337186470926380490602169380).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_632 : Fills 2 9 8 1 17 5 6 :=
  @Fills.splitB 2 4 5 8 0 1 8 9 5 3 3 (box_630) (box_631)

private theorem box_633 : Fills 2 9 10 1 19 7 6 :=
  @Fills.splitC 2 9 2 8 0 1 2 17 2 5 6 (box_629) (box_632)

private theorem box_634 : Fills 2 17 10 2 32 6 12 :=
  @Fills.splitB 2 8 9 10 1 1 13 19 6 6 6 (box_628) (box_633)

private theorem box_635 : Fills 2 17 17 3 51 11 11 :=
  @Fills.splitC 2 17 7 10 1 2 19 32 5 6 11 (box_626) (box_634)

private theorem box_636 : Fills 2 17 19 5 54 11 9 :=
  @Fills.splitC 2 17 2 17 2 3 3 51 0 11 9 (box_621) (box_635)

private theorem box_637 : Fills 2 31 19 10 94 6 16 :=
  @Fills.splitB 2 14 17 19 5 5 40 54 6 7 9 (box_620) (box_636)

private theorem box_638 : Fills 2 33 19 12 97 4 16 :=
  @Fills.splitB 2 2 31 19 2 10 3 94 4 0 16 (box_613) (box_637)

private theorem box_639 : Fills 2 35 19 14 100 2 16 :=
  @Fills.splitB 2 2 33 19 2 12 3 97 2 0 16 (box_613) (box_638)

private theorem box_640 : Fills 2 37 19 16 103 0 16 :=
  @Fills.splitB 2 2 35 19 2 14 3 100 0 0 16 (box_613) (box_639)

private theorem box_641 : Fills 2 37 37 32 191 0 0 :=
  @Fills.splitC 2 37 18 19 16 16 88 103 0 0 0 (box_612) (box_640)

private theorem box_642 : Fills 6 4 6 3 2 12 7 :=
  check_sound (decodeTree 8 63 8976853977785801969611604675118786984115010555642279883389996377015246194420498502697315430229219299996).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_643 : Fills 6 8 6 3 5 12 18 :=
  @Fills.splitB 6 4 4 6 3 0 2 3 12 7 11 (box_642) (box_447)

private theorem box_644 : Fills 12 8 6 6 2 24 36 :=
  @Fills.splitA 6 6 8 6 3 3 2 12 12 18 18 (box_643) (box_643)

private theorem box_645 : Fills 12 8 12 12 4 48 30 :=
  @Fills.splitC 12 8 6 6 6 6 2 2 24 24 30 (box_644) (box_644)

private theorem box_646 : Fills 6 4 6 1 2 16 9 :=
  check_sound (decodeTree 16 63 186116351649499741664704839784172149615068512491573586322664355175435628676229261147517346482885713357172716272138321843713572310555889716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_647 : Fills 6 6 6 3 3 14 11 :=
  check_sound (decodeTree 8 63 45549591497555050559508725803187855502623408005354601888591240489787254087748900506907272268289715393123506248329844730758458896143068).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_648 : Fills 6 10 6 4 5 13 20 :=
  @Fills.splitB 6 4 6 6 1 3 2 3 13 9 11 (box_646) (box_647)

private theorem box_649 : Fills 6 5 2 0 2 4 14 :=
  check_sound (decodeTree 8 63 432412479309081648303552494512419836508828232654486214213919797015578).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_650 : Fills 6 5 4 1 0 11 13 :=
  check_sound (decodeTree 8 63 173799629723653356897544968168429563820005127874853889169505621989011876049270169955240846512771853993143923893530090268458075730).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_651 : Fills 6 5 6 1 2 15 13 :=
  @Fills.splitC 6 5 2 4 0 1 2 0 4 11 13 (box_649) (box_650)

private theorem box_652 : Fills 6 5 6 4 2 12 8 :=
  check_sound (decodeTree 8 63 3129371524467895648617616086754076774043254825591322066994458416451596249111294984287575596470832747544951316717357690196586374802340748662235804).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_653 : Fills 6 10 6 5 4 11 21 :=
  @Fills.splitB 6 5 5 6 1 4 2 2 11 13 8 (box_651) (box_652)

private theorem box_654 : Fills 12 10 6 9 0 24 41 :=
  @Fills.splitA 6 6 10 6 4 5 0 13 11 20 21 (box_648) (box_653)

private theorem box_655 : Fills 6 5 6 2 5 12 10 :=
  check_sound (decodeTree 8 63 14778039199593876264235540246864951603351890577719251807990337394108371720223158704323216548111557700233089386101782178919409098199415807735246619127313743611693983772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_656 : Fills 6 10 6 4 10 10 20 :=
  @Fills.splitB 6 5 5 6 2 2 5 5 10 10 10 (box_655) (box_655)

private theorem box_657 : Fills 6 4 6 2 4 11 8 :=
  check_sound (decodeTree 8 63 321997912506606474913379506707681468581041458733385250933054888484022023631937291084213021843266152518074351802479196).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_658 : Fills 6 6 3 3 2 3 13 :=
  check_sound (decodeTree 8 63 130630915423743105269141758482265256730960670913913830359329330729562661362994153897769644763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_659 : Fills 6 6 3 0 3 7 16 :=
  check_sound (decodeTree 8 63 29729732324634662014010654787260649029942446459398783026779375586762433321858075).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_660 : Fills 6 6 6 3 5 10 13 :=
  @Fills.splitC 6 6 3 3 3 0 2 3 3 7 13 (box_658) (box_659)

private theorem box_661 : Fills 6 10 6 5 9 8 21 :=
  @Fills.splitB 6 4 6 6 2 3 4 5 8 8 13 (box_657) (box_660)

private theorem box_662 : Fills 12 10 6 9 5 18 41 :=
  @Fills.splitA 6 6 10 6 4 5 5 10 8 20 21 (box_656) (box_661)

private theorem box_663 : Fills 12 10 12 18 5 42 32 :=
  @Fills.splitC 12 10 6 6 9 9 0 5 24 18 32 (box_654) (box_662)

private theorem box_664 : Fills 12 18 12 30 9 30 62 :=
  @Fills.splitB 12 8 10 12 12 18 4 5 30 30 32 (box_645) (box_663)

private theorem box_665 : Fills 6 4 6 1 2 13 11 :=
  check_sound (decodeTree 16 63 4563832981003720908997177875724996443409354336344755687165582321600109237819193071076446935146017913441589684378786101964207755899763256278803633177038263701815576548955580350288125413777014836).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_666 : Fills 6 5 2 1 3 1 13 :=
  check_sound (decodeTree 16 63 2046487061028965823153022239902655648250263275940882563946864569866110719001612583817510962).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_667 : Fills 6 5 6 2 3 12 12 :=
  @Fills.splitC 6 5 2 4 1 1 3 0 1 11 12 (box_666) (box_650)

private theorem box_668 : Fills 6 9 6 3 5 11 23 :=
  @Fills.splitB 6 4 5 6 1 2 2 3 11 11 12 (box_665) (box_667)

private theorem box_669 : Fills 6 4 6 2 2 14 8 :=
  check_sound (decodeTree 8 63 1900922770468849346849067743905564896756998244043107816751222988043330096724800092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_670 : Fills 6 5 6 1 3 15 12 :=
  check_sound (decodeTree 16 63 4563693746435235319158038662987893992308217255801769083825404199768132816301405082133744358060951738956061889167569744713855031424037343030786845053269487731227362227520142082231273786872238132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_671 : Fills 6 9 6 3 5 13 20 :=
  @Fills.splitB 6 4 5 6 2 1 2 3 13 8 12 (box_669) (box_670)

private theorem box_672 : Fills 12 9 6 6 2 24 43 :=
  @Fills.splitA 6 6 9 6 3 3 2 11 13 23 20 (box_668) (box_671)

private theorem box_673 : Fills 12 9 12 12 4 48 37 :=
  @Fills.splitC 12 9 6 6 6 6 2 2 24 24 37 (box_672) (box_672)

private theorem box_674 : Fills 12 19 12 30 9 30 69 :=
  @Fills.splitB 12 9 10 12 12 18 4 5 30 37 32 (box_673) (box_663)

private theorem box_675 : Fills 12 37 12 60 18 0 131 :=
  @Fills.splitB 12 18 19 12 30 30 9 9 0 62 69 (box_664) (box_674)

private theorem box_676 : Fills 6 4 6 0 4 12 12 :=
  check_sound (decodeTree 8 63 1900930687422015372069069020376684246904033305617892291648489891772169058297668636).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_677 : Fills 6 5 6 3 4 9 11 :=
  check_sound (decodeTree 8 63 215049489728168649227823397982087890432411106937326540742468205111049247085249121674513196004744714502579571540676217232949880491713240709287256901569819356).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_678 : Fills 6 9 6 3 8 9 23 :=
  @Fills.splitB 6 4 5 6 0 3 4 4 9 12 11 (box_676) (box_677)

private theorem box_679 : Fills 6 9 6 6 5 10 15 :=
  @Fills.splitB 6 4 5 6 2 4 2 3 10 8 7 (box_669) (box_257.swap23)

private theorem box_680 : Fills 12 9 6 9 2 19 38 :=
  @Fills.splitA 6 6 9 6 3 6 2 9 10 23 15 (box_678) (box_679)

private theorem box_681 : Fills 6 4 2 1 1 3 10 :=
  check_sound (decodeTree 8 63 801519171587202915554336797396554949952339240480053777434).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_682 : Fills 6 4 4 1 0 11 10 :=
  check_sound (decodeTree 8 63 9647817529526334473374547412751464539055717666601190385779327208469152044494275106477688958367626005052350150226).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_683 : Fills 6 4 6 2 1 14 9 :=
  @Fills.splitC 6 4 2 4 1 1 1 0 3 11 9 (box_681) (box_682)

private theorem box_684 : Fills 6 9 6 3 3 13 22 :=
  @Fills.splitB 6 4 5 6 2 1 1 2 13 9 13 (box_683) (box_651)

private theorem box_685 : Fills 6 4 6 0 1 18 11 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798060223772363886918311849899733633894572348848941157276381030129816355551199122306454414406077623775603865586800938759668108924763185683734461358428581992948689793393097048099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_686 : Fills 6 5 6 3 2 15 8 :=
  check_sound (decodeTree 16 63 57602795191456304943309114998386844659000178085431702205419250703218091712106660396997329712418723094956288284276077242612170278191315101457706309093111435427709748).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_687 : Fills 6 9 6 3 3 15 19 :=
  @Fills.splitB 6 4 5 6 0 3 1 2 15 11 8 (box_685) (box_686)

private theorem box_688 : Fills 12 9 6 6 0 28 41 :=
  @Fills.splitA 6 6 9 6 3 3 0 13 15 22 19 (box_684) (box_687)

private theorem box_689 : Fills 12 9 12 15 2 47 32 :=
  @Fills.splitC 12 9 6 6 9 6 2 0 19 28 32 (box_680) (box_688)

private theorem box_690 : Fills 12 18 12 30 4 32 64 :=
  @Fills.splitB 12 9 9 12 15 15 2 2 32 32 32 (box_689) (box_689)

private theorem box_691 : Fills 5 5 2 1 0 4 10 :=
  check_sound (decodeTree 8 63 85094931257288890049724842437539090451).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_692 : Fills 5 5 7 1 4 14 10 :=
  @Fills.splitC 5 5 2 5 1 0 0 4 4 10 10 (box_691) (box_574.swap23)

private theorem box_693 : Fills 5 9 7 4 7 11 15 :=
  @Fills.splitB 5 4 5 7 3 1 3 4 11 5 10 (box_231.swap13) (box_692)

private theorem box_694 : Fills 7 9 7 6 5 14 22 :=
  @Fills.splitB 7 4 5 7 5 1 2 3 14 6 16 (box_547.swap23) (box_534)

private theorem box_695 : Fills 12 9 7 10 1 25 37 :=
  @Fills.splitA 5 7 9 7 4 6 1 11 14 15 22 (box_693) (box_694)

private theorem box_696 : Fills 12 9 13 16 1 53 31 :=
  @Fills.splitC 12 9 6 7 6 10 0 1 28 25 31 (box_688) (box_695)

private theorem box_697 : Fills 12 18 13 32 2 37 62 :=
  @Fills.splitB 12 9 9 13 16 16 1 1 37 31 31 (box_696) (box_696)

private theorem box_698 : Fills 12 18 25 62 6 69 32 :=
  @Fills.splitC 12 18 12 13 30 32 4 2 32 37 32 (box_690) (box_697)

private theorem box_699 : Fills 6 6 6 3 3 13 12 :=
  check_sound (decodeTree 16 63 92559991866763078442026922647710093473478516574603583657037705580631917269751967153114945882875178645218505986560961418161824074988608663053278788394507355754027242014364728712223333554252181371593455073745368111640045031460).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_700 : Fills 12 6 6 6 0 27 23 :=
  @Fills.splitA 6 6 6 6 3 3 0 14 13 11 12 (box_647) (box_699)

private theorem box_701 : Fills 12 6 6 6 1 25 23 :=
  @Fills.splitA 6 6 6 6 3 3 1 12 13 12 11 (box_423) (box_258.swap23)

private theorem box_702 : Fills 12 6 12 12 1 52 17 :=
  @Fills.splitC 12 6 6 6 6 6 0 1 27 25 17 (box_700) (box_701)

private theorem box_703 : Fills 6 5 5 2 2 12 10 :=
  check_sound (decodeTree 8 63 140325872369237564228157995955714154652240124001138793085371694242055869787739730590684603312964787290).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_704 : Fills 12 5 5 4 0 24 20 :=
  @Fills.splitA 6 6 5 5 2 2 0 12 12 10 10 (box_703) (box_703)

private theorem box_705 : Fills 6 5 3 2 1 6 10 :=
  check_sound (decodeTree 8 63 432412479309081693262973960230931680685879926425747279244208575731290).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_706 : Fills 6 5 4 1 3 9 11 :=
  check_sound (decodeTree 8 63 321997912511193472145359780100780153748131127095190977712387907844556090525553762662580924331769736824891387041937434).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_707 : Fills 6 5 7 3 4 15 9 :=
  @Fills.splitC 6 5 3 4 2 1 1 3 6 9 9 (box_705) (box_706)

private theorem box_708 : Fills 12 5 7 6 1 30 18 :=
  @Fills.splitA 6 6 5 7 3 3 1 15 15 9 9 (box_707) (box_707)

private theorem box_709 : Fills 12 5 12 10 1 54 14 :=
  @Fills.splitC 12 5 5 7 4 6 0 1 24 30 14 (box_704) (box_708)

private theorem box_710 : Fills 6 4 6 1 1 16 10 :=
  check_sound (decodeTree 8 63 14785237343086863599285948427830879053372306986830369235679485187788110836775344939844847857323154436946277748305059340432328836800717263902808855161877790601335362068).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_711 : Fills 6 8 6 2 2 15 20 :=
  @Fills.splitB 6 4 4 6 1 1 1 1 15 10 10 (box_710) (box_710)

private theorem box_712 : Fills 12 8 6 4 0 30 40 :=
  @Fills.splitA 6 6 8 6 2 2 0 15 15 20 20 (box_711) (box_711)

private theorem box_713 : Fills 6 4 6 0 2 15 12 :=
  check_sound (decodeTree 16 63 14745657481808645582104547005283577799527547724407811065908697047499506185233198003271173009303862567538617055337003711042712327667242559822048024113351603358966284340).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_714 : Fills 6 8 6 3 4 12 19 :=
  @Fills.splitB 6 4 4 6 3 0 2 2 12 7 12 (box_642) (box_713)

private theorem box_715 : Fills 12 8 6 6 1 24 38 :=
  @Fills.splitA 6 6 8 6 3 3 1 12 12 19 19 (box_714) (box_714)

private theorem box_716 : Fills 12 8 12 10 1 54 34 :=
  @Fills.splitC 12 8 6 6 4 6 0 1 30 24 34 (box_712) (box_715)

private theorem box_717 : Fills 12 13 12 20 2 44 48 :=
  @Fills.splitB 12 5 8 12 10 10 1 1 44 14 34 (box_709) (box_716)

private theorem box_718 : Fills 12 19 12 32 3 32 65 :=
  @Fills.splitB 12 6 13 12 12 20 1 2 32 17 48 (box_702) (box_717)

private theorem box_719 : Fills 6 9 6 3 6 11 22 :=
  @Fills.splitB 6 4 5 6 1 2 3 3 11 10 12 (box_263) (box_667)

private theorem box_720 : Fills 6 4 6 3 1 15 6 :=
  check_sound (decodeTree 8 63 398614108463917287633560667216569324535466026435364804470414261215798058702173586488276413144201509559198652055969406360209550616784430460387924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_721 : Fills 6 9 6 6 3 12 14 :=
  @Fills.splitB 6 4 5 6 3 3 1 2 12 6 8 (box_720) (box_686)

private theorem box_722 : Fills 12 9 6 9 0 23 36 :=
  @Fills.splitA 6 6 9 6 3 6 0 11 12 22 14 (box_719) (box_721)

private theorem box_723 : Fills 6 4 3 0 0 9 12 :=
  check_sound (decodeTree 16 63 18350789702623908523216865444116885809411085967974851080348387413488307547218997188931992133350696423010354).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_724 : Fills 6 4 4 1 2 7 11 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433338902863597483747176386573133859664978).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_725 : Fills 6 4 7 1 2 16 11 :=
  @Fills.splitC 6 4 3 4 0 1 0 2 9 7 11 (box_723) (box_724)

private theorem box_726 : Fills 6 9 7 4 8 13 19 :=
  @Fills.splitB 6 4 5 7 1 3 2 6 13 11 8 (box_725) (box_261.swap23)

private theorem box_727 : Fills 6 4 7 2 3 16 8 :=
  check_sound (decodeTree 8 63 14785237344990765855311046709479583693555189495457907890945999432083538252082409815938292607388566688750939643978657012859052179397519138363411368295589468336003314268).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_728 : Fills 6 9 7 5 7 13 17 :=
  @Fills.splitB 6 4 5 7 2 3 3 4 13 8 9 (box_727) (box_707)

private theorem box_729 : Fills 12 9 7 9 3 26 36 :=
  @Fills.splitA 6 6 9 7 4 5 3 13 13 19 17 (box_726) (box_728)

private theorem box_730 : Fills 12 9 13 18 3 49 27 :=
  @Fills.splitC 12 9 6 7 9 9 0 3 23 26 27 (box_722) (box_729)

private theorem box_731 : Fills 6 4 5 0 1 16 10 :=
  check_sound (decodeTree 8 63 140360113799689924713035636651365626301399545776631873115394284421227985147074382561041451488998420500).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_732 : Fills 6 6 5 6 0 10 6 :=
  check_sound (decodeTree 8 63 14778039199593876264235582844966630724388399504094782112795592277945648268371673623342134475417759436604945500643295235260023858667921682982635685909171649012954902747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_733 : Fills 6 10 5 6 1 10 16 :=
  @Fills.splitB 6 4 6 5 0 6 1 0 10 10 6 (box_731) (box_732)

private theorem box_734 : Fills 6 4 5 0 1 11 14 :=
  check_sound (decodeTree 16 63 186116362656227880967426411542949943172703354343614867801234496301809228988053032306585030052794798334425234389655132363280307952069967908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_735 : Fills 6 6 5 1 5 10 15 :=
  check_sound (decodeTree 16 63 4563694001381471871453576419800130229472351593814447391064094997820655629181674262526396608221139305195979747807110379274807572333430331899903731781543797103987057027108931563811040680278040627).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_736 : Fills 6 10 5 1 6 10 29 :=
  @Fills.splitB 6 4 6 5 0 1 1 5 10 14 15 (box_734) (box_735)

private theorem box_737 : Fills 12 10 5 7 0 20 45 :=
  @Fills.splitA 6 6 10 5 6 1 0 10 10 16 29 (box_733) (box_736)

private theorem box_738 : Fills 6 5 4 2 0 10 11 :=
  check_sound (decodeTree 8 63 401849639847245994420073985586283327403846711498058154765338).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_739 : Fills 6 5 4 1 4 7 12 :=
  check_sound (decodeTree 8 63 662992972340755724247569136358188695807188470539952540602361766958595287310484019724949415449905678313600023078743698954778).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_740 : Fills 6 5 8 3 4 17 10 :=
  @Fills.splitC 6 5 4 4 2 1 0 4 10 7 10 (box_738) (box_739)

private theorem box_741 : Fills 6 10 8 6 8 14 20 :=
  @Fills.splitB 6 5 5 8 3 3 4 4 14 10 10 (box_740) (box_740)

private theorem box_742 : Fills 12 10 8 12 2 28 40 :=
  @Fills.splitA 6 6 10 8 6 6 2 14 14 20 20 (box_741) (box_741)

private theorem box_743 : Fills 12 10 13 19 2 48 33 :=
  @Fills.splitC 12 10 5 8 7 12 0 2 20 28 33 (box_737) (box_742)

private theorem box_744 : Fills 12 19 13 37 5 30 60 :=
  @Fills.splitB 12 9 10 13 18 19 3 2 30 27 33 (box_730) (box_743)

private theorem box_745 : Fills 12 19 25 69 8 62 28 :=
  @Fills.splitC 12 19 12 13 32 37 3 5 32 30 28 (box_718) (box_744)

private theorem box_746 : Fills 12 37 25 131 14 0 60 :=
  @Fills.splitB 12 18 19 25 62 69 6 8 0 32 28 (box_698) (box_745)

private theorem box_747 : Fills 12 37 37 191 32 0 0 :=
  @Fills.splitC 12 37 12 25 60 131 18 14 0 0 0 (box_675) (box_746)

private theorem box_748 : Fills 14 37 37 223 0 0 0 :=
  @Fills.splitA 2 12 37 37 32 191 0 0 0 0 0 (box_641) (box_747)

private theorem box_749 : Fills 7 6 4 0 2 13 19 :=
  check_sound (decodeTree 16 63 966429225168932117203562109789309828394912677277294887220099379412212015933825945678545196763983112972964785626196807957267418741282971700652251806439819626569462962540594).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_750 : Fills 7 10 4 1 3 12 30 :=
  @Fills.splitB 7 4 6 4 1 0 1 2 12 11 19 (box_393) (box_749)

private theorem box_751 : Fills 7 4 7 2 2 20 10 :=
  @Fills.splitC 7 4 3 4 1 1 1 1 8 12 10 (box_334.swap23) (box_393)

private theorem box_752 : Fills 7 6 7 3 2 19 16 :=
  @Fills.splitC 7 6 3 4 3 0 0 2 6 13 16 (box_434.swap23) (box_749)

private theorem box_753 : Fills 7 10 7 5 4 17 26 :=
  @Fills.splitB 7 4 6 7 2 3 2 2 17 10 16 (box_751) (box_752)

private theorem box_754 : Fills 7 10 11 6 7 29 25 :=
  @Fills.splitC 7 10 4 7 1 5 3 4 12 17 25 (box_750) (box_753)

private theorem box_755 : Fills 7 5 3 1 3 7 12 :=
  check_sound (decodeTree 8 63 2385337126943394637433332998529364399921212362773909017384853045613372409571936754264944850528257144668153370).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_756 : Fills 7 5 3 1 0 7 19 :=
  check_sound (decodeTree 8 63 29729633084471124716826625729064300400874422082089529519595492138599178203415634).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_757 : Fills 7 10 3 2 3 6 31 :=
  @Fills.splitB 7 5 5 3 1 1 3 0 6 12 19 (box_755) (box_756)

private theorem box_758 : Fills 7 4 4 0 0 14 14 :=
  check_sound (decodeTree 8 63 140394222846752187891399312738097628567698247741573684389653065215920893188882712930441236882039401498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_759 : Fills 7 4 8 1 1 24 13 :=
  @Fills.splitC 7 4 4 4 0 1 0 1 14 10 13 (box_758) (box_521)

private theorem box_760 : Fills 7 6 8 4 2 21 15 :=
  @Fills.splitC 7 6 4 4 0 4 2 0 13 8 15 (box_749) (box_501.swap23)

private theorem box_761 : Fills 7 10 8 5 3 20 28 :=
  @Fills.splitB 7 4 6 8 1 4 1 2 20 13 15 (box_759) (box_760)

private theorem box_762 : Fills 7 10 11 7 6 26 26 :=
  @Fills.splitC 7 10 3 8 2 5 3 3 6 20 26 (box_757) (box_761)

private theorem box_763 : Fills 14 10 11 13 0 55 51 :=
  @Fills.splitA 7 7 10 11 6 7 0 29 26 25 26 (box_754) (box_762)

private theorem box_764 : Fills 7 6 11 5 5 29 13 :=
  @Fills.splitC 7 6 5 6 2 3 2 3 14 15 13 (box_478.swap23) (box_344)

private theorem box_765 : Fills 7 12 11 10 10 24 26 :=
  @Fills.splitB 7 6 6 11 5 5 5 5 24 13 13 (box_764) (box_764)

private theorem box_766 : Fills 14 12 11 20 0 48 52 :=
  @Fills.splitA 7 7 12 11 10 10 0 24 24 26 26 (box_765) (box_765)

private theorem box_767 : Fills 14 22 11 33 0 35 103 :=
  @Fills.splitB 14 10 12 11 13 20 0 0 35 51 52 (box_763) (box_766)

private theorem box_768 : Fills 3 8 5 1 3 4 13 :=
  check_sound (decodeTree 16 63 215520242266987210514544571884104567236728559143267791811155004850817190218107520230066066131175152018534188834073336539823794764781716026241892958845009987).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_769 : Fills 4 8 5 2 2 9 10 :=
  check_sound (decodeTree 8 63 1886001063903793554746131378250956831257757018243682225913395464193861726679529874876200869791585116450587624356854231385665599151421039310194486129721893096134431331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_770 : Fills 7 8 5 3 1 13 23 :=
  @Fills.splitA 3 4 8 5 1 2 1 4 9 13 10 (box_768) (box_769)

private theorem box_771 : Fills 7 11 5 4 2 12 31 :=
  @Fills.splitB 7 3 8 5 1 3 1 1 12 8 23 (box_356) (box_770)

private theorem box_772 : Fills 3 6 6 1 4 7 7 :=
  check_sound (decodeTree 8 63 260107842292979448075183389609079650683257149669282385439367559012617211953737141312139796).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_773 : Fills 4 6 6 1 4 9 10 :=
  check_sound (decodeTree 8 63 215153520447883984573119909837339879635376967306975518186734617705872149000920358707464579246036743501535229907552587592211907516881126227570410252149568532).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_774 : Fills 7 6 6 2 3 16 17 :=
  @Fills.splitA 3 4 6 6 1 1 3 7 9 7 10 (box_772) (box_773)

private theorem box_775 : Fills 7 11 6 4 5 14 31 :=
  @Fills.splitB 7 5 6 6 2 2 2 3 14 14 17 (box_478) (box_774)

private theorem box_776 : Fills 7 11 11 8 7 26 27 :=
  @Fills.splitC 7 11 5 6 4 4 2 5 12 14 27 (box_771) (box_775)

private theorem box_777 : Fills 7 5 5 1 1 15 16 :=
  check_sound (decodeTree 16 63 1168271343540227401243074421972943435968040021968404501195768426004442037128451743424351711889797885792033811199378281747848403181697780910007827845046772889585172509738496800368273689410816991282).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_778 : Fills 7 11 5 3 3 13 32 :=
  @Fills.splitB 7 5 6 5 1 2 1 2 13 16 16 (box_777) (box_478.swap23)

private theorem box_779 : Fills 7 11 11 7 8 27 28 :=
  @Fills.splitC 7 11 5 6 3 4 3 5 13 14 28 (box_778) (box_775)

private theorem box_780 : Fills 14 11 11 15 0 53 55 :=
  @Fills.splitA 7 7 11 11 8 7 0 26 27 27 28 (box_776) (box_779)

private theorem box_781 : Fills 14 23 11 35 0 33 107 :=
  @Fills.splitB 14 11 12 11 15 20 0 0 33 55 52 (box_780) (box_766)

private theorem box_782 : Fills 14 45 11 68 0 0 210 :=
  @Fills.splitB 14 22 23 11 33 35 0 0 0 103 107 (box_767) (box_781)

private theorem box_783 : Fills 7 5 4 1 1 11 16 :=
  check_sound (decodeTree 8 63 1228324565319577923254020511221050540050732193260389935665709736849572063749769677104099536596717270810594241562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_784 : Fills 7 5 8 2 2 22 15 :=
  @Fills.splitC 7 5 4 4 1 1 1 1 11 11 15 (box_783) (box_783)

private theorem box_785 : Fills 7 10 8 6 6 18 25 :=
  @Fills.splitB 7 5 5 8 2 4 2 4 18 15 10 (box_784) (box_539)

private theorem box_786 : Fills 14 10 8 12 0 36 50 :=
  @Fills.splitA 7 7 10 8 6 6 0 18 18 25 25 (box_785) (box_785)

private theorem box_787 : Fills 7 4 9 2 0 27 12 :=
  @Fills.splitC 7 4 4 5 0 2 0 0 14 13 12 (box_758) (box_111)

private theorem box_788 : Fills 3 6 5 1 4 6 6 :=
  check_sound (decodeTree 8 63 497467745081909093653218015720855537916833242495668660461349127051559244424202353779731).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_789 : Fills 7 6 5 3 2 13 14 :=
  @Fills.splitA 3 4 6 5 1 2 2 6 7 6 8 (box_788) (box_210.swap23)

private theorem box_790 : Fills 7 6 9 6 3 23 11 :=
  @Fills.splitC 7 6 4 5 3 3 1 2 10 13 11 (box_379) (box_789)

private theorem box_791 : Fills 7 10 9 8 3 21 23 :=
  @Fills.splitB 7 4 6 9 2 6 0 3 21 12 11 (box_787) (box_790)

private theorem box_792 : Fills 3 5 4 0 0 8 5 :=
  check_sound (decodeTree 8 63 863985335881596877910718283665437305964662118661867140210615040745491).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_793 : Fills 4 5 4 0 0 8 10 :=
  check_sound (decodeTree 8 63 140394691328097261918594695229996292027837594339353065053177137134154953116511876357997885471630966803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_794 : Fills 7 5 4 0 0 16 15 :=
  @Fills.splitA 3 4 5 4 0 0 0 8 8 5 10 (box_792) (box_793)

private theorem box_795 : Fills 2 5 5 1 5 2 4 :=
  check_sound (decodeTree 8 63 5847701449642470121046614607260096818373011808276).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_796 : Fills 5 5 5 0 6 9 10 :=
  check_sound (decodeTree 8 63 42391832955694370713625159872767880487197029854424749259645758684437369317111103711379665819736126298995849974024402935333908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_797 : Fills 7 5 5 1 5 11 14 :=
  @Fills.splitA 2 5 5 5 1 0 5 2 9 4 10 (box_795) (box_796)

private theorem box_798 : Fills 7 5 9 1 5 27 14 :=
  @Fills.splitC 7 5 4 5 0 1 0 5 16 11 14 (box_794) (box_797)

private theorem box_799 : Fills 7 10 9 3 8 25 28 :=
  @Fills.splitB 7 5 5 9 2 1 3 5 25 14 14 (box_583.swap23) (box_798)

private theorem box_800 : Fills 14 10 9 11 0 46 51 :=
  @Fills.splitA 7 7 10 9 8 3 0 21 25 23 28 (box_791) (box_799)

private theorem box_801 : Fills 14 10 17 23 0 82 39 :=
  @Fills.splitC 14 10 8 9 12 11 0 0 36 46 39 (box_786) (box_800)

private theorem box_802 : Fills 7 5 8 3 5 19 12 :=
  @Fills.splitC 7 5 4 4 2 1 0 5 12 7 12 (box_111.swap23) (box_242)

private theorem box_803 : Fills 3 6 4 1 3 2 10 :=
  check_sound (decodeTree 8 63 24015486516126356231227365932161492348919607787520076).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_804 : Fills 7 6 4 2 2 8 19 :=
  @Fills.splitA 3 4 6 4 1 1 2 2 6 10 9 (box_803) (box_319)

private theorem box_805 : Fills 3 6 4 0 2 5 9 :=
  check_sound (decodeTree 8 63 24003714533209577392167260634594727395999881598971924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_806 : Fills 4 6 4 1 1 6 11 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260246825067366323506293890673661721085705142665391725858206393876591141335123).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_807 : Fills 7 6 4 1 1 11 20 :=
  @Fills.splitA 3 4 6 4 0 1 1 5 6 9 11 (box_805) (box_806)

private theorem box_808 : Fills 7 6 8 3 3 19 18 :=
  @Fills.splitC 7 6 4 4 2 1 2 1 8 11 18 (box_804) (box_807)

private theorem box_809 : Fills 7 11 8 6 8 16 30 :=
  @Fills.splitB 7 5 6 8 3 3 5 3 16 12 18 (box_802) (box_808)

private theorem box_810 : Fills 4 6 4 1 3 8 6 :=
  check_sound (decodeTree 8 63 19267447949827807637145023363169593700680243268978111055224791668531194369858160840480123856606326384231306633299).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_811 : Fills 7 6 4 2 2 12 13 :=
  @Fills.splitA 3 4 6 4 1 1 2 4 8 7 6 (box_318) (box_810)

private theorem box_812 : Fills 7 6 8 5 5 21 10 :=
  @Fills.splitC 7 6 4 4 2 3 2 3 12 9 10 (box_811) (box_369.swap23)

private theorem box_813 : Fills 7 11 8 8 6 18 23 :=
  @Fills.splitB 7 5 6 8 3 5 1 5 18 13 10 (box_770.swap23) (box_812)

private theorem box_814 : Fills 14 11 8 14 0 34 53 :=
  @Fills.splitA 7 7 11 8 6 8 0 16 18 30 23 (box_809) (box_813)

private theorem box_815 : Fills 7 2 9 0 1 28 7 :=
  check_sound (decodeTree 16 63 3433446519709180349782817340836255226844499664134347090701572572138364178543252537221580264505578754521686069933513128012647701346331765604475473928565686340).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_816 : Fills 7 3 9 3 0 25 7 :=
  check_sound (decodeTree 16 63 21551435590197119106643884364350899779163055145184535119446285800970968881109226821144696140922587687937285233085194840245518487220185192873387165281031017920572907222506224521265996227474206351525884464731068825924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_817 : Fills 7 5 9 3 1 25 14 :=
  @Fills.splitB 7 2 3 9 0 3 1 0 25 7 7 (box_815) (box_816)

private theorem box_818 : Fills 4 6 4 0 4 8 8 :=
  check_sound (decodeTree 8 63 662833794083255420507337376963602453667655432744315390642813746368944511357931804436047923967415142398962075645198885078043).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_819 : Fills 7 6 4 0 4 12 17 :=
  @Fills.splitA 3 4 6 4 0 0 4 4 8 9 8 (box_435.swap23) (box_818)

private theorem box_820 : Fills 7 6 9 3 6 25 14 :=
  @Fills.splitC 7 6 4 5 0 3 4 2 12 13 14 (box_819) (box_789)

private theorem box_821 : Fills 7 11 9 6 7 22 28 :=
  @Fills.splitB 7 5 6 9 3 3 1 6 22 14 14 (box_817) (box_820)

private theorem box_822 : Fills 7 2 9 1 0 28 6 :=
  check_sound (decodeTree 16 63 3433446519709180349782817340836255226844499664134347090701572572138364178543252537221580264505578754521686069933513128012647701346331765604475473928565686340).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_823 : Fills 7 3 4 0 0 16 9 :=
  check_sound (decodeTree 16 63 727060581206660751222716495940810802504986481314764082917516443308656206940561378536745729613601746244338219763557031543897270325051442).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_824 : Fills 7 3 5 0 3 13 9 :=
  check_sound (decodeTree 8 63 505116918488525317078065521365810557224076262260430936715344649305645761552720992026138).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_825 : Fills 7 3 9 0 3 29 9 :=
  @Fills.splitC 7 3 4 5 0 0 0 3 16 13 9 (box_823) (box_824)

private theorem box_826 : Fills 7 5 9 1 3 28 15 :=
  @Fills.splitB 7 2 3 9 1 0 0 3 28 6 9 (box_822) (box_825)

private theorem box_827 : Fills 7 11 9 7 6 22 26 :=
  @Fills.splitB 7 5 6 9 1 6 3 3 22 15 11 (box_826) (box_790)

private theorem box_828 : Fills 14 11 9 13 0 44 54 :=
  @Fills.splitA 7 7 11 9 6 7 0 22 22 28 26 (box_821) (box_827)

private theorem box_829 : Fills 14 11 17 27 0 78 40 :=
  @Fills.splitC 14 11 8 9 14 13 0 0 34 44 40 (box_814) (box_828)

private theorem box_830 : Fills 14 21 17 50 0 55 79 :=
  @Fills.splitB 14 10 11 17 23 27 0 0 55 39 40 (box_801) (box_829)

private theorem box_831 : Fills 14 21 34 100 0 110 29 :=
  @Fills.splitC 14 21 17 17 50 50 0 0 55 55 29 (box_830) (box_830)

private theorem box_832 : Fills 7 4 3 0 2 7 14 :=
  check_sound (decodeTree 8 63 29729732321230981705622632142832498239558127116170553100716634233241331514861082).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_833 : Fills 7 4 7 0 2 21 14 :=
  @Fills.splitC 7 4 3 4 0 0 2 0 7 14 14 (box_832) (box_758)

private theorem box_834 : Fills 7 3 7 0 2 21 10 :=
  check_sound (decodeTree 16 63 3433446327850234486335167744135453504914771475403529479652135378119842946055094483299957634962923280322476072144530101467215991350215107297113539022984314899).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_835 : Fills 7 6 3 3 3 4 13 :=
  check_sound (decodeTree 16 63 14799643513931795392627395125155406931998676800542942634356169397066490206440311387726022055998743931416823151406157384379189084231911298102266616168591370521868247090).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_836 : Fills 7 6 4 4 0 10 12 :=
  check_sound (decodeTree 8 63 1520592160646910572805912587579373158687988604269034259671936586228051392613893375282287819598274452220579997703089928255333389255876401306).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_837 : Fills 7 6 7 7 3 14 9 :=
  @Fills.splitC 7 6 3 4 3 4 3 0 4 10 9 (box_835) (box_836)

private theorem box_838 : Fills 7 9 7 7 5 14 19 :=
  @Fills.splitB 7 3 6 7 0 7 2 3 14 10 9 (box_834) (box_837)

private theorem box_839 : Fills 7 13 7 7 7 14 33 :=
  @Fills.splitB 7 4 9 7 0 7 2 5 14 14 19 (box_833) (box_838)

private theorem box_840 : Fills 7 7 3 3 2 4 20 :=
  check_sound (decodeTree 16 63 1284604853822222673408991592254166378734154519932556992264471036932242601806328881376029512032636758215453564766724606131165656001116018112883995975631644539070944658548166463316130813265348660125911644442931).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_841 : Fills 7 7 4 0 2 13 23 :=
  check_sound (decodeTree 16 63 16213991859371810619661477485350965481904383287819468218587246829864634029117239597053219331871845706699832368844399105609594253984952533343730169443031044875995219126543454568467).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_842 : Fills 7 7 7 3 4 17 20 :=
  @Fills.splitC 7 7 3 4 3 0 2 2 4 13 20 (box_840) (box_841)

private theorem box_843 : Fills 7 13 7 7 7 13 35 :=
  @Fills.splitB 7 6 7 7 4 3 3 4 13 15 20 (box_437.swap23) (box_842)

private theorem box_844 : Fills 14 13 7 14 0 27 68 :=
  @Fills.splitA 7 7 13 7 7 7 0 14 13 33 35 (box_839) (box_843)

private theorem box_845 : Fills 7 6 10 2 4 30 17 :=
  @Fills.splitC 7 6 5 5 1 1 2 2 15 15 17 (box_582) (box_582)

private theorem box_846 : Fills 7 7 4 2 1 11 20 :=
  @Fills.splitB 7 3 4 4 1 1 0 1 11 9 11 (box_516) (box_393)

private theorem box_847 : Fills 7 7 10 5 3 27 17 :=
  @Fills.splitC 7 7 4 6 2 3 1 2 11 16 17 (box_846) (box_752.swap23)

private theorem box_848 : Fills 7 13 10 7 7 25 34 :=
  @Fills.splitB 7 6 7 10 2 5 4 3 25 17 17 (box_845) (box_847)

private theorem box_849 : Fills 14 13 10 14 0 50 68 :=
  @Fills.splitA 7 7 13 10 7 7 0 25 25 34 34 (box_848) (box_848)

private theorem box_850 : Fills 14 13 17 28 0 77 54 :=
  @Fills.splitC 14 13 7 10 14 14 0 0 27 50 54 (box_844) (box_849)

private theorem box_851 : Fills 14 24 17 55 0 50 94 :=
  @Fills.splitB 14 11 13 17 27 28 0 0 50 40 54 (box_829) (box_850)

private theorem box_852 : Fills 14 24 34 110 0 100 39 :=
  @Fills.splitC 14 24 17 17 55 55 0 0 50 50 39 (box_851) (box_851)

private theorem box_853 : Fills 14 45 34 210 0 0 68 :=
  @Fills.splitB 14 21 24 34 100 110 0 0 0 29 39 (box_831) (box_852)

private theorem box_854 : Fills 14 45 45 278 0 0 0 :=
  @Fills.splitC 14 45 11 34 68 210 0 0 0 0 0 (box_782) (box_853)

private theorem box_855 : Fills 7 11 7 5 7 15 30 :=
  @Fills.splitB 7 5 6 7 1 4 3 4 15 16 14 (box_534) (box_321)

private theorem box_856 : Fills 7 3 7 0 1 21 11 :=
  check_sound (decodeTree 8 63 535561458003052474561307192757025255921294715043902130659613442173539487062783480094201243254795).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_857 : Fills 7 8 7 7 4 14 16 :=
  @Fills.splitB 7 2 6 7 0 7 1 3 14 7 9 (box_439.swap23) (box_837)

private theorem box_858 : Fills 7 11 7 7 5 14 27 :=
  @Fills.splitB 7 3 8 7 0 7 1 4 14 11 16 (box_856) (box_857)

private theorem box_859 : Fills 14 11 7 12 0 29 57 :=
  @Fills.splitA 7 7 11 7 5 7 0 15 14 30 27 (box_855) (box_858)

private theorem box_860 : Fills 7 5 3 2 3 5 11 :=
  check_sound (decodeTree 8 63 7793444936426839928127066899670046583302385672155043029327069656507374806452287419994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_861 : Fills 7 5 5 2 0 18 11 :=
  check_sound (decodeTree 8 63 820545754316738207936127184444830661537821911988025328437268891123222554387479667943717166445205553600359577457724657489872351628974777069893810009746).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_862 : Fills 7 5 8 4 3 23 9 :=
  @Fills.splitC 7 5 3 5 2 2 3 0 5 18 9 (box_860) (box_861)

private theorem box_863 : Fills 3 6 8 0 2 11 9 :=
  check_sound (decodeTree 8 63 7789650722746929691786086822157705118385137503473020613929811594012911002440056823844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_864 : Fills 4 6 4 0 1 8 11 :=
  check_sound (decodeTree 8 63 535561457933116628803124483056947018861575012139949116168121373380309486741799726258298542514203).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_865 : Fills 4 6 8 0 2 16 11 :=
  @Fills.splitC 4 6 4 4 0 0 1 1 8 8 11 (box_864) (box_864)

private theorem box_866 : Fills 7 6 8 0 2 27 20 :=
  @Fills.splitA 3 4 6 8 0 0 2 11 16 9 11 (box_863) (box_865)

private theorem box_867 : Fills 7 11 8 4 5 23 29 :=
  @Fills.splitB 7 5 6 8 4 0 3 2 23 9 20 (box_862) (box_866)

private theorem box_868 : Fills 3 5 8 3 2 8 4 :=
  check_sound (decodeTree 8 63 1897681609867408843384399517067090819445540764205960511693956346551728610753495204).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_869 : Fills 4 5 4 0 1 8 9 :=
  check_sound (decodeTree 8 63 113409550037224441833533077449093630862337865352252976714990440474892451859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_870 : Fills 4 5 8 1 4 13 8 :=
  @Fills.splitC 4 5 4 4 0 1 1 3 8 5 8 (box_869) (box_204)

private theorem box_871 : Fills 7 5 8 4 1 21 12 :=
  @Fills.splitA 3 4 5 8 3 1 1 8 13 4 8 (box_868) (box_870)

private theorem box_872 : Fills 7 6 2 0 2 5 20 :=
  check_sound (decodeTree 16 63 2583037927833266118110876477682005805703138519311740052824149012178875114250180737782706958630782262112827214208884613170).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_873 : Fills 3 6 6 0 2 8 9 :=
  check_sound (decodeTree 8 63 432412479309081648303552493204243995971466224729929973210052792266772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_874 : Fills 4 6 6 1 1 11 10 :=
  check_sound (decodeTree 8 63 56401204464290098569053453255413015435829458669147915005437129201968354096624285917836048231037109988280217888283867644689406061260952186914821858628521383800916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_875 : Fills 7 6 6 1 1 19 19 :=
  @Fills.splitA 3 4 6 6 0 1 1 8 11 9 10 (box_873) (box_874)

private theorem box_876 : Fills 7 6 8 1 3 24 19 :=
  @Fills.splitC 7 6 2 6 0 1 2 1 5 19 19 (box_872) (box_875)

private theorem box_877 : Fills 7 11 8 5 4 20 31 :=
  @Fills.splitB 7 5 6 8 4 1 1 3 20 12 19 (box_871) (box_876)

private theorem box_878 : Fills 14 11 8 9 0 43 60 :=
  @Fills.splitA 7 7 11 8 4 5 0 23 20 29 31 (box_867) (box_877)

private theorem box_879 : Fills 14 11 15 21 0 72 48 :=
  @Fills.splitC 14 11 7 8 12 9 0 0 29 43 48 (box_859) (box_878)

private theorem box_880 : Fills 7 6 3 1 1 9 17 :=
  check_sound (decodeTree 8 63 535561457933116635287481452739773887710963771636089033411826664668162295272765980399596146125338).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_881 : Fills 7 6 7 3 3 19 15 :=
  @Fills.splitC 7 6 3 4 1 2 1 2 9 10 15 (box_880) (box_320)

private theorem box_882 : Fills 7 12 7 6 6 16 30 :=
  @Fills.splitB 7 6 6 7 3 3 3 3 16 15 15 (box_881) (box_881)

private theorem box_883 : Fills 7 6 3 0 3 8 19 :=
  check_sound (decodeTree 16 63 12198051734380877371488489977389894839414772540453693577787144907563838454550147733215648648534480045301871535708570496763075517867974993719346).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_884 : Fills 3 6 4 1 2 4 8 :=
  check_sound (decodeTree 8 63 801519171587202915554336844301077655701375426308992545299).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_885 : Fills 7 6 4 3 0 10 16 :=
  @Fills.splitA 3 4 6 4 1 2 0 4 6 8 8 (box_884) (box_456.swap23)

private theorem box_886 : Fills 7 6 7 3 3 18 16 :=
  @Fills.splitC 7 6 3 4 0 3 3 0 8 10 16 (box_883) (box_885)

private theorem box_887 : Fills 7 12 7 6 6 15 32 :=
  @Fills.splitB 7 6 6 7 3 3 3 3 15 16 16 (box_886) (box_886)

private theorem box_888 : Fills 14 12 7 12 0 31 62 :=
  @Fills.splitA 7 7 12 7 6 6 0 16 15 30 32 (box_882) (box_887)

private theorem box_889 : Fills 4 6 4 0 4 6 11 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469080017627723808011211513931489040174563859).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_890 : Fills 7 6 4 0 4 10 20 :=
  @Fills.splitA 3 4 6 4 0 0 4 4 6 9 11 (box_435.swap23) (box_889)

private theorem box_891 : Fills 7 6 8 2 4 21 18 :=
  @Fills.splitC 7 6 4 4 2 0 0 4 11 10 18 (box_482.swap23) (box_890)

private theorem box_892 : Fills 4 6 4 1 3 5 11 :=
  check_sound (decodeTree 8 63 84409821390736047502393855939321809540496527214523622174254907305366115712284186111022137609119975664238587073175252263963).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_893 : Fills 7 6 4 2 2 9 18 :=
  @Fills.splitA 3 4 6 4 1 1 2 4 5 7 11 (box_318) (box_892)

private theorem box_894 : Fills 7 6 4 2 1 10 18 :=
  check_sound (decodeTree 16 63 361584101106900516270244500689774274427087378596292154905351819836929348421920047635843112867702125364165159466599966461921869367646273082559193245895435354021424771425715406086646509375340517849494112332348175531868963122).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_895 : Fills 7 6 8 4 3 19 16 :=
  @Fills.splitC 7 6 4 4 2 2 2 1 9 10 16 (box_893) (box_894)

private theorem box_896 : Fills 7 12 8 6 7 17 34 :=
  @Fills.splitB 7 6 6 8 2 4 4 3 17 18 16 (box_891) (box_895)

private theorem box_897 : Fills 7 6 2 2 0 4 17 :=
  check_sound (decodeTree 8 63 801498168438887435371935565433808237145901595498031998042).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_898 : Fills 7 6 6 1 1 20 18 :=
  @Fills.splitA 3 4 6 6 0 1 1 9 11 8 10 (box_873.swap23) (box_874)

private theorem box_899 : Fills 7 6 8 3 1 24 16 :=
  @Fills.splitC 7 6 2 6 2 1 0 1 4 20 16 (box_897) (box_898)

private theorem box_900 : Fills 7 6 4 2 3 11 13 :=
  check_sound (decodeTree 8 63 14781638212051222572152949490533923347232184811177936972801742231416368243247338041380887519276078337965687337472201062995762881339650779851680957600760546709579094618).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_901 : Fills 7 6 8 4 5 23 11 :=
  @Fills.splitC 7 6 4 4 2 2 2 3 12 11 11 (box_811) (box_900)

private theorem box_902 : Fills 7 12 8 7 6 20 27 :=
  @Fills.splitB 7 6 6 8 3 4 1 5 20 16 11 (box_899) (box_901)

private theorem box_903 : Fills 14 12 8 13 0 37 61 :=
  @Fills.splitA 7 7 12 8 6 7 0 17 20 34 27 (box_896) (box_902)

private theorem box_904 : Fills 14 12 15 25 0 68 49 :=
  @Fills.splitC 14 12 7 8 12 13 0 0 31 37 49 (box_888) (box_903)

private theorem box_905 : Fills 14 23 15 46 0 47 97 :=
  @Fills.splitB 14 11 12 15 21 25 0 0 47 48 49 (box_879) (box_904)

private theorem box_906 : Fills 7 12 2 2 1 5 32 :=
  check_sound (decodeTree 32 63 277274336332369209521370688218212001013121950928485985032949387337426983677103466955809266103226912975638967256209747526253140230025245924557894043727120327131445059296919312478467141346838013706514215728319683588229501400927608709238135304475225687082217992529550767342748867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_907 : Fills 7 12 2 1 2 5 38 :=
  check_sound (decodeTree 32 63 277274336332369209521370688218212001013121950928485985032949387337426983677103466955809266103226783425953194318653662730276913921027650626315987609613415473179975275176950551496381962212547635764228735139069645705353773008624159388860391856602965428312849792176482629616435395).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_908 : Fills 14 12 2 3 0 10 70 :=
  @Fills.splitA 7 7 12 2 2 1 0 5 5 32 38 (box_906) (box_907)

private theorem box_909 : Fills 4 6 5 1 4 6 11 :=
  check_sound (decodeTree 8 63 35245106601927218659645186129491152148218561542402844266182180360890882977023052789464545685547027).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_910 : Fills 7 6 5 2 3 12 17 :=
  @Fills.splitA 3 4 6 5 1 1 3 6 6 6 11 (box_788) (box_909)

private theorem box_911 : Fills 3 6 5 1 3 4 9 :=
  check_sound (decodeTree 8 63 2042016998404901376464710542029018504364047180929815788939643151913858660149661632958193691).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_912 : Fills 4 6 5 0 4 9 10 :=
  check_sound (decodeTree 8 63 173799629723653359001839113374839343090337634929649063771638786158118084321484052906656682822017460130818504651226450382912366099).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_913 : Fills 7 6 5 1 3 13 19 :=
  @Fills.splitA 3 4 6 5 1 0 3 4 9 9 10 (box_911) (box_912)

private theorem box_914 : Fills 7 12 5 3 6 11 36 :=
  @Fills.splitB 7 6 6 5 2 1 3 3 11 17 19 (box_910) (box_913)

private theorem box_915 : Fills 7 12 8 7 7 16 32 :=
  @Fills.splitB 7 6 6 8 5 2 3 4 16 14 18 (box_502.swap23) (box_891)

private theorem box_916 : Fills 7 12 13 10 13 27 29 :=
  @Fills.splitC 7 12 5 8 3 7 6 7 11 16 29 (box_914) (box_915)

private theorem box_917 : Fills 7 12 6 6 6 13 28 :=
  @Fills.splitB 7 6 6 6 3 3 3 3 13 14 14 (box_429.swap23) (box_429.swap23)

private theorem box_918 : Fills 7 6 4 3 0 12 13 :=
  check_sound (decodeTree 16 63 4806262007991289015559064589478281480423464384394770161360899999359793457552503596191790253486716407678837121388151619902587162443750965133442360812861470350043829847117936489909901260009483263295794).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_919 : Fills 7 6 7 5 2 19 11 :=
  @Fills.splitC 7 6 3 4 2 3 2 0 7 12 11 (box_25.swap23) (box_918)

private theorem box_920 : Fills 7 6 4 1 1 13 17 :=
  check_sound (decodeTree 16 63 76567243725420605179115183685334624010683647042571558506713609513434678119099286462006830753470601713511196286878807932162007695569229717047799040018615571180775475442949019763409981471402448741027890).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_921 : Fills 7 6 7 2 2 22 16 :=
  @Fills.splitC 7 6 3 4 1 1 1 1 9 13 16 (box_880) (box_920)

private theorem box_922 : Fills 7 12 7 7 4 17 27 :=
  @Fills.splitB 7 6 6 7 5 2 2 2 17 11 16 (box_919) (box_921)

private theorem box_923 : Fills 7 12 13 13 10 30 21 :=
  @Fills.splitC 7 12 6 7 6 7 6 4 13 17 21 (box_917) (box_922)

private theorem box_924 : Fills 14 12 13 23 0 57 50 :=
  @Fills.splitA 7 7 12 13 10 13 0 27 30 29 21 (box_916) (box_923)

private theorem box_925 : Fills 14 12 15 26 0 67 47 :=
  @Fills.splitC 14 12 2 13 3 23 0 0 10 57 47 (box_908) (box_924)

private theorem box_926 : Fills 14 23 15 47 0 46 95 :=
  @Fills.splitB 14 11 12 15 21 26 0 0 46 48 47 (box_879) (box_925)

private theorem box_927 : Fills 14 46 15 93 0 0 192 :=
  @Fills.splitB 14 23 23 15 46 47 0 0 0 97 95 (box_905) (box_926)

private theorem box_928 : Fills 7 4 3 0 0 12 12 :=
  check_sound (decodeTree 8 63 140394691458467564404213009521945680839654426581893863560830850433995620183013794608385778794386541594).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_929 : Fills 7 4 7 4 0 19 8 :=
  @Fills.splitC 7 4 3 4 0 4 0 0 12 7 8 (box_928) (box_37.swap23)

private theorem box_930 : Fills 7 7 7 0 5 23 21 :=
  @Fills.splitC 7 7 3 4 0 0 2 3 10 13 21 (box_834.swap23) (box_440)

private theorem box_931 : Fills 7 11 7 4 5 19 29 :=
  @Fills.splitB 7 4 7 7 4 0 0 5 19 8 21 (box_929) (box_930)

private theorem box_932 : Fills 7 5 4 1 1 12 15 :=
  check_sound (decodeTree 8 63 45560855462971251127066905501177742283483266850897934764729357905407593050317567114292091198210673819838043440810224223865227627326490).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_933 : Fills 7 5 7 2 2 20 14 :=
  @Fills.splitC 7 5 3 4 1 1 1 1 8 12 14 (box_356.swap23) (box_932)

private theorem box_934 : Fills 7 11 7 5 4 17 30 :=
  @Fills.splitB 7 5 6 7 2 3 2 2 17 14 16 (box_933) (box_752)

private theorem box_935 : Fills 14 11 7 9 0 36 59 :=
  @Fills.splitA 7 7 11 7 4 5 0 19 17 29 30 (box_931) (box_934)

private theorem box_936 : Fills 6 5 9 3 5 21 9 :=
  @Fills.splitC 6 5 4 5 1 2 3 2 9 12 9 (box_706) (box_703)

private theorem box_937 : Fills 6 6 9 3 4 21 13 :=
  @Fills.splitC 6 6 4 5 2 1 2 2 8 13 13 (box_669.swap23) (box_651.swap23)

private theorem box_938 : Fills 6 11 9 6 9 18 22 :=
  @Fills.splitB 6 5 6 9 3 3 5 4 18 9 13 (box_936) (box_937)

private theorem box_939 : Fills 8 5 5 2 1 16 16 :=
  @Fills.splitA 4 4 5 5 1 1 1 7 9 9 7 (box_163.swap23) (box_163)

private theorem box_940 : Fills 8 5 9 4 3 26 14 :=
  @Fills.splitC 8 5 4 5 2 2 2 1 10 16 14 (box_205) (box_939)

private theorem box_941 : Fills 8 6 4 2 1 12 20 :=
  @Fills.splitA 4 4 6 4 1 1 1 6 6 10 10 (box_457.swap23) (box_457.swap23)

private theorem box_942 : Fills 8 6 5 3 2 13 19 :=
  @Fills.splitA 4 4 6 5 2 1 2 7 6 8 11 (box_210.swap23) (box_909)

private theorem box_943 : Fills 8 6 9 5 3 25 17 :=
  @Fills.splitC 8 6 4 5 2 3 1 2 12 13 17 (box_941) (box_942)

private theorem box_944 : Fills 8 11 9 9 6 21 31 :=
  @Fills.splitB 8 5 6 9 4 5 3 3 21 14 17 (box_940) (box_943)

private theorem box_945 : Fills 14 11 9 15 0 39 53 :=
  @Fills.splitA 6 8 11 9 6 9 0 18 21 22 31 (box_938) (box_944)

private theorem box_946 : Fills 14 11 16 24 0 75 44 :=
  @Fills.splitC 14 11 7 9 9 15 0 0 36 39 44 (box_935) (box_945)

private theorem box_947 : Fills 7 6 8 2 2 22 19 :=
  @Fills.splitC 7 6 4 4 1 1 1 1 11 11 19 (box_807) (box_807)

private theorem box_948 : Fills 7 6 8 4 4 20 14 :=
  @Fills.splitC 7 6 4 4 2 2 2 2 10 10 14 (box_320) (box_320)

private theorem box_949 : Fills 7 12 8 6 6 18 33 :=
  @Fills.splitB 7 6 6 8 2 4 2 4 18 19 14 (box_947) (box_948)

private theorem box_950 : Fills 7 6 8 3 3 23 15 :=
  @Fills.splitC 7 6 4 4 2 1 2 1 10 13 15 (box_320) (box_920)

private theorem box_951 : Fills 7 12 8 6 6 20 30 :=
  @Fills.splitB 7 6 6 8 3 3 3 3 20 15 15 (box_950) (box_950)

private theorem box_952 : Fills 14 12 8 12 0 38 63 :=
  @Fills.splitA 7 7 12 8 6 6 0 18 20 33 30 (box_949) (box_951)

private theorem box_953 : Fills 6 2 4 0 1 9 6 :=
  check_sound (decodeTree 8 63 6295494683995941651116037357881699013755567893159376201234).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_954 : Fills 6 4 4 1 2 8 10 :=
  check_sound (decodeTree 8 63 9647817529526334590186337942352998260245058220301545121952047785818618433328269039551976257605104802763251525202).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_955 : Fills 6 6 4 1 3 8 16 :=
  @Fills.splitB 6 2 4 4 0 1 1 2 8 6 10 (box_953) (box_954)

private theorem box_956 : Fills 6 6 8 2 5 17 15 :=
  @Fills.splitC 6 6 4 4 1 1 2 3 9 8 15 (box_646.swap23) (box_955)

private theorem box_957 : Fills 6 6 4 3 2 5 15 :=
  check_sound (decodeTree 16 63 727049449900835651915323127368529437259604135634171808583762710591617319652063991368688789482659813268270808136294985587849996517507635).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_958 : Fills 6 6 8 3 3 16 15 :=
  @Fills.splitC 6 6 4 4 3 0 2 1 5 11 15 (box_957) (box_685.swap23)

private theorem box_959 : Fills 6 12 8 5 8 14 30 :=
  @Fills.splitB 6 6 6 8 2 3 5 3 14 15 15 (box_956) (box_958)

private theorem box_960 : Fills 4 6 4 0 2 6 13 :=
  check_sound (decodeTree 8 63 140394222846497558394357501977314072975328997609742276744153513189007567095009111778015110450354209299).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_961 : Fills 4 6 4 1 1 8 8 :=
  check_sound (decodeTree 8 63 2042507505915187787367476523131814676907231874006423262161867446413729502889334790855204947).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_962 : Fills 8 6 4 1 1 14 21 :=
  @Fills.splitA 4 4 6 4 0 1 1 6 8 13 8 (box_960) (box_961)

private theorem box_963 : Fills 8 6 8 2 2 28 20 :=
  @Fills.splitC 8 6 4 4 1 1 1 1 14 14 20 (box_962) (box_962)

private theorem box_964 : Fills 8 6 4 3 3 10 15 :=
  @Fills.splitA 4 4 6 4 2 1 3 4 6 8 7 (box_279.swap23) (box_220.swap23)

private theorem box_965 : Fills 4 6 4 1 2 8 7 :=
  check_sound (decodeTree 8 63 140360047035844129543070617614382904551189877195942086478701640927885086943563874827809531884445766227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_966 : Fills 8 6 4 3 0 14 15 :=
  @Fills.splitA 4 4 6 4 2 1 0 6 8 8 7 (box_456.swap23) (box_965)

private theorem box_967 : Fills 8 6 8 6 3 24 12 :=
  @Fills.splitC 8 6 4 4 3 3 3 0 10 14 12 (box_964) (box_966)

private theorem box_968 : Fills 8 12 8 8 5 22 32 :=
  @Fills.splitB 8 6 6 8 2 6 2 3 22 20 12 (box_963) (box_967)

private theorem box_969 : Fills 14 12 8 13 0 36 62 :=
  @Fills.splitA 6 8 12 8 5 8 0 14 22 30 32 (box_959) (box_968)

private theorem box_970 : Fills 14 12 16 25 0 74 50 :=
  @Fills.splitC 14 12 8 8 12 13 0 0 38 36 50 (box_952) (box_969)

private theorem box_971 : Fills 14 23 16 49 0 50 94 :=
  @Fills.splitB 14 11 12 16 24 25 0 0 50 44 50 (box_946) (box_970)

private theorem box_972 : Fills 14 23 31 95 0 97 48 :=
  @Fills.splitC 14 23 15 16 46 49 0 0 47 50 48 (box_905) (box_971)

private theorem box_973 : Fills 7 11 2 2 1 3 39 :=
  check_sound (decodeTree 32 63 208598020215278735735887758254259135857728153094518021271341548053289167423855719399445166484327645572281378263094151366636697174398326943086770617095149342976921121841632200705171348197029256941288313860267488277972005565643192641258521763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_974 : Fills 7 11 2 1 2 6 28 :=
  check_sound (decodeTree 16 63 4806262007991289015559064589478281476824333563285139934194022786395407941760199770667512807010354590703403978914300912078305826446762401380301556642176671093843649758682166197220873734152280607690835).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_975 : Fills 14 11 2 3 0 9 67 :=
  @Fills.splitA 7 7 11 2 2 1 0 3 6 39 28 (box_973) (box_974)

private theorem box_976 : Fills 7 6 2 1 1 5 17 :=
  check_sound (decodeTree 16 63 45638186500752808070815468579929483815350852217464684057899397806719998393469503245044043055303818051585819284199305083714764268970034).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_977 : Fills 7 12 2 2 2 4 34 :=
  @Fills.splitB 7 6 6 2 1 1 1 1 4 17 17 (box_976) (box_976)

private theorem box_978 : Fills 14 12 2 4 0 8 68 :=
  @Fills.splitA 7 7 12 2 2 2 0 4 4 34 34 (box_977) (box_977)

private theorem box_979 : Fills 14 23 2 7 0 5 135 :=
  @Fills.splitB 14 11 12 2 3 4 0 0 5 67 68 (box_975) (box_978)

private theorem box_980 : Fills 7 7 2 2 0 4 21 :=
  check_sound (decodeTree 16 63 45638145873660293701053533805747982390641948915324725182333684836487585420821448160149240305092225114515871140507428597966332647702579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_981 : Fills 7 7 9 2 5 25 21 :=
  @Fills.splitC 7 7 2 7 2 0 0 5 4 21 21 (box_980) (box_930.swap23)

private theorem box_982 : Fills 7 3 4 2 0 12 6 :=
  check_sound (decodeTree 8 63 3785067298887822937296489725303756142233536840379241427420466920524463577908826).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_983 : Fills 7 7 4 3 1 11 16 :=
  @Fills.splitB 7 3 4 4 2 1 0 1 11 6 10 (box_982) (box_521.swap23)

private theorem box_984 : Fills 7 2 5 1 1 18 3 :=
  check_sound (decodeTree 8 63 994129826840857550455863383315635194292332759668105779903854051322681065980232871450).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_985 : Fills 5 5 5 0 1 14 10 :=
  check_sound (decodeTree 8 63 2353228146319533640798705680901238962176448422839400874504607011433388835411678560092554406937554254434000916).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_986 : Fills 7 5 5 1 0 18 14 :=
  @Fills.splitA 2 5 5 5 1 0 0 4 14 4 10 (box_225) (box_985)

private theorem box_987 : Fills 7 7 5 2 1 17 17 :=
  @Fills.splitB 7 2 5 5 1 1 1 0 17 3 14 (box_984) (box_986)

private theorem box_988 : Fills 7 7 9 5 2 28 14 :=
  @Fills.splitC 7 7 4 5 3 2 1 1 11 17 14 (box_983) (box_987)

private theorem box_989 : Fills 14 7 9 7 0 53 35 :=
  @Fills.splitA 7 7 7 9 2 5 0 25 28 21 14 (box_981) (box_988)

private theorem box_990 : Fills 7 7 12 7 7 29 14 :=
  @Fills.splitC 7 7 4 8 0 7 2 5 14 15 14 (box_833.swap23) (box_441)

private theorem box_991 : Fills 14 7 12 14 0 58 28 :=
  @Fills.splitA 7 7 7 12 7 7 0 29 29 14 14 (box_990) (box_990)

private theorem box_992 : Fills 14 7 21 21 0 111 21 :=
  @Fills.splitC 14 7 9 12 7 14 0 0 53 58 21 (box_989) (box_991)

private theorem box_993 : Fills 6 8 4 2 2 9 19 :=
  @Fills.splitB 6 4 4 4 1 1 0 2 9 11 8 (box_682.swap23) (box_954.swap23)

private theorem box_994 : Fills 6 8 6 2 3 15 19 :=
  @Fills.splitB 6 4 4 6 1 1 2 1 15 9 10 (box_646) (box_710)

private theorem box_995 : Fills 6 8 10 4 5 24 17 :=
  @Fills.splitC 6 8 4 6 2 2 2 3 9 15 17 (box_993) (box_994)

private theorem box_996 : Fills 8 4 4 0 1 14 16 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836969091249480253549887331841862068789736410546332427830550106859635313504322).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_997 : Fills 8 4 4 2 1 12 11 :=
  check_sound (decodeTree 8 63 398603663104542402748122353274773501679154747405112965129765658997996015856403505749797366361756364398625792424882160137916186040878881286257698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_998 : Fills 8 8 4 2 2 12 27 :=
  @Fills.splitB 8 4 4 4 0 2 1 1 12 16 11 (box_996) (box_997)

private theorem box_999 : Fills 8 8 6 3 2 19 26 :=
  @Fills.splitB 8 4 4 6 2 1 1 1 19 12 14 (box_941.swap23) (box_962.swap23)

private theorem box_1000 : Fills 8 8 10 5 4 31 24 :=
  @Fills.splitC 8 8 4 6 2 3 2 2 12 19 24 (box_998) (box_999)

private theorem box_1001 : Fills 14 8 10 9 0 55 41 :=
  @Fills.splitA 6 8 8 10 4 5 0 24 31 17 24 (box_995) (box_1000)

private theorem box_1002 : Fills 14 16 10 18 0 46 82 :=
  @Fills.splitB 14 8 8 10 9 9 0 0 46 41 41 (box_1001) (box_1001)

private theorem box_1003 : Fills 7 7 3 3 1 5 20 :=
  check_sound (decodeTree 16 63 286545157006920434045127675890192126461675700089228608312862642506932536682575280169706770736530040758675821775200087187994294861631419198484507883267306588359403098615363248945944899611005235).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1004 : Fills 3 7 8 0 4 12 9 :=
  check_sound (decodeTree 8 63 2223346676637541919315899252389486366418871276477290512351090093138074826726827044).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1005 : Fills 4 7 4 0 0 8 14 :=
  check_sound (decodeTree 8 63 3130895791051147167595526327185458604811885129043030140622711077883771380958313164812934751152126777229001012146118273678915982902420236497739803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1006 : Fills 4 7 4 1 3 5 13 :=
  check_sound (decodeTree 8 63 662992972273457942969662144134560973036138188925513484720562373296312713169714903633677729870358517756945716306606293668443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1007 : Fills 4 7 8 1 3 13 13 :=
  @Fills.splitC 4 7 4 4 0 1 0 3 8 5 13 (box_1005) (box_1006)

private theorem box_1008 : Fills 7 7 8 1 3 25 22 :=
  @Fills.splitA 3 4 7 8 0 1 3 12 13 9 13 (box_1004) (box_1007)

private theorem box_1009 : Fills 7 7 11 4 4 30 19 :=
  @Fills.splitC 7 7 3 8 3 1 1 3 5 25 19 (box_1003) (box_1008)

private theorem box_1010 : Fills 14 7 11 8 0 60 38 :=
  @Fills.splitA 7 7 7 11 4 4 0 30 30 19 19 (box_1009) (box_1009)

private theorem box_1011 : Fills 14 16 11 23 0 45 77 :=
  @Fills.splitB 14 7 9 11 8 15 0 0 45 38 39 (box_1010) (box_945.swap23)

private theorem box_1012 : Fills 14 16 21 41 0 91 59 :=
  @Fills.splitC 14 16 10 11 18 23 0 0 46 45 59 (box_1002) (box_1011)

private theorem box_1013 : Fills 14 23 21 62 0 70 80 :=
  @Fills.splitB 14 7 16 21 21 41 0 0 70 21 59 (box_992) (box_1012)

private theorem box_1014 : Fills 14 23 23 69 0 75 73 :=
  @Fills.splitC 14 23 2 21 7 62 0 0 5 70 73 (box_979) (box_1013)

private theorem box_1015 : Fills 14 23 25 76 0 80 66 :=
  @Fills.splitC 14 23 2 23 7 69 0 0 5 75 66 (box_979) (box_1014)

private theorem box_1016 : Fills 14 23 27 83 0 85 59 :=
  @Fills.splitC 14 23 2 25 7 76 0 0 5 80 59 (box_979) (box_1015)

private theorem box_1017 : Fills 14 23 29 90 0 90 52 :=
  @Fills.splitC 14 23 2 27 7 83 0 0 5 85 52 (box_979) (box_1016)

private theorem box_1018 : Fills 14 23 31 97 0 95 45 :=
  @Fills.splitC 14 23 2 29 7 90 0 0 5 90 45 (box_979) (box_1017)

private theorem box_1019 : Fills 14 46 31 192 0 0 93 :=
  @Fills.splitB 14 23 23 31 95 97 0 0 0 48 45 (box_972) (box_1018)

private theorem box_1020 : Fills 14 46 46 285 0 0 0 :=
  @Fills.splitC 14 46 15 31 93 192 0 0 0 0 0 (box_927) (box_1019)

private theorem box_1021 : Fills 3 6 6 0 4 7 9 :=
  check_sound (decodeTree 8 63 535300721623373220968285889563431671375282445547760798035611966501125792759917421871848699310100).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1022 : Fills 4 6 6 2 2 10 8 :=
  check_sound (decodeTree 8 63 27444927602537697453897728709956024441068262491385062503469637225885445633393742994027911823892049842738566304329040551156435199576100255341225396268814940).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1023 : Fills 7 6 6 2 2 17 17 :=
  @Fills.splitA 3 4 6 6 0 2 2 7 10 9 8 (box_1021) (box_1022)

private theorem box_1024 : Fills 7 12 6 4 4 15 34 :=
  @Fills.splitB 7 6 6 6 2 2 2 2 15 17 17 (box_1023) (box_1023)

private theorem box_1025 : Fills 7 12 12 8 8 30 30 :=
  @Fills.splitC 7 12 6 6 4 4 4 4 15 15 30 (box_1024) (box_1024)

private theorem box_1026 : Fills 14 12 12 16 0 60 60 :=
  @Fills.splitA 7 7 12 12 8 8 0 30 30 30 30 (box_1025) (box_1025)

private theorem box_1027 : Fills 14 6 12 8 0 68 30 :=
  @Fills.splitA 7 7 6 12 4 4 0 34 34 15 15 (box_1024.swap23) (box_1024.swap23)

private theorem box_1028 : Fills 7 9 6 3 3 15 27 :=
  @Fills.splitB 7 4 5 6 1 2 1 2 15 13 14 (box_920.swap23) (box_478)

private theorem box_1029 : Fills 7 9 12 6 6 30 24 :=
  @Fills.splitC 7 9 6 6 3 3 3 3 15 15 24 (box_1028) (box_1028)

private theorem box_1030 : Fills 7 9 6 3 3 17 24 :=
  @Fills.splitB 7 4 5 6 2 1 0 3 17 11 13 (box_482) (box_913.swap23)

private theorem box_1031 : Fills 7 9 12 6 6 34 21 :=
  @Fills.splitC 7 9 6 6 3 3 3 3 17 17 21 (box_1030) (box_1030)

private theorem box_1032 : Fills 14 9 12 12 0 64 45 :=
  @Fills.splitA 7 7 9 12 6 6 0 30 34 24 21 (box_1029) (box_1031)

private theorem box_1033 : Fills 14 15 12 20 0 56 75 :=
  @Fills.splitB 14 6 9 12 8 12 0 0 56 30 45 (box_1027) (box_1032)

private theorem box_1034 : Fills 14 27 12 36 0 40 135 :=
  @Fills.splitB 14 12 15 12 16 20 0 0 40 60 75 (box_1026) (box_1033)

private theorem box_1035 : Fills 14 6 6 4 0 34 34 :=
  @Fills.splitA 7 7 6 6 2 2 0 17 17 17 17 (box_1023) (box_1023)

private theorem box_1036 : Fills 14 9 6 6 0 32 51 :=
  @Fills.splitA 7 7 9 6 3 3 0 15 17 27 24 (box_1028) (box_1030)

private theorem box_1037 : Fills 14 15 6 10 0 28 85 :=
  @Fills.splitB 14 6 9 6 4 6 0 0 28 34 51 (box_1035) (box_1036)

private theorem box_1038 : Fills 7 7 3 1 2 7 23 :=
  check_sound (decodeTree 16 63 966429225168932117203586084818176069144548049576400811419175587223336612932265570983164692821517385973028511930147618345417109902277773844093157763761458632554663142494515).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1039 : Fills 7 4 6 2 0 15 13 :=
  check_sound (decodeTree 8 63 3130895791045468740061966898353042015209455398896471886416270855012601912627959243963916716773948647660337402124180848467333807899975433203637850).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1040 : Fills 7 7 6 2 3 15 22 :=
  @Fills.splitB 7 3 4 6 0 2 3 0 15 9 13 (box_377.swap23) (box_1039)

private theorem box_1041 : Fills 7 7 9 3 5 22 21 :=
  @Fills.splitC 7 7 3 6 1 2 2 3 7 15 21 (box_1038) (box_1040)

private theorem box_1042 : Fills 7 2 5 0 2 18 4 :=
  check_sound (decodeTree 8 63 29722396079380823543138934378611196202047832339325988486241429708324478569295386).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1043 : Fills 7 5 5 2 0 16 13 :=
  check_sound (decodeTree 8 63 52478741285082458525391538445803206321899082083955525405161961752158624405872799016215826958831841993532466107699373287079648002141255189898573812217490).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1044 : Fills 7 7 5 2 2 16 17 :=
  @Fills.splitB 7 2 5 5 0 2 2 0 16 4 13 (box_1042) (box_1043)

private theorem box_1045 : Fills 7 7 9 5 3 27 14 :=
  @Fills.splitC 7 7 4 5 3 2 1 2 11 16 14 (box_983) (box_1044)

private theorem box_1046 : Fills 14 7 9 8 0 49 35 :=
  @Fills.splitA 7 7 7 9 3 5 0 22 27 21 14 (box_1041) (box_1045)

private theorem box_1047 : Fills 7 8 9 5 2 25 20 :=
  @Fills.splitC 7 8 4 5 1 4 1 1 13 12 20 (box_759.swap23) (box_871.swap23)

private theorem box_1048 : Fills 3 8 4 1 1 5 10 :=
  check_sound (decodeTree 8 63 801519171598620897095984847868252340348787943751239229475).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1049 : Fills 4 8 4 0 2 7 16 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836969091249480253549887331841862068789736410546332427830550106859635313479747).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1050 : Fills 7 8 4 1 1 12 26 :=
  @Fills.splitA 3 4 8 4 1 0 1 5 7 10 16 (box_1048) (box_1049)

private theorem box_1051 : Fills 7 4 5 0 2 14 14 :=
  check_sound (decodeTree 8 63 535561457933116635287481452739773887710275181667590834135940163263977972998210646764956817189914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1052 : Fills 7 4 5 1 2 13 12 :=
  check_sound (decodeTree 8 63 7194523101439642161354566109660937619238880227064827827122136450197098398354324981944934528597012422616205911987837874206039605230767882774782870329711120775194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1053 : Fills 7 8 5 1 4 13 26 :=
  @Fills.splitB 7 4 4 5 0 1 2 2 13 14 12 (box_1051) (box_1052)

private theorem box_1054 : Fills 7 8 9 2 5 25 25 :=
  @Fills.splitC 7 8 4 5 1 1 1 4 12 13 25 (box_1050) (box_1053)

private theorem box_1055 : Fills 14 8 9 7 0 50 45 :=
  @Fills.splitA 7 7 8 9 5 2 0 25 25 20 25 (box_1047) (box_1054)

private theorem box_1056 : Fills 14 15 9 15 0 42 80 :=
  @Fills.splitB 14 7 8 9 8 7 0 0 42 35 45 (box_1046) (box_1055)

private theorem box_1057 : Fills 14 15 15 25 0 70 70 :=
  @Fills.splitC 14 15 6 9 10 15 0 0 28 42 70 (box_1037) (box_1056)

private theorem box_1058 : Fills 14 27 15 45 0 50 126 :=
  @Fills.splitB 14 12 15 15 20 25 0 0 50 56 70 (box_1033.swap23) (box_1057)

private theorem box_1059 : Fills 14 27 27 81 0 90 90 :=
  @Fills.splitC 14 27 12 15 36 45 0 0 40 50 90 (box_1034) (box_1058)

private theorem box_1060 : Fills 14 30 27 90 0 81 100 :=
  @Fills.splitB 14 15 15 27 45 45 0 0 81 50 50 (box_1058.swap23) (box_1058.swap23)

private theorem box_1061 : Fills 14 57 27 171 0 0 190 :=
  @Fills.splitB 14 27 30 27 81 90 0 0 0 90 100 (box_1059) (box_1060)

private theorem box_1062 : Fills 14 30 15 50 0 45 140 :=
  @Fills.splitB 14 15 15 15 25 25 0 0 45 70 70 (box_1057) (box_1057)

private theorem box_1063 : Fills 14 30 30 100 0 90 90 :=
  @Fills.splitC 14 30 15 15 50 50 0 0 45 45 90 (box_1062) (box_1062)

private theorem box_1064 : Fills 14 57 30 190 0 0 171 :=
  @Fills.splitB 14 27 30 30 90 100 0 0 0 81 90 (box_1060.swap23) (box_1063)

private theorem box_1065 : Fills 14 57 57 361 0 0 0 :=
  @Fills.splitC 14 57 27 30 171 190 0 0 0 0 0 (box_1061) (box_1064)

private theorem box_1066 : Fills 6 6 6 0 3 15 18 :=
  check_sound (decodeTree 16 63 272025643646922491077161203021561745722335668450323559776950208816067937099349704723582377690577806885178716474666867212517140990444752704326967343470051955387328504987576369598495662132).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1067 : Fills 4 6 2 1 0 3 10 :=
  check_sound (decodeTree 8 63 6295515691437418190951637130792550355813140727422622720027).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1068 : Fills 4 6 4 2 0 6 9 :=
  check_sound (decodeTree 8 63 662995184700635852294190871911868938197611715245057364199333884312309671109302456712694561257530459918827466725636367343643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1069 : Fills 4 6 6 3 0 9 8 :=
  @Fills.splitC 4 6 2 4 1 2 0 0 3 6 8 (box_1067) (box_1068)

private theorem box_1070 : Fills 4 6 6 0 3 12 10 :=
  check_sound (decodeTree 8 63 45560530134277385590550028135544799578031421949967904118319850320730652107287925492177156955126767857886358307093100429947174661243412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1071 : Fills 8 6 6 3 0 21 18 :=
  @Fills.splitA 4 4 6 6 3 0 0 9 12 8 10 (box_1069) (box_1070)

private theorem box_1072 : Fills 14 6 6 3 0 36 36 :=
  @Fills.splitA 6 8 6 6 0 3 0 15 21 18 18 (box_1066) (box_1071)

private theorem box_1073 : Fills 14 8 6 5 0 34 45 :=
  @Fills.splitA 6 8 8 6 2 3 0 15 19 19 26 (box_994) (box_999)

private theorem box_1074 : Fills 14 14 6 8 0 31 81 :=
  @Fills.splitB 14 6 8 6 3 5 0 0 31 36 45 (box_1072) (box_1073)

private theorem box_1075 : Fills 7 8 4 3 3 8 22 :=
  @Fills.splitB 7 4 4 4 2 1 2 1 8 9 13 (box_8) (box_521)

private theorem box_1076 : Fills 7 8 8 4 4 21 21 :=
  @Fills.splitC 7 8 4 4 1 3 1 3 13 8 21 (box_759.swap23) (box_1075)

private theorem box_1077 : Fills 14 8 8 8 0 42 42 :=
  @Fills.splitA 7 7 8 8 4 4 0 21 21 21 21 (box_1076) (box_1076)

private theorem box_1078 : Fills 14 14 8 13 0 37 76 :=
  @Fills.splitB 14 6 8 8 5 8 0 0 37 34 42 (box_1073.swap23) (box_1077)

private theorem box_1079 : Fills 14 14 14 21 0 68 68 :=
  @Fills.splitC 14 14 6 8 8 13 0 0 31 37 68 (box_1074) (box_1078)

private theorem box_1080 : Fills 7 7 7 0 3 21 25 :=
  @Fills.splitB 7 3 4 7 0 0 1 2 21 11 14 (box_856) (box_833)

private theorem box_1081 : Fills 7 7 3 2 0 9 18 :=
  check_sound (decodeTree 8 63 161712606855505596051236035497603730374861231306281269034741074784456812256502959752942786816383619784718915975332577363).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1082 : Fills 7 4 4 1 0 15 10 :=
  check_sound (decodeTree 8 63 2042507505915187801502253041358901869309578194177275038979907280306729023658144239501072986).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1083 : Fills 7 7 4 1 0 15 19 :=
  @Fills.splitB 7 3 4 4 0 1 0 0 15 9 10 (box_823) (box_1082)

private theorem box_1084 : Fills 7 7 7 3 0 24 17 :=
  @Fills.splitC 7 7 3 4 2 1 0 0 9 15 17 (box_1081) (box_1083)

private theorem box_1085 : Fills 14 7 7 3 0 45 42 :=
  @Fills.splitA 7 7 7 7 0 3 0 21 24 25 17 (box_1080) (box_1084)

private theorem box_1086 : Fills 4 7 2 0 0 4 14 :=
  check_sound (decodeTree 8 63 432623100479255421529205292746937794969312298589231012426187278999579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1087 : Fills 4 7 5 0 7 6 14 :=
  check_sound (decodeTree 8 63 215154238621343836790658369958657938921609903232799901134562394080602594130964447022003947729771403392029413386392075378859646513540980270771476705168746011).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1088 : Fills 4 7 7 0 7 10 14 :=
  @Fills.splitC 4 7 2 5 0 0 0 7 4 6 14 (box_1086) (box_1087)

private theorem box_1089 : Fills 3 7 7 0 7 7 11 :=
  check_sound (decodeTree 8 63 11937604997187094003477672831987304785685464031789062094319227166611153876460340033303841754921311470083792157027566517354266920067682645532).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1090 : Fills 7 4 4 4 0 9 6 :=
  check_sound (decodeTree 8 63 84407608886450191791890875028249104918827863035746077047583445768412347481845969382795096280380622469345985385601400711322).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1091 : Fills 7 7 4 5 0 8 15 :=
  @Fills.splitB 7 3 4 4 1 4 0 0 8 9 6 (box_516) (box_1090)

private theorem box_1092 : Fills 7 7 7 7 0 17 13 :=
  @Fills.splitC 7 7 3 4 2 5 0 0 9 8 13 (box_1081) (box_1091)

private theorem box_1093 : Fills 10 7 7 7 0 24 24 :=
  @Fills.splitA 3 7 7 7 0 7 0 7 17 11 13 (box_1089) (box_1092)

private theorem box_1094 : Fills 14 7 7 7 0 34 38 :=
  @Fills.splitA 4 10 7 7 0 7 0 10 24 14 24 (box_1088) (box_1093)

private theorem box_1095 : Fills 14 7 14 10 0 79 35 :=
  @Fills.splitC 14 7 7 7 3 7 0 0 45 34 35 (box_1085) (box_1094)

private theorem box_1096 : Fills 14 15 14 23 0 66 72 :=
  @Fills.splitB 14 7 8 14 10 13 0 0 66 35 37 (box_1095) (box_1078.swap23)

private theorem box_1097 : Fills 14 29 14 44 0 45 140 :=
  @Fills.splitB 14 14 15 14 21 23 0 0 45 68 72 (box_1079) (box_1096)

private theorem box_1098 : Fills 14 29 15 48 0 47 136 :=
  @Fills.splitB 14 14 15 15 23 25 0 0 47 66 70 (box_1096.swap23) (box_1057)

private theorem box_1099 : Fills 14 29 29 92 0 92 92 :=
  @Fills.splitC 14 29 14 15 44 48 0 0 45 47 92 (box_1097) (box_1098)

private theorem box_1100 : Fills 14 58 29 184 0 0 184 :=
  @Fills.splitB 14 29 29 29 92 92 0 0 0 92 92 (box_1099) (box_1099)

private theorem box_1101 : Fills 14 58 58 368 0 0 0 :=
  @Fills.splitC 14 58 29 29 184 184 0 0 0 0 0 (box_1100) (box_1100)

private theorem box_1102 : Fills 7 6 8 2 2 26 16 :=
  @Fills.splitC 7 6 4 4 1 1 1 1 13 13 16 (box_920) (box_920)

private theorem box_1103 : Fills 14 6 8 4 0 48 35 :=
  @Fills.splitA 7 7 6 8 2 2 0 22 26 19 16 (box_947) (box_1102)

private theorem box_1104 : Fills 6 6 5 1 1 14 15 :=
  check_sound (decodeTree 16 63 4563763618704842851629616019002552412145289774257957190866322181278590701242137263305494861160990907200452462730361531215036134191131532288165745116955677867696052572297409204228924594924879923).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1105 : Fills 6 6 10 2 3 27 14 :=
  @Fills.splitC 6 6 5 5 1 1 2 1 13 14 14 (box_651.swap23) (box_1104)

private theorem box_1106 : Fills 4 6 4 0 3 6 12 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717580408738530228559935475196006207262789600230756916723147178918419).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1107 : Fills 8 6 4 1 2 12 22 :=
  @Fills.splitA 4 4 6 4 0 1 2 6 6 12 10 (box_1106) (box_457.swap23)

private theorem box_1108 : Fills 8 6 6 2 0 21 21 :=
  @Fills.splitA 4 4 6 6 1 1 0 10 11 11 10 (box_874.swap23) (box_874)

private theorem box_1109 : Fills 8 6 10 3 2 33 20 :=
  @Fills.splitC 8 6 4 6 1 2 2 0 12 21 20 (box_1107) (box_1108)

private theorem box_1110 : Fills 14 6 10 5 0 60 34 :=
  @Fills.splitA 6 8 6 10 2 3 0 27 33 14 20 (box_1105) (box_1109)

private theorem box_1111 : Fills 14 6 18 9 0 108 30 :=
  @Fills.splitC 14 6 8 10 4 5 0 0 48 60 30 (box_1103) (box_1110)

private theorem box_1112 : Fills 14 6 20 10 0 120 29 :=
  @Fills.splitC 14 6 10 10 5 5 0 0 60 60 29 (box_1110) (box_1110)

private theorem box_1113 : Fills 14 6 38 19 0 228 20 :=
  @Fills.splitC 14 6 18 20 9 10 0 0 108 120 20 (box_1111) (box_1112)

private theorem box_1114 : Fills 7 3 8 1 2 22 9 :=
  check_sound (decodeTree 16 63 69651386776771449410151656428075911540031804609334667013474826621212442241196217204559912186151161833705229479000999474210599118072240269503610305176357623888743954892749735562052945715268).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1115 : Fills 4 6 8 0 2 12 14 :=
  check_sound (decodeTree 8 63 14785237344990765855311046709479583694963175918991131947040909954110431321804883046788192719073565561722457625307574670722963879194484730017317913211359914638529126948).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1116 : Fills 7 6 8 0 2 23 23 :=
  @Fills.splitA 3 4 6 8 0 0 2 11 12 9 14 (box_863) (box_1115)

private theorem box_1117 : Fills 7 9 8 1 4 22 32 :=
  @Fills.splitB 7 3 6 8 1 0 2 2 22 9 23 (box_1114) (box_1116)

private theorem box_1118 : Fills 7 4 4 0 0 16 12 :=
  check_sound (decodeTree 8 63 403319303771816310770965332065414299783755407793666170448922).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1119 : Fills 7 4 8 1 1 28 11 :=
  @Fills.splitC 7 4 4 4 0 1 0 1 16 12 11 (box_1118) (box_393)

private theorem box_1120 : Fills 7 5 4 1 0 14 14 :=
  check_sound (decodeTree 8 63 13756987155436656007680239454336635718040971681631498211208586330345703534752189819665609907222539882045429505198022429825676658453686639719789188140757534290).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1121 : Fills 7 5 8 3 0 26 12 :=
  @Fills.splitC 7 5 4 4 2 1 0 0 12 14 12 (box_111.swap23) (box_1120)

private theorem box_1122 : Fills 7 9 8 4 1 25 23 :=
  @Fills.splitB 7 4 5 8 1 3 1 0 25 11 12 (box_1119) (box_1121)

private theorem box_1123 : Fills 14 9 8 5 0 47 55 :=
  @Fills.splitA 7 7 9 8 1 4 0 22 25 32 23 (box_1117) (box_1122)

private theorem box_1124 : Fills 14 18 8 12 0 40 105 :=
  @Fills.splitB 14 9 9 8 5 7 0 0 40 55 50 (box_1123) (box_1055.swap23)

private theorem box_1125 : Fills 6 8 4 1 0 11 22 :=
  check_sound (decodeTree 16 63 1284604782039268813314818127105798060223772363886918338658521971507986373657817797829343179454127903799458589273553557864487903647005070223147320778957394004499110687421788335121898754541063711421338240155715).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1126 : Fills 6 3 6 0 1 16 9 :=
  check_sound (decodeTree 16 63 9176794691868085093756286941000459331057100626840688864178560158222440292689083421024374042502138895597620).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1127 : Fills 6 8 6 1 3 15 22 :=
  @Fills.splitB 6 3 5 6 0 1 1 2 15 9 13 (box_1126) (box_651)

private theorem box_1128 : Fills 6 8 10 2 3 26 21 :=
  @Fills.splitC 6 8 4 6 1 1 0 3 11 15 21 (box_1125) (box_1127)

private theorem box_1129 : Fills 8 4 4 0 0 14 18 :=
  check_sound (decodeTree 16 63 57603670666753677605415047290330125769995713597205389585568556074105918962861979515839094138020865524916155138693557870942879970242459728516225509567552863460810818).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1130 : Fills 8 8 4 2 1 12 29 :=
  @Fills.splitB 8 4 4 4 0 2 0 1 12 18 11 (box_1129) (box_997)

private theorem box_1131 : Fills 8 2 6 0 1 23 7 :=
  check_sound (decodeTree 16 63 727060581207321807191506744677372634772423543051272824020881552647366814446077843001131890569709560157243749506458226857779418775146562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1132 : Fills 2 6 6 1 0 5 5 :=
  check_sound (decodeTree 8 63 29729732294002541350849641481753340731216241300457423373836463911964738981834780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1133 : Fills 6 6 3 0 0 9 18 :=
  check_sound (decodeTree 16 63 1453899348824572977999926805302237543419913976556000747887834170565293343958724432022787571036200333666265653313464352400171120095461427).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1134 : Fills 6 6 3 0 1 8 18 :=
  check_sound (decodeTree 8 63 113409550037224443206649076047439092607586101867269628830279615838990118924).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1135 : Fills 6 6 6 0 1 17 18 :=
  @Fills.splitC 6 6 3 3 0 0 0 1 9 8 18 (box_1133) (box_1134)

private theorem box_1136 : Fills 8 6 6 1 0 22 23 :=
  @Fills.splitA 2 6 6 6 1 0 0 5 17 5 18 (box_1132) (box_1135)

private theorem box_1137 : Fills 8 8 6 1 1 22 30 :=
  @Fills.splitB 8 2 6 6 0 1 1 0 22 7 23 (box_1131) (box_1136)

private theorem box_1138 : Fills 8 8 10 3 2 34 28 :=
  @Fills.splitC 8 8 4 6 2 1 1 1 12 22 28 (box_1130) (box_1137)

private theorem box_1139 : Fills 14 8 10 5 0 60 49 :=
  @Fills.splitA 6 8 8 10 2 3 0 26 34 21 28 (box_1128) (box_1138)

private theorem box_1140 : Fills 4 6 6 2 2 11 7 :=
  check_sound (decodeTree 8 63 215101146198157549546928923381113030316224665485222122365303236175609311046968185712924150881136444264184628693623786235712979688924449240804296985987101268).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1141 : Fills 7 6 6 2 2 18 16 :=
  @Fills.splitA 3 4 6 6 0 2 2 7 11 9 7 (box_1021) (box_1140)

private theorem box_1142 : Fills 7 10 6 4 2 16 27 :=
  @Fills.splitB 7 4 6 6 2 2 0 2 16 11 16 (box_482) (box_1141)

private theorem box_1143 : Fills 7 10 10 5 5 28 26 :=
  @Fills.splitC 7 10 4 6 1 4 3 2 12 16 26 (box_750) (box_1142)

private theorem box_1144 : Fills 7 10 4 1 1 13 31 :=
  @Fills.splitB 7 4 6 4 0 1 0 1 13 14 17 (box_758) (box_920)

private theorem box_1145 : Fills 7 10 6 4 4 14 28 :=
  @Fills.splitB 7 5 5 6 2 2 2 2 14 14 14 (box_478) (box_478)

private theorem box_1146 : Fills 7 10 10 5 5 27 27 :=
  @Fills.splitC 7 10 4 6 1 4 1 4 13 14 27 (box_1144) (box_1145)

private theorem box_1147 : Fills 14 10 10 10 0 55 53 :=
  @Fills.splitA 7 7 10 10 5 5 0 28 27 26 27 (box_1143) (box_1146)

private theorem box_1148 : Fills 14 18 10 15 0 50 102 :=
  @Fills.splitB 14 8 10 10 5 10 0 0 50 49 53 (box_1139) (box_1147)

private theorem box_1149 : Fills 14 18 18 27 0 90 90 :=
  @Fills.splitC 14 18 8 10 12 15 0 0 40 50 90 (box_1124) (box_1148)

private theorem box_1150 : Fills 14 36 18 54 0 63 180 :=
  @Fills.splitB 14 18 18 18 27 27 0 0 63 90 90 (box_1149) (box_1149)

private theorem box_1151 : Fills 14 18 20 30 0 100 87 :=
  @Fills.splitC 14 18 10 10 15 15 0 0 50 50 87 (box_1148) (box_1148)

private theorem box_1152 : Fills 14 36 20 60 0 70 174 :=
  @Fills.splitB 14 18 18 20 30 30 0 0 70 87 87 (box_1151) (box_1151)

private theorem box_1153 : Fills 14 36 38 114 0 133 120 :=
  @Fills.splitC 14 36 18 20 54 60 0 0 63 70 120 (box_1150) (box_1152)

private theorem box_1154 : Fills 14 72 38 228 0 19 240 :=
  @Fills.splitB 14 36 36 38 114 114 0 0 19 120 120 (box_1153) (box_1153)

private theorem box_1155 : Fills 14 78 38 247 0 0 260 :=
  @Fills.splitB 14 6 72 38 19 228 0 0 0 20 240 (box_1113) (box_1154)

private theorem box_1156 : Fills 7 5 3 0 3 6 18 :=
  check_sound (decodeTree 8 63 34711354032658904160055320656025743122270130157634690781524271384855707039721119698862803174159898).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1157 : Fills 7 5 7 0 2 21 18 :=
  @Fills.splitB 7 2 3 7 0 0 1 1 21 7 11 (box_439.swap23) (box_856)

private theorem box_1158 : Fills 7 5 10 0 5 27 18 :=
  @Fills.splitC 7 5 3 7 0 0 3 2 6 21 18 (box_1156) (box_1157)

private theorem box_1159 : Fills 7 5 10 5 0 30 10 :=
  @Fills.splitC 7 5 5 5 2 3 0 0 16 14 10 (box_1043) (box_164.swap23)

private theorem box_1160 : Fills 14 5 10 5 0 57 28 :=
  @Fills.splitA 7 7 5 10 0 5 0 27 30 18 10 (box_1158) (box_1159)

private theorem box_1161 : Fills 14 5 20 10 0 114 23 :=
  @Fills.splitC 14 5 10 10 5 5 0 0 57 57 23 (box_1160) (box_1160)

private theorem box_1162 : Fills 6 5 6 0 1 18 14 :=
  check_sound (decodeTree 16 63 21552091902905733363046379719169428908755237283761428092261127409518314161524266037166915816248215104822525408499018004425845693708135097180202821037122196734996700501346887025145285483493192795543913488387901095971).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1163 : Fills 2 5 6 1 0 5 4 :=
  check_sound (decodeTree 8 63 432624544104365360557125557073081371645477751063434629048085588324380).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1164 : Fills 8 5 6 1 0 23 18 :=
  @Fills.splitA 2 6 5 6 1 0 0 5 18 4 14 (box_1163) (box_1162)

private theorem box_1165 : Fills 14 5 6 1 0 41 32 :=
  @Fills.splitA 6 8 5 6 0 1 0 18 23 14 18 (box_1162) (box_1164)

private theorem box_1166 : Fills 7 5 7 2 0 24 13 :=
  @Fills.splitC 7 5 3 4 1 1 0 0 10 14 13 (box_241) (box_1120)

private theorem box_1167 : Fills 14 5 7 2 0 45 31 :=
  @Fills.splitA 7 7 5 7 0 2 0 21 24 18 13 (box_1157) (box_1166)

private theorem box_1168 : Fills 14 5 14 4 0 90 29 :=
  @Fills.splitC 14 5 7 7 2 2 0 0 45 45 29 (box_1167) (box_1167)

private theorem box_1169 : Fills 14 5 20 5 0 131 28 :=
  @Fills.splitC 14 5 6 14 1 4 0 0 41 90 28 (box_1165) (box_1168)

private theorem box_1170 : Fills 14 5 40 15 0 245 18 :=
  @Fills.splitC 14 5 20 20 10 5 0 0 114 131 18 (box_1161) (box_1169)

private theorem box_1171 : Fills 14 36 40 120 0 140 114 :=
  @Fills.splitC 14 36 20 20 60 60 0 0 70 70 114 (box_1152) (box_1152)

private theorem box_1172 : Fills 7 10 8 4 4 20 30 :=
  @Fills.splitB 7 5 5 8 2 2 2 2 20 15 15 (box_784) (box_784)

private theorem box_1173 : Fills 7 2 8 0 0 28 7 :=
  check_sound (decodeTree 16 63 727060540579653612484604921002769405945878147322887238705421324891001708765260769193603916267116977553742195466349217777962309817073732).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1174 : Fills 7 3 8 1 1 27 8 :=
  @Fills.splitC 7 3 4 4 0 1 0 1 16 11 8 (box_823) (box_334)

private theorem box_1175 : Fills 7 5 8 1 1 27 15 :=
  @Fills.splitB 7 2 3 8 0 1 0 1 27 7 8 (box_1173) (box_1174)

private theorem box_1176 : Fills 7 5 8 3 3 25 10 :=
  @Fills.splitC 7 5 3 5 1 2 3 0 7 18 10 (box_755) (box_861)

private theorem box_1177 : Fills 7 10 8 4 4 24 25 :=
  @Fills.splitB 7 5 5 8 1 3 1 3 24 15 10 (box_1175) (box_1176)

private theorem box_1178 : Fills 14 10 8 8 0 44 55 :=
  @Fills.splitA 7 7 10 8 4 4 0 20 24 30 25 (box_1172) (box_1177)

private theorem box_1179 : Fills 14 19 8 13 0 39 110 :=
  @Fills.splitB 14 9 10 8 5 8 0 0 39 55 55 (box_1123) (box_1178)

private theorem box_1180 : Fills 14 37 8 25 0 27 215 :=
  @Fills.splitB 14 18 19 8 12 13 0 0 27 105 110 (box_1124) (box_1179)

private theorem box_1181 : Fills 14 9 16 10 0 94 50 :=
  @Fills.splitC 14 9 8 8 5 5 0 0 47 47 50 (box_1123) (box_1123)

private theorem box_1182 : Fills 14 9 16 14 0 90 43 :=
  @Fills.splitC 14 9 8 8 7 7 0 0 45 45 43 (box_1055.swap23) (box_1055.swap23)

private theorem box_1183 : Fills 14 18 16 24 0 80 93 :=
  @Fills.splitB 14 9 9 16 10 14 0 0 80 50 43 (box_1181) (box_1182)

private theorem box_1184 : Fills 14 18 32 48 0 160 69 :=
  @Fills.splitC 14 18 16 16 24 24 0 0 80 80 69 (box_1183) (box_1183)

private theorem box_1185 : Fills 14 10 16 16 0 88 47 :=
  @Fills.splitC 14 10 8 8 8 8 0 0 44 44 47 (box_1178) (box_1178)

private theorem box_1186 : Fills 14 19 16 26 0 78 97 :=
  @Fills.splitB 14 9 10 16 10 16 0 0 78 50 47 (box_1181) (box_1185)

private theorem box_1187 : Fills 14 19 32 52 0 156 71 :=
  @Fills.splitC 14 19 16 16 26 26 0 0 78 78 71 (box_1186) (box_1186)

private theorem box_1188 : Fills 14 37 32 100 0 108 140 :=
  @Fills.splitB 14 18 19 32 48 52 0 0 108 69 71 (box_1184) (box_1187)

private theorem box_1189 : Fills 14 37 40 125 0 135 115 :=
  @Fills.splitC 14 37 8 32 25 100 0 0 27 108 115 (box_1180) (box_1188)

private theorem box_1190 : Fills 14 73 40 245 0 15 229 :=
  @Fills.splitB 14 36 37 40 120 125 0 0 15 114 115 (box_1171) (box_1189)

private theorem box_1191 : Fills 14 78 40 260 0 0 247 :=
  @Fills.splitB 14 5 73 40 15 245 0 0 0 18 229 (box_1170) (box_1190)

private theorem box_1192 : Fills 14 78 78 507 0 0 0 :=
  @Fills.splitC 14 78 38 40 247 260 0 0 0 0 0 (box_1155) (box_1191)

private theorem box_1193 : Fills 7 3 6 1 1 19 8 :=
  check_sound (decodeTree 8 63 499285114756060685213858480900192645621339929670753594171380171179622089987638571195418).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1194 : Fills 7 9 6 2 2 18 27 :=
  @Fills.splitB 7 3 6 6 1 1 1 1 18 8 19 (box_1193) (box_875)

private theorem box_1195 : Fills 7 10 6 3 1 17 30 :=
  @Fills.splitB 7 4 6 6 2 1 0 1 17 11 19 (box_482) (box_875)

private theorem box_1196 : Fills 7 19 6 5 3 15 57 :=
  @Fills.splitB 7 9 10 6 2 3 2 1 15 27 30 (box_1194) (box_1195)

private theorem box_1197 : Fills 7 9 4 3 0 10 27 :=
  @Fills.splitB 7 3 6 4 1 2 0 0 10 9 18 (box_516) (box_482.swap23)

private theorem box_1198 : Fills 7 9 9 3 3 26 27 :=
  @Fills.splitB 7 4 5 9 2 1 0 3 26 12 15 (box_787) (box_826)

private theorem box_1199 : Fills 7 9 13 6 3 36 24 :=
  @Fills.splitC 7 9 4 9 3 3 0 3 10 26 24 (box_1197) (box_1198)

private theorem box_1200 : Fills 7 10 7 3 3 20 29 :=
  @Fills.splitB 7 2 8 7 2 1 0 3 20 4 25 (box_980.swap23) (box_1008.swap23)

private theorem box_1201 : Fills 7 10 13 5 7 37 27 :=
  @Fills.splitC 7 10 6 7 2 3 4 3 17 20 27 (box_845.swap23) (box_1200)

private theorem box_1202 : Fills 7 19 13 11 10 31 51 :=
  @Fills.splitB 7 9 10 13 6 5 3 7 31 24 27 (box_1199) (box_1201)

private theorem box_1203 : Fills 7 19 19 16 13 46 46 :=
  @Fills.splitC 7 19 6 13 5 11 3 10 15 31 46 (box_1196) (box_1202)

private theorem box_1204 : Fills 7 9 4 1 2 12 28 :=
  @Fills.splitB 7 3 6 4 1 0 0 2 12 9 19 (box_516) (box_749)

private theorem box_1205 : Fills 7 9 9 2 5 27 27 :=
  @Fills.splitC 7 9 4 5 1 1 2 3 12 15 27 (box_1204) (box_826.swap23)

private theorem box_1206 : Fills 7 10 9 3 4 26 30 :=
  @Fills.splitB 7 4 6 9 1 2 2 2 26 12 18 (box_1204.swap23) (box_1194.swap23)

private theorem box_1207 : Fills 7 19 9 5 9 24 57 :=
  @Fills.splitB 7 9 10 9 2 3 5 4 24 27 30 (box_1205) (box_1206)

private theorem box_1208 : Fills 7 6 4 0 1 13 21 :=
  check_sound (decodeTree 16 63 247391065892278941150718750338981531734440238971251151001156017388244359982288864997331326082621392286914281587673910867431039183041749963929678011506448550459150640764813330).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1209 : Fills 7 10 4 1 2 12 32 :=
  @Fills.splitB 7 4 6 4 1 0 1 1 12 11 21 (box_393) (box_1208)

private theorem box_1210 : Fills 7 10 10 4 3 29 29 :=
  @Fills.splitC 7 10 4 6 1 3 2 1 12 17 29 (box_1209) (box_1195)

private theorem box_1211 : Fills 7 19 10 7 7 26 55 :=
  @Fills.splitB 7 9 10 10 3 4 4 3 26 26 29 (box_1206.swap23) (box_1210)

private theorem box_1212 : Fills 7 19 19 12 16 50 50 :=
  @Fills.splitC 7 19 9 10 5 7 9 7 24 26 50 (box_1207) (box_1211)

private theorem box_1213 : Fills 7 19 38 28 29 96 34 :=
  @Fills.splitC 7 19 19 19 16 12 13 16 46 50 34 (box_1203) (box_1212)

private theorem box_1214 : Fills 7 4 9 2 2 28 10 :=
  @Fills.splitC 7 4 4 5 1 1 1 1 12 16 10 (box_393) (box_783.swap23)

private theorem box_1215 : Fills 7 2 9 0 3 30 5 :=
  check_sound (decodeTree 32 63 10772943263056942999574291941468451711391599276480602357052056313930252662484703139957342007965227166362642422502215490925145237040190668550082968360635954833997741409840146037711891191762768487267765609210916634756).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1216 : Fills 7 8 4 0 0 14 28 :=
  @Fills.splitB 7 4 4 4 0 0 0 0 14 14 14 (box_758) (box_758)

private theorem box_1217 : Fills 7 8 9 1 1 29 27 :=
  @Fills.splitC 7 8 4 5 0 1 0 1 14 15 27 (box_1216) (box_1175.swap23)

private theorem box_1218 : Fills 7 10 9 1 4 29 32 :=
  @Fills.splitB 7 2 8 9 0 1 3 1 29 5 27 (box_1215) (box_1217)

private theorem box_1219 : Fills 7 14 9 3 6 27 42 :=
  @Fills.splitB 7 4 10 9 2 1 2 4 27 10 32 (box_1214) (box_1218)

private theorem box_1220 : Fills 7 14 10 8 6 24 37 :=
  @Fills.splitB 7 7 7 10 3 5 3 3 24 20 17 (box_1200.swap23) (box_847)

private theorem box_1221 : Fills 7 14 19 11 12 51 34 :=
  @Fills.splitC 7 14 9 10 3 8 6 6 27 24 34 (box_1219) (box_1220)

private theorem box_1222 : Fills 7 20 19 16 15 46 49 :=
  @Fills.splitB 7 6 14 19 5 11 3 12 46 15 34 (box_1196.swap23) (box_1221)

private theorem box_1223 : Fills 7 20 38 32 30 92 33 :=
  @Fills.splitC 7 20 19 19 16 16 15 15 46 46 33 (box_1222) (box_1222)

private theorem box_1224 : Fills 7 39 38 60 59 64 67 :=
  @Fills.splitB 7 19 20 38 28 32 29 30 64 34 33 (box_1213) (box_1223)

private theorem box_1225 : Fills 7 40 38 64 60 60 66 :=
  @Fills.splitB 7 20 20 38 32 32 30 30 60 33 33 (box_1223) (box_1223)

private theorem box_1226 : Fills 7 79 38 124 119 0 133 :=
  @Fills.splitB 7 39 40 38 60 64 59 60 0 67 66 (box_1224) (box_1225)

private theorem box_1227 : Fills 7 10 2 0 0 7 35 :=
  check_sound (decodeTree 16 63 966429279171545741744740668653093962652899807582490157214858681477501013728807229672972772799362768333338547404626390600192969181479156505109644894019847492022131395264579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1228 : Fills 7 19 2 0 1 7 63 :=
  @Fills.splitB 7 9 10 2 0 0 1 0 7 28 35 (box_815.swap23) (box_1227)

private theorem box_1229 : Fills 7 10 2 1 1 6 28 :=
  check_sound (decodeTree 16 63 16213992765385323963076812680491754689010268982300895046178628287460203648765686647488796241608460187094638289273441194049426863441878760124766257483609801873295358036511931895891).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1230 : Fills 7 20 2 1 1 6 63 :=
  @Fills.splitB 7 10 10 2 0 1 0 1 6 35 28 (box_1227) (box_1229)

private theorem box_1231 : Fills 7 39 2 1 2 6 126 :=
  @Fills.splitB 7 19 20 2 0 1 1 1 6 63 63 (box_1228) (box_1230)

private theorem box_1232 : Fills 7 10 6 1 3 18 33 :=
  @Fills.splitB 7 4 6 6 0 1 2 1 18 13 20 (box_749.swap23) (box_898.swap23)

private theorem box_1233 : Fills 7 8 7 1 1 22 27 :=
  @Fills.splitC 7 8 3 4 1 0 1 0 8 14 27 (box_1174.swap23) (box_1216)

private theorem box_1234 : Fills 7 10 7 3 1 20 31 :=
  @Fills.splitB 7 2 8 7 2 1 0 1 20 4 27 (box_980.swap23) (box_1233)

private theorem box_1235 : Fills 7 10 13 4 4 38 30 :=
  @Fills.splitC 7 10 6 7 1 3 3 1 18 20 30 (box_1232) (box_1234)

private theorem box_1236 : Fills 7 10 13 9 6 33 22 :=
  @Fills.splitC 7 10 6 7 4 5 2 4 16 17 22 (box_1142) (box_753)

private theorem box_1237 : Fills 7 20 13 13 10 29 52 :=
  @Fills.splitB 7 10 10 13 4 9 4 6 29 30 22 (box_1235) (box_1236)

private theorem box_1238 : Fills 7 39 13 24 20 18 103 :=
  @Fills.splitB 7 19 20 13 11 13 10 10 18 51 52 (box_1202) (box_1237)

private theorem box_1239 : Fills 7 19 26 22 20 62 40 :=
  @Fills.splitC 7 19 13 13 11 11 10 10 31 31 40 (box_1202) (box_1202)

private theorem box_1240 : Fills 2 10 4 0 2 4 9 :=
  check_sound (decodeTree 8 63 140360515535522465191838490011678070066886964973699699469082587354299809510331361685349744888999694379).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1241 : Fills 5 10 2 0 0 5 25 :=
  check_sound (decodeTree 16 63 150373779360347294750505734558227605569499945027637526495485255508686629475857620353271266231712350275).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1242 : Fills 5 10 2 0 2 4 25 :=
  check_sound (decodeTree 16 63 57601913279429927232053825489911445581311045999057111157330104254043790460277519243774957714223684202324232167552271230802165607048603690498158885844306928804495443).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1243 : Fills 5 10 4 0 2 9 25 :=
  @Fills.splitC 5 10 2 2 0 0 0 2 5 4 25 (box_1241) (box_1242)

private theorem box_1244 : Fills 7 10 4 0 2 13 34 :=
  @Fills.splitA 2 5 10 4 0 0 2 4 9 9 25 (box_1240) (box_1243)

private theorem box_1245 : Fills 7 2 9 1 1 29 5 :=
  check_sound (decodeTree 32 63 146158502418105347139246146445917740221520710537579850761873263839209875554279083577852482415321468892949417044107452044746636274349365660464912450233715645357575050484746338304602709143295361156).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1246 : Fills 7 10 9 2 2 28 32 :=
  @Fills.splitB 7 2 8 9 1 1 1 1 28 5 27 (box_1245) (box_1217)

private theorem box_1247 : Fills 7 10 13 2 4 41 32 :=
  @Fills.splitC 7 10 4 9 0 2 2 2 13 28 32 (box_1244) (box_1246)

private theorem box_1248 : Fills 7 10 6 2 2 19 29 :=
  @Fills.splitB 7 4 6 6 1 1 1 1 19 11 18 (box_807.swap23) (box_898)

private theorem box_1249 : Fills 7 10 13 7 6 36 24 :=
  @Fills.splitC 7 10 6 7 2 5 2 4 19 17 24 (box_1248) (box_753)

private theorem box_1250 : Fills 7 20 13 9 10 34 56 :=
  @Fills.splitB 7 10 10 13 2 7 4 6 34 32 24 (box_1247) (box_1249)

private theorem box_1251 : Fills 7 5 2 0 0 6 20 :=
  check_sound (decodeTree 16 63 153961066732975606115369215512455735037702021695377656279874345688245560436256619546260933591845827231598989942834).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1252 : Fills 7 5 2 0 2 6 13 :=
  check_sound (decodeTree 8 63 7791573804789701251474319847718455958365414746235767205737314321598060688862108840986).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1253 : Fills 7 10 2 0 2 6 33 :=
  @Fills.splitB 7 5 5 2 0 0 0 2 6 20 13 (box_1251) (box_1252)

private theorem box_1254 : Fills 7 5 3 0 0 9 20 :=
  check_sound (decodeTree 16 63 3433446519706070036905959729988774369879462712698964668123289709749538283565307210601691727096635594198730690508600811667178425465269670034073785112750338098).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1255 : Fills 7 10 3 0 3 9 33 :=
  @Fills.splitB 7 5 5 3 0 0 3 0 9 13 20 (box_824.swap23) (box_1254)

private theorem box_1256 : Fills 7 4 8 2 2 24 10 :=
  @Fills.splitC 7 4 4 4 1 1 1 1 12 12 10 (box_393) (box_393)

private theorem box_1257 : Fills 7 6 4 0 0 14 21 :=
  check_sound (decodeTree 16 63 1284604853821054688610880310035058560878591161794217311851759156684183370162542314902528675796279950937914058734898751520244181339285649023232906163207836732925428533271763484030496893510028113943354534354994).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1258 : Fills 7 6 8 1 1 25 20 :=
  @Fills.splitC 7 6 4 4 0 1 0 1 14 11 20 (box_1257) (box_807)

private theorem box_1259 : Fills 7 10 8 3 3 23 30 :=
  @Fills.splitB 7 4 6 8 2 1 2 1 23 10 20 (box_1256) (box_1258)

private theorem box_1260 : Fills 7 10 11 3 6 32 30 :=
  @Fills.splitC 7 10 3 8 0 3 3 3 9 23 30 (box_1255) (box_1259)

private theorem box_1261 : Fills 7 10 13 3 8 38 30 :=
  @Fills.splitC 7 10 2 11 0 3 2 6 6 32 30 (box_1253) (box_1260)

private theorem box_1262 : Fills 7 20 13 10 15 31 55 :=
  @Fills.splitB 7 10 10 13 3 7 8 7 31 30 25 (box_1261) (box_848.swap23)

private theorem box_1263 : Fills 7 20 26 19 25 65 46 :=
  @Fills.splitC 7 20 13 13 9 10 10 15 34 31 46 (box_1250) (box_1262)

private theorem box_1264 : Fills 7 39 26 41 45 43 86 :=
  @Fills.splitB 7 19 20 26 22 19 20 25 43 40 46 (box_1239) (box_1263)

private theorem box_1265 : Fills 7 39 39 65 65 61 62 :=
  @Fills.splitC 7 39 13 26 24 41 20 45 18 43 62 (box_1238) (box_1264)

private theorem box_1266 : Fills 7 39 41 66 67 67 61 :=
  @Fills.splitC 7 39 2 39 1 65 2 65 6 61 61 (box_1231) (box_1265)

private theorem box_1267 : Fills 7 20 9 6 8 23 60 :=
  @Fills.splitB 7 10 10 9 3 3 4 4 23 30 30 (box_1206) (box_1206)

private theorem box_1268 : Fills 7 10 11 3 3 33 31 :=
  @Fills.splitC 7 10 4 7 0 3 2 1 13 20 31 (box_1244) (box_1234)

private theorem box_1269 : Fills 7 10 11 6 4 30 26 :=
  @Fills.splitC 7 10 4 7 1 5 1 3 13 17 26 (box_1144) (box_847.swap23)

private theorem box_1270 : Fills 7 20 11 9 7 27 57 :=
  @Fills.splitB 7 10 10 11 3 6 3 4 27 31 26 (box_1268) (box_1269)

private theorem box_1271 : Fills 7 20 20 15 15 50 51 :=
  @Fills.splitC 7 20 9 11 6 9 8 7 23 27 51 (box_1267) (box_1270)

private theorem box_1272 : Fills 7 20 10 10 10 22 54 :=
  @Fills.splitB 7 10 10 10 5 5 5 5 22 27 27 (box_1146) (box_1146)

private theorem box_1273 : Fills 7 20 10 9 8 24 55 :=
  @Fills.splitB 7 10 10 10 4 5 3 5 24 29 26 (box_1210) (box_1143)

private theorem box_1274 : Fills 7 20 20 19 18 46 45 :=
  @Fills.splitC 7 20 10 10 10 9 10 8 22 24 45 (box_1272) (box_1273)

private theorem box_1275 : Fills 7 40 20 34 33 31 96 :=
  @Fills.splitB 7 20 20 20 15 19 15 18 31 51 45 (box_1271) (box_1274)

private theorem box_1276 : Fills 7 2 7 2 1 21 3 :=
  check_sound (decodeTree 16 63 2720245321708346986880324159564341804946928384719129838453968790473757579528906206267793100449879695272630307285485234122522932).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1277 : Fills 7 10 7 3 2 20 30 :=
  @Fills.splitB 7 2 8 7 2 1 1 1 20 3 27 (box_1276) (box_1233)

private theorem box_1278 : Fills 7 10 10 3 5 29 30 :=
  @Fills.splitC 7 10 3 7 0 3 3 2 9 20 30 (box_1255) (box_1277)

private theorem box_1279 : Fills 7 20 10 8 10 24 57 :=
  @Fills.splitB 7 10 10 10 3 5 5 5 24 30 27 (box_1278) (box_1146)

private theorem box_1280 : Fills 7 10 7 3 4 20 28 :=
  @Fills.splitB 7 2 8 7 2 1 1 3 20 3 25 (box_1276) (box_1008.swap23)

private theorem box_1281 : Fills 7 10 11 4 7 32 27 :=
  @Fills.splitC 7 10 4 7 1 3 3 4 12 20 27 (box_750) (box_1280)

private theorem box_1282 : Fills 7 20 11 7 10 29 58 :=
  @Fills.splitB 7 10 10 11 3 4 3 7 29 31 27 (box_1268) (box_1281)

private theorem box_1283 : Fills 7 20 21 15 20 53 50 :=
  @Fills.splitC 7 20 10 11 8 7 10 10 24 29 50 (box_1279) (box_1282)

private theorem box_1284 : Fills 7 4 5 0 1 16 14 :=
  check_sound (decodeTree 8 63 140394222828418927240801537947015286019922384284784064672225254232073879891086799929032764369591234074).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1285 : Fills 7 10 5 1 3 15 32 :=
  @Fills.splitB 7 4 6 5 0 1 1 2 15 14 18 (box_1284) (box_582)

private theorem box_1286 : Fills 7 10 11 4 4 32 29 :=
  @Fills.splitC 7 10 5 6 1 3 3 1 15 17 29 (box_1285) (box_1195)

private theorem box_1287 : Fills 7 20 11 10 8 26 55 :=
  @Fills.splitB 7 10 10 11 4 6 4 4 26 29 26 (box_1286) (box_1269)

private theorem box_1288 : Fills 7 20 21 18 18 50 47 :=
  @Fills.splitC 7 20 10 11 8 10 10 8 24 26 47 (box_1279) (box_1287)

private theorem box_1289 : Fills 7 40 21 33 38 35 97 :=
  @Fills.splitB 7 20 20 21 15 18 20 18 35 50 47 (box_1283) (box_1288)

private theorem box_1290 : Fills 7 40 41 67 71 66 63 :=
  @Fills.splitC 7 40 20 21 34 33 33 38 31 35 63 (box_1275) (box_1289)

private theorem box_1291 : Fills 7 79 41 133 138 0 124 :=
  @Fills.splitB 7 39 40 41 66 67 67 71 0 61 63 (box_1266) (box_1290)

private theorem box_1292 : Fills 7 79 79 257 257 0 0 :=
  @Fills.splitC 7 79 38 41 124 133 119 138 0 0 0 (box_1226) (box_1291)

private theorem box_1293 : Fills 14 79 79 514 0 0 0 :=
  @Fills.splitA 7 7 79 79 257 257 0 0 0 0 0 (box_1292) (box_1292)

private theorem box_1294 : Fills 7 3 7 1 1 23 8 :=
  check_sound (decodeTree 16 63 4806262007991273081680587626364109751336121063963613710046253571054185413417996720557105760705881878531991447859311812366228857565068869699744127888417058025884943976792106180876062850826881303576628).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1295 : Fills 14 3 7 2 0 46 16 :=
  @Fills.splitA 7 7 3 7 1 1 0 23 23 8 8 (box_1294) (box_1294)

private theorem box_1296 : Fills 2 6 7 0 0 7 6 :=
  check_sound (decodeTree 8 63 140394691328097261918557656235451505509826479570519670934774895500596398970474646262447877108009906204).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1297 : Fills 2 6 7 1 0 6 5 :=
  check_sound (decodeTree 8 63 140394691328097261918557656235451505509826479570519670934774895500596398970474646262447877108009906204).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1298 : Fills 2 12 7 1 0 6 11 :=
  @Fills.splitB 2 6 6 7 0 1 0 0 6 6 5 (box_1296) (box_1297)

private theorem box_1299 : Fills 12 6 3 0 0 18 36 :=
  @Fills.splitA 6 6 6 3 0 0 0 9 9 18 18 (box_1133) (box_1133)

private theorem box_1300 : Fills 12 12 3 0 0 18 72 :=
  @Fills.splitB 12 6 6 3 0 0 0 0 18 36 36 (box_1299) (box_1299)

private theorem box_1301 : Fills 12 6 2 0 0 12 36 :=
  check_sound (decodeTree 32 63 17726927235122968187219078631991327668535403867837448397723459205940093497707890570751680535865050279328261840949037257503661396947701743512680708922191136314442606974147606672527048218503964779213647910380499795649638789466868952127934851035936159237480275474812075237701779650).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1302 : Fills 12 12 2 0 0 12 72 :=
  @Fills.splitB 12 6 6 2 0 0 0 0 12 36 36 (box_1301) (box_1301)

private theorem box_1303 : Fills 12 6 2 0 0 11 39 :=
  check_sound (decodeTree 32 63 7061427710480604853943301442167007756737877586882413675812705834735878562496666859125403007570145381116816227816299239788715652600033424755906002583679704029140820338239912615966059695084887161845491801490440145022925970819430723173487497904322).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1304 : Fills 12 6 2 0 1 11 33 :=
  check_sound (decodeTree 16 63 16213991859371810619661879719588860614438990858216497884807003069881673878392559571479700666129686136778182808169986155839660541913320216648525883014576150980776322286789058322530).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1305 : Fills 12 12 2 0 1 11 72 :=
  @Fills.splitB 12 6 6 2 0 0 0 1 11 39 33 (box_1303) (box_1304)

private theorem box_1306 : Fills 12 12 4 0 1 23 72 :=
  @Fills.splitC 12 12 2 2 0 0 0 1 12 11 72 (box_1302) (box_1305)

private theorem box_1307 : Fills 12 12 7 0 1 41 72 :=
  @Fills.splitC 12 12 3 4 0 0 0 1 18 23 72 (box_1300) (box_1306)

private theorem box_1308 : Fills 14 12 7 1 0 47 83 :=
  @Fills.splitA 2 12 12 7 1 0 0 6 41 11 72 (box_1298) (box_1307)

private theorem box_1309 : Fills 14 15 7 3 0 45 99 :=
  @Fills.splitB 14 3 12 7 2 1 0 0 45 16 83 (box_1295) (box_1308)

private theorem box_1310 : Fills 6 7 4 0 0 12 21 :=
  check_sound (decodeTree 16 63 15836207370080038726916653787858779222656685162682784588977899111221153838360135419589312481867892532374140575521305591787467554691620625394307558943788295204159160371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1311 : Fills 6 7 4 2 1 8 19 :=
  check_sound (decodeTree 8 63 3130895791045468740061966898353042015209455398896471886416270855012601910864124955490411923468617459060557063917046194756186926056132993975415387).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1312 : Fills 6 7 8 2 1 20 19 :=
  @Fills.splitC 6 7 4 4 0 2 0 1 12 8 19 (box_1310) (box_1311)

private theorem box_1313 : Fills 8 7 2 0 2 6 27 :=
  check_sound (decodeTree 32 63 6210279652911832322372179198304273329574721171739141055338037778903658826475962004023000371799923654573796203395573383913889611440475695300654928197163364552496176297499032058844426299734003081237069872670421857371120683641646153858).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1314 : Fills 6 7 6 0 1 18 20 :=
  @Fills.splitB 6 3 4 6 0 0 0 1 18 9 11 (box_1133.swap23) (box_685)

private theorem box_1315 : Fills 8 7 6 1 0 23 26 :=
  @Fills.splitA 2 6 7 6 1 0 0 5 18 6 20 (box_1297.swap23) (box_1314)

private theorem box_1316 : Fills 8 7 8 1 2 29 26 :=
  @Fills.splitC 8 7 2 6 0 1 2 0 6 23 26 (box_1313) (box_1315)

private theorem box_1317 : Fills 14 7 8 3 0 49 45 :=
  @Fills.splitA 6 8 7 8 2 1 0 20 29 19 26 (box_1312) (box_1316)

private theorem box_1318 : Fills 7 8 8 2 2 24 25 :=
  @Fills.splitC 7 8 4 4 1 1 1 1 12 12 25 (box_1050) (box_1050)

private theorem box_1319 : Fills 14 8 8 4 0 48 50 :=
  @Fills.splitA 7 7 8 8 2 2 0 24 24 25 25 (box_1318) (box_1318)

private theorem box_1320 : Fills 14 15 8 7 0 45 95 :=
  @Fills.splitB 14 7 8 8 3 4 0 0 45 45 50 (box_1317) (box_1319)

private theorem box_1321 : Fills 14 15 15 10 0 90 92 :=
  @Fills.splitC 14 15 7 8 3 7 0 0 45 45 92 (box_1309) (box_1320)

private theorem box_1322 : Fills 14 6 6 2 0 38 38 :=
  @Fills.splitA 7 7 6 6 1 1 0 19 19 19 19 (box_875) (box_875)

private theorem box_1323 : Fills 14 9 6 4 0 36 54 :=
  @Fills.splitA 7 7 9 6 2 2 0 18 18 27 27 (box_1194) (box_1194)

private theorem box_1324 : Fills 14 15 6 6 0 34 92 :=
  @Fills.splitB 14 6 9 6 2 4 0 0 34 38 54 (box_1322) (box_1323)

private theorem box_1325 : Fills 6 3 4 1 0 11 7 :=
  check_sound (decodeTree 8 63 1650326158228918820292646377479739470618131362143938999235520082).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1326 : Fills 6 7 4 2 0 10 17 :=
  @Fills.splitB 6 3 4 4 1 1 0 0 10 7 10 (box_1325) (box_682)

private theorem box_1327 : Fills 6 3 5 0 0 15 9 :=
  check_sound (decodeTree 16 63 2583038226081302005711134378302482158499563716276873024466005352220626041160861738246602755693062670121498593671537467442).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1328 : Fills 6 4 5 1 1 14 9 :=
  check_sound (decodeTree 8 63 1900922770468849334070691697491466181058103894595413454181958242518302273659628570).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1329 : Fills 6 7 5 1 1 14 18 :=
  @Fills.splitB 6 3 4 5 0 1 0 1 14 9 9 (box_1327) (box_1328)

private theorem box_1330 : Fills 6 7 9 3 1 24 16 :=
  @Fills.splitC 6 7 4 5 2 1 0 1 10 14 16 (box_1326) (box_1329)

private theorem box_1331 : Fills 4 7 3 0 3 3 17 :=
  check_sound (decodeTree 16 63 788040170899314789390487153823442430169971114378473492570841613981868845745703410585025797535541148494415309616775219).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1332 : Fills 4 7 3 0 3 6 10 :=
  check_sound (decodeTree 8 63 29729732321230981705623416994190292644312011965604576702732066147413924348780571).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1333 : Fills 8 7 3 0 3 9 27 :=
  @Fills.splitA 4 4 7 3 0 0 3 3 6 17 10 (box_1331) (box_1332)

private theorem box_1334 : Fills 8 7 9 1 3 32 26 :=
  @Fills.splitC 8 7 3 6 0 1 3 0 9 23 26 (box_1333) (box_1315)

private theorem box_1335 : Fills 14 7 9 4 0 56 42 :=
  @Fills.splitA 6 8 7 9 3 1 0 24 32 16 26 (box_1330) (box_1334)

private theorem box_1336 : Fills 14 15 9 9 0 51 89 :=
  @Fills.splitB 14 7 8 9 4 5 0 0 51 42 47 (box_1335) (box_1123.swap23)

private theorem box_1337 : Fills 14 15 15 15 0 85 83 :=
  @Fills.splitC 14 15 6 9 6 9 0 0 34 51 83 (box_1324) (box_1336)

private theorem box_1338 : Fills 14 30 15 25 0 75 175 :=
  @Fills.splitB 14 15 15 15 10 15 0 0 75 92 83 (box_1321) (box_1337)

private theorem box_1339 : Fills 14 30 30 50 0 150 150 :=
  @Fills.splitC 14 30 15 15 25 25 0 0 75 75 150 (box_1338) (box_1338)

private theorem box_1340 : Fills 14 60 30 100 0 100 300 :=
  @Fills.splitB 14 30 30 30 50 50 0 0 100 150 150 (box_1339) (box_1339)

private theorem box_1341 : Fills 14 60 60 200 0 200 200 :=
  @Fills.splitC 14 60 30 30 100 100 0 0 100 100 200 (box_1340) (box_1340)

private theorem box_1342 : Fills 14 120 60 400 0 0 400 :=
  @Fills.splitB 14 60 60 60 200 200 0 0 0 200 200 (box_1341) (box_1341)

private theorem box_1343 : Fills 14 120 120 800 0 0 0 :=
  @Fills.splitC 14 120 60 60 400 400 0 0 0 0 0 (box_1342) (box_1342)

private theorem box_1344 : Fills 6 7 10 2 2 28 17 :=
  @Fills.splitC 6 7 5 5 1 1 1 1 14 14 17 (box_1329) (box_1329)

private theorem box_1345 : Fills 6 7 4 1 0 11 19 :=
  @Fills.splitB 6 3 4 4 0 1 0 0 11 9 10 (box_723.swap23) (box_682)

private theorem box_1346 : Fills 6 7 10 1 1 29 19 :=
  @Fills.splitC 6 7 4 6 1 0 0 1 11 18 19 (box_1345) (box_1314)

private theorem box_1347 : Fills 6 14 10 3 3 27 36 :=
  @Fills.splitB 6 7 7 10 2 1 2 1 27 17 19 (box_1344) (box_1346)

private theorem box_1348 : Fills 6 14 20 6 6 54 33 :=
  @Fills.splitC 6 14 10 10 3 3 3 3 27 27 33 (box_1347) (box_1347)

private theorem box_1349 : Fills 6 4 5 0 0 15 12 :=
  check_sound (decodeTree 16 63 4563833507962096943185586743874405247756530281077571579771201692823251976368470023224836976513580063749443713727641571782422139812707317031041827665310464647377048443431036274720869054780055602).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1350 : Fills 6 8 5 1 1 14 21 :=
  @Fills.splitB 6 4 4 5 0 1 0 1 14 12 9 (box_1349) (box_1328)

private theorem box_1351 : Fills 6 8 10 2 2 28 20 :=
  @Fills.splitC 6 8 5 5 1 1 1 1 14 14 20 (box_1350) (box_1350)

private theorem box_1352 : Fills 6 15 10 4 4 26 37 :=
  @Fills.splitB 6 7 8 10 2 2 2 2 26 17 20 (box_1344) (box_1351)

private theorem box_1353 : Fills 6 4 5 0 1 15 11 :=
  check_sound (decodeTree 8 63 36794544173833404439906328897131518825443554394155698858673067827658445673484813192836358703809630911086602).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1354 : Fills 6 8 5 1 2 14 20 :=
  @Fills.splitB 6 4 4 5 0 1 1 1 14 11 9 (box_1353) (box_1328)

private theorem box_1355 : Fills 6 8 10 2 4 28 19 :=
  @Fills.splitC 6 8 5 5 1 1 2 2 14 14 19 (box_1354) (box_1354)

private theorem box_1356 : Fills 6 15 10 3 5 27 38 :=
  @Fills.splitB 6 7 8 10 1 2 1 4 27 19 19 (box_1346) (box_1355)

private theorem box_1357 : Fills 6 15 20 7 9 53 34 :=
  @Fills.splitC 6 15 10 10 4 3 4 5 26 27 34 (box_1352) (box_1356)

private theorem box_1358 : Fills 6 29 20 13 15 47 67 :=
  @Fills.splitB 6 14 15 20 6 7 6 9 47 33 34 (box_1348) (box_1357)

private theorem box_1359 : Fills 6 15 10 3 3 27 39 :=
  @Fills.splitB 6 7 8 10 1 2 1 2 27 19 20 (box_1346) (box_1351)

private theorem box_1360 : Fills 6 15 20 6 6 54 36 :=
  @Fills.splitC 6 15 10 10 3 3 3 3 27 27 36 (box_1359) (box_1359)

private theorem box_1361 : Fills 6 15 20 8 8 52 33 :=
  @Fills.splitC 6 15 10 10 4 4 4 4 26 26 33 (box_1352) (box_1352)

private theorem box_1362 : Fills 6 30 20 14 14 46 69 :=
  @Fills.splitB 6 15 15 20 6 8 6 8 46 36 33 (box_1360) (box_1361)

private theorem box_1363 : Fills 6 59 20 27 29 33 136 :=
  @Fills.splitB 6 29 30 20 13 14 15 14 33 67 69 (box_1358) (box_1362)

private theorem box_1364 : Fills 6 7 6 0 2 18 19 :=
  @Fills.splitB 6 3 4 6 0 0 1 1 18 8 11 (box_1134.swap23) (box_685)

private theorem box_1365 : Fills 6 7 11 1 3 32 18 :=
  @Fills.splitC 6 7 5 6 1 0 1 2 14 18 18 (box_1329) (box_1364)

private theorem box_1366 : Fills 6 7 3 1 0 8 19 :=
  check_sound (decodeTree 16 63 57603670882155847550344925157376004089928516208031858130082595252516630825122098075321693174595768212067502869034798526358738154055924881749375279600834309519900723).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1367 : Fills 6 7 7 2 0 19 18 :=
  @Fills.splitC 6 7 3 4 1 1 0 0 8 11 18 (box_1366) (box_1345)

private theorem box_1368 : Fills 6 7 11 3 0 30 17 :=
  @Fills.splitC 6 7 4 7 1 2 0 0 11 19 17 (box_1345) (box_1367)

private theorem box_1369 : Fills 6 14 11 4 3 29 35 :=
  @Fills.splitB 6 7 7 11 1 3 3 0 29 18 17 (box_1365) (box_1368)

private theorem box_1370 : Fills 6 14 21 7 6 56 32 :=
  @Fills.splitC 6 14 10 11 3 4 3 3 27 29 32 (box_1347) (box_1369)

private theorem box_1371 : Fills 6 4 6 3 0 15 7 :=
  check_sound (decodeTree 8 63 398614108463917287633560667216569324535466041745402034621569469898532306119611377485665819203495134624440401929662932918767549281030711353626708).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1372 : Fills 6 4 6 0 0 18 12 :=
  check_sound (decodeTree 16 63 723057929571519246156117542043725071628266546596780293802818965516865069517043504369159466988855752276019017557281748694322110654870629601263552883725788902375800040459428259877876717641103723529229038936058722385310318644).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1373 : Fills 6 8 6 3 0 15 19 :=
  @Fills.splitB 6 4 4 6 3 0 0 0 15 7 12 (box_1371) (box_1372)

private theorem box_1374 : Fills 6 8 11 4 1 29 18 :=
  @Fills.splitC 6 8 5 6 1 3 1 0 14 15 18 (box_1350) (box_1373)

private theorem box_1375 : Fills 6 15 11 5 4 28 36 :=
  @Fills.splitB 6 7 8 11 1 4 3 1 28 18 18 (box_1365) (box_1374)

private theorem box_1376 : Fills 6 15 21 9 8 54 32 :=
  @Fills.splitC 6 15 10 11 4 5 4 4 26 28 32 (box_1352) (box_1375)

private theorem box_1377 : Fills 6 29 21 16 14 47 64 :=
  @Fills.splitB 6 14 15 21 7 9 6 8 47 32 32 (box_1370) (box_1376)

private theorem box_1378 : Fills 6 6 4 1 0 11 16 :=
  check_sound (decodeTree 16 63 76568411710218716461349614090072993165011370253350284598884523515194886941422133320116583955174610173896470365426743603299817088892900590890002836336532644064809426083111382065951241575897860745527347).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1379 : Fills 6 6 10 1 1 29 16 :=
  @Fills.splitC 6 6 4 6 1 0 0 1 11 18 16 (box_1378) (box_1135.swap23)

private theorem box_1380 : Fills 6 13 10 3 3 27 33 :=
  @Fills.splitB 6 6 7 10 1 2 1 2 27 16 17 (box_1379) (box_1344)

private theorem box_1381 : Fills 6 6 5 0 0 15 18 :=
  @Fills.splitB 6 3 3 5 0 0 0 0 15 9 9 (box_1327) (box_1327)

private theorem box_1382 : Fills 6 6 11 0 1 32 18 :=
  @Fills.splitC 6 6 5 6 0 0 0 1 15 17 18 (box_1381) (box_1135)

private theorem box_1383 : Fills 6 3 5 0 3 14 6 :=
  check_sound (decodeTree 8 63 432412479309081693262975206671715487998364288844265161166234464173594).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1384 : Fills 6 7 5 1 3 13 17 :=
  @Fills.splitB 6 3 4 5 0 1 3 0 13 6 11 (box_1383) (box_650.swap23)

private theorem box_1385 : Fills 6 7 6 3 1 15 15 :=
  @Fills.splitB 6 3 4 6 0 3 0 1 15 9 6 (box_1133.swap23) (box_720)

private theorem box_1386 : Fills 6 7 11 4 4 28 14 :=
  @Fills.splitC 6 7 5 6 1 3 3 1 13 15 14 (box_1384) (box_1385)

private theorem box_1387 : Fills 6 13 11 4 5 28 32 :=
  @Fills.splitB 6 6 7 11 0 4 1 4 28 18 14 (box_1382) (box_1386)

private theorem box_1388 : Fills 6 13 21 7 8 55 29 :=
  @Fills.splitC 6 13 10 11 3 4 3 5 27 28 29 (box_1380) (box_1387)

private theorem box_1389 : Fills 6 8 5 0 3 14 22 :=
  @Fills.splitB 6 2 6 5 0 0 2 1 14 4 18 (box_649.swap23) (box_1162.swap23)

private theorem box_1390 : Fills 6 8 10 1 4 28 21 :=
  @Fills.splitC 6 8 5 5 0 1 3 1 14 14 21 (box_1389) (box_1350)

private theorem box_1391 : Fills 6 4 5 2 1 12 8 :=
  check_sound (decodeTree 8 63 8961582205518906753225630858049071194542594565203104526655003954033650435259037979350141384267957652570).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1392 : Fills 6 8 5 3 1 11 19 :=
  @Fills.splitB 6 4 4 5 2 1 1 0 11 8 11 (box_1391) (box_650.swap23)

private theorem box_1393 : Fills 6 8 10 4 2 25 18 :=
  @Fills.splitC 6 8 5 5 1 3 1 1 14 11 18 (box_1350) (box_1392)

private theorem box_1394 : Fills 6 16 10 5 6 24 39 :=
  @Fills.splitB 6 8 8 10 1 4 4 2 24 21 18 (box_1390) (box_1393)

private theorem box_1395 : Fills 6 8 6 0 2 18 22 :=
  @Fills.splitB 6 4 4 6 0 0 1 1 18 11 11 (box_685) (box_685)

private theorem box_1396 : Fills 6 8 11 1 3 32 21 :=
  @Fills.splitC 6 8 5 6 1 0 1 2 14 18 21 (box_1350) (box_1395)

private theorem box_1397 : Fills 6 16 11 5 4 28 39 :=
  @Fills.splitB 6 8 8 11 1 4 3 1 28 21 18 (box_1396) (box_1374)

private theorem box_1398 : Fills 6 16 21 10 10 52 34 :=
  @Fills.splitC 6 16 10 11 5 5 6 4 24 28 34 (box_1394) (box_1397)

private theorem box_1399 : Fills 6 29 21 17 18 45 63 :=
  @Fills.splitB 6 13 16 21 7 10 8 10 45 29 34 (box_1388) (box_1398)

private theorem box_1400 : Fills 6 29 42 33 32 92 47 :=
  @Fills.splitC 6 29 21 21 16 17 14 18 47 45 47 (box_1377) (box_1399)

private theorem box_1401 : Fills 6 6 2 2 0 3 15 :=
  check_sound (decodeTree 8 63 29729633088786476866699206242222589634879838643509995490509993620364715457331283).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1402 : Fills 6 6 6 3 0 14 14 :=
  @Fills.splitC 6 6 2 4 2 1 0 0 3 11 14 (box_1401) (box_1378)

private theorem box_1403 : Fills 6 6 12 3 1 32 14 :=
  @Fills.splitC 6 6 6 6 3 0 0 1 14 18 14 (box_1402) (box_1135.swap23)

private theorem box_1404 : Fills 6 8 12 2 4 33 20 :=
  @Fills.splitC 6 8 6 6 0 2 2 2 18 15 20 (box_1395) (box_711)

private theorem box_1405 : Fills 6 14 12 5 5 30 34 :=
  @Fills.splitB 6 6 8 12 3 2 1 4 30 14 20 (box_1403) (box_1404)

private theorem box_1406 : Fills 6 14 22 8 8 57 31 :=
  @Fills.splitC 6 14 10 12 3 5 3 5 27 30 31 (box_1347) (box_1405)

private theorem box_1407 : Fills 6 8 11 3 3 29 19 :=
  @Fills.splitC 6 8 5 6 1 2 1 2 14 15 19 (box_1350) (box_711)

private theorem box_1408 : Fills 6 8 11 0 5 32 22 :=
  @Fills.splitC 6 8 5 6 0 0 3 2 14 18 22 (box_1389) (box_1395)

private theorem box_1409 : Fills 6 16 11 3 8 29 41 :=
  @Fills.splitB 6 8 8 11 3 0 3 5 29 19 22 (box_1407) (box_1408)

private theorem box_1410 : Fills 6 16 22 8 12 57 36 :=
  @Fills.splitC 6 16 11 11 5 3 4 8 28 29 36 (box_1397) (box_1409)

private theorem box_1411 : Fills 6 30 22 16 20 49 67 :=
  @Fills.splitB 6 14 16 22 8 8 8 12 49 31 36 (box_1406) (box_1410)

private theorem box_1412 : Fills 6 30 42 30 34 95 53 :=
  @Fills.splitC 6 30 20 22 14 16 14 20 46 49 53 (box_1362) (box_1411)

private theorem box_1413 : Fills 6 59 42 63 66 62 100 :=
  @Fills.splitB 6 29 30 42 33 30 32 34 62 47 53 (box_1400) (box_1412)

private theorem box_1414 : Fills 6 59 62 90 95 95 73 :=
  @Fills.splitC 6 59 20 42 27 63 29 66 33 62 73 (box_1363) (box_1413)

private theorem box_1415 : Fills 6 15 2 1 1 5 39 :=
  check_sound (decodeTree 32 63 156931708387841930704612130992353803005574139840785817455164144918586226444358159376949246780075593214966274870832944636179209478700924599421273858549939893925631082414034188403457089197840358549329281251).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1416 : Fills 6 16 2 1 1 5 42 :=
  check_sound (decodeTree 32 63 118062295471871220254641976957531705590913589255078779407963029338520244008176442647639245815275099573822217851195360606641191668562559339075959455766021458707349504259).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1417 : Fills 6 31 2 2 2 4 81 :=
  @Fills.splitB 6 15 16 2 1 1 1 1 4 39 42 (box_1415) (box_1416)

private theorem box_1418 : Fills 6 15 2 0 0 6 45 :=
  check_sound (decodeTree 32 63 3996626449144108818130482464300536344857258507732789495562798701433234303911493150507136550369173224279646495631019610369958814446604943322356304500148080425223756018876643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1419 : Fills 6 31 2 1 1 5 87 :=
  @Fills.splitB 6 15 16 2 0 1 0 1 5 45 42 (box_1418) (box_1416)

private theorem box_1420 : Fills 6 62 2 3 3 3 168 :=
  @Fills.splitB 6 31 31 2 2 1 2 1 3 81 87 (box_1417) (box_1419)

private theorem box_1421 : Fills 6 5 7 0 0 21 15 :=
  @Fills.splitC 6 5 3 4 0 0 0 0 9 12 15 (box_1327.swap23) (box_1349.swap23)

private theorem box_1422 : Fills 6 5 7 2 1 19 11 :=
  check_sound (decodeTree 16 63 4149583600199801648582047365610345755410193626959238983409943675703583616689276046608198064486190123626304151988587745587323067854623159017951241792216895477138131625667334756700212).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1423 : Fills 6 10 7 2 1 19 26 :=
  @Fills.splitB 6 5 5 7 0 2 0 1 19 15 11 (box_1421) (box_1422)

private theorem box_1424 : Fills 6 10 14 4 2 38 24 :=
  @Fills.splitC 6 10 7 7 2 2 1 1 19 19 24 (box_1423) (box_1423)

private theorem box_1425 : Fills 6 5 6 0 2 18 13 :=
  check_sound (decodeTree 16 63 4563763618704585469720627046287277647402923293761342901315135510202711893144361888233954234001148443865559036413274838093354463907894984647102912143069905670523392658754926513081641920044273716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1426 : Fills 6 10 6 0 3 18 27 :=
  @Fills.splitB 6 5 5 6 0 0 2 1 18 13 14 (box_1425) (box_1162)

private theorem box_1427 : Fills 6 5 8 2 0 22 12 :=
  @Fills.splitC 6 5 4 4 1 1 0 0 11 11 12 (box_650) (box_650)

private theorem box_1428 : Fills 6 5 3 0 1 9 13 :=
  check_sound (decodeTree 16 63 32602026706075682750496036503585511486185512607593270276894863947594224348441520293518323762).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1429 : Fills 6 5 5 1 1 14 12 :=
  check_sound (decodeTree 16 63 727049490527884429353905182171969647052989530233473213594240925988614514049944799899692787927538553703432040849174478194182042562134308).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1430 : Fills 6 5 8 1 2 23 12 :=
  @Fills.splitC 6 5 3 5 0 1 1 1 9 14 12 (box_1428) (box_1429)

private theorem box_1431 : Fills 6 10 8 3 2 21 24 :=
  @Fills.splitB 6 5 5 8 2 1 0 2 21 12 12 (box_1427) (box_1430)

private theorem box_1432 : Fills 6 10 14 3 5 39 24 :=
  @Fills.splitC 6 10 6 8 0 3 3 2 18 21 24 (box_1426) (box_1431)

private theorem box_1433 : Fills 6 20 14 7 7 35 48 :=
  @Fills.splitB 6 10 10 14 4 3 2 5 35 24 24 (box_1424) (box_1432)

private theorem box_1434 : Fills 6 5 8 0 0 24 15 :=
  @Fills.splitC 6 5 4 4 0 0 0 0 12 12 15 (box_1349.swap23) (box_1349.swap23)

private theorem box_1435 : Fills 6 10 8 1 2 23 27 :=
  @Fills.splitB 6 5 5 8 0 1 0 2 23 15 12 (box_1434) (box_1430)

private theorem box_1436 : Fills 6 10 8 4 0 20 24 :=
  @Fills.splitB 6 5 5 8 2 2 0 0 20 12 12 (box_1427) (box_1427)

private theorem box_1437 : Fills 6 10 16 5 2 43 23 :=
  @Fills.splitC 6 10 8 8 1 4 2 0 23 20 23 (box_1435) (box_1436)

private theorem box_1438 : Fills 6 5 8 0 4 24 12 :=
  check_sound (decodeTree 16 63 14745656603114541811999031773329344634939281677681593543396410139690834078704296740759137169866954205207809651979239363932756687430671084137709489647385188857669230660).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1439 : Fills 6 10 8 0 4 24 27 :=
  @Fills.splitB 6 5 5 8 0 0 0 4 24 15 12 (box_1434) (box_1438)

private theorem box_1440 : Fills 6 10 16 3 6 45 24 :=
  @Fills.splitC 6 10 8 8 3 0 2 4 21 24 24 (box_1431) (box_1439)

private theorem box_1441 : Fills 6 20 16 8 8 40 47 :=
  @Fills.splitB 6 10 10 16 5 3 2 6 40 23 24 (box_1437) (box_1440)

private theorem box_1442 : Fills 6 20 30 15 15 75 40 :=
  @Fills.splitC 6 20 14 16 7 8 7 8 35 40 40 (box_1433) (box_1441)

private theorem box_1443 : Fills 6 10 16 6 3 41 22 :=
  @Fills.splitC 6 10 8 8 2 4 3 0 21 20 22 (box_1128.swap23) (box_1436)

private theorem box_1444 : Fills 6 4 8 0 2 23 11 :=
  @Fills.splitC 6 4 2 6 0 0 1 1 5 18 11 (box_445) (box_685)

private theorem box_1445 : Fills 6 10 8 1 5 22 26 :=
  @Fills.splitB 6 4 6 8 0 1 2 3 22 11 15 (box_1444) (box_1127.swap23)

private theorem box_1446 : Fills 6 10 16 4 7 43 23 :=
  @Fills.splitC 6 10 8 8 1 3 5 2 22 21 23 (box_1445) (box_1431)

private theorem box_1447 : Fills 6 20 16 10 10 37 45 :=
  @Fills.splitB 6 10 10 16 6 4 3 7 37 22 23 (box_1443) (box_1446)

private theorem box_1448 : Fills 6 20 30 17 17 72 38 :=
  @Fills.splitC 6 20 14 16 7 10 7 10 35 37 38 (box_1433) (box_1447)

private theorem box_1449 : Fills 6 20 60 32 32 147 23 :=
  @Fills.splitC 6 20 30 30 15 17 15 17 75 72 23 (box_1442) (box_1448)

private theorem box_1450 : Fills 6 5 5 0 0 15 15 :=
  check_sound (decodeTree 16 63 361584142856867406527103075818596049475231977149934490361884022575869676683384617010561358812179902489708048158192512237499331361044257202477975403349193427805839846945926365836639678690479806827442689088010337115900846130).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1451 : Fills 6 10 5 1 1 14 27 :=
  @Fills.splitB 6 5 5 5 0 1 0 1 14 15 12 (box_1450) (box_1429)

private theorem box_1452 : Fills 6 10 10 2 2 28 26 :=
  @Fills.splitC 6 10 5 5 1 1 1 1 14 14 26 (box_1451) (box_1451)

private theorem box_1453 : Fills 6 10 20 4 4 56 24 :=
  @Fills.splitC 6 10 10 10 2 2 2 2 28 28 24 (box_1452) (box_1452)

private theorem box_1454 : Fills 6 5 10 1 1 29 13 :=
  @Fills.splitC 6 5 4 6 1 0 0 1 11 18 13 (box_650) (box_1162)

private theorem box_1455 : Fills 6 6 10 2 2 28 14 :=
  @Fills.splitC 6 6 5 5 1 1 1 1 14 14 14 (box_1104) (box_1104)

private theorem box_1456 : Fills 6 11 10 3 3 27 27 :=
  @Fills.splitB 6 5 6 10 1 2 1 2 27 13 14 (box_1454) (box_1455)

private theorem box_1457 : Fills 6 11 20 6 6 54 24 :=
  @Fills.splitC 6 11 10 10 3 3 3 3 27 27 24 (box_1456) (box_1456)

private theorem box_1458 : Fills 6 21 20 10 10 50 48 :=
  @Fills.splitB 6 10 11 20 4 6 4 6 50 24 24 (box_1453) (box_1457)

private theorem box_1459 : Fills 6 42 20 20 20 40 96 :=
  @Fills.splitB 6 21 21 20 10 10 10 10 40 48 48 (box_1458) (box_1458)

private theorem box_1460 : Fills 6 6 10 1 2 28 16 :=
  @Fills.splitC 6 6 4 6 1 0 1 1 10 18 16 (box_710.swap23) (box_1135.swap23)

private theorem box_1461 : Fills 6 14 10 2 6 27 37 :=
  @Fills.splitB 6 6 8 10 1 1 2 4 27 16 21 (box_1460) (box_1390)

private theorem box_1462 : Fills 6 14 20 5 9 54 34 :=
  @Fills.splitC 6 14 10 10 3 2 3 6 27 27 34 (box_1347) (box_1461)

private theorem box_1463 : Fills 6 14 40 11 15 108 28 :=
  @Fills.splitC 6 14 20 20 6 5 6 9 54 54 28 (box_1348) (box_1462)

private theorem box_1464 : Fills 6 14 10 4 4 26 34 :=
  @Fills.splitB 6 7 7 10 2 2 2 2 26 17 17 (box_1344) (box_1344)

private theorem box_1465 : Fills 6 14 20 8 8 52 30 :=
  @Fills.splitC 6 14 10 10 4 4 4 4 26 26 30 (box_1464) (box_1464)

private theorem box_1466 : Fills 6 28 20 14 14 46 63 :=
  @Fills.splitB 6 14 14 20 6 8 6 8 46 33 30 (box_1348) (box_1465)

private theorem box_1467 : Fills 6 8 6 2 1 15 21 :=
  @Fills.splitB 6 4 4 6 1 1 0 1 15 11 10 (box_1378.swap23) (box_710)

private theorem box_1468 : Fills 6 8 10 3 1 26 20 :=
  @Fills.splitC 6 8 4 6 1 2 0 1 11 15 20 (box_1125) (box_1467)

private theorem box_1469 : Fills 6 14 10 5 4 24 34 :=
  @Fills.splitB 6 6 8 10 2 3 3 1 24 14 20 (box_1105) (box_1468)

private theorem box_1470 : Fills 6 14 20 8 7 51 31 :=
  @Fills.splitC 6 14 10 10 3 5 3 4 27 24 31 (box_1347) (box_1469)

private theorem box_1471 : Fills 6 8 4 0 2 12 21 :=
  check_sound (decodeTree 16 63 361578585454637414281716267191370731654355986618381742484241969693684091483146332784133544809925471516160195053506147056574698184563147098128698905765371866016717000883260755966424896796531368101799113221771515267031760963).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1472 : Fills 6 8 10 2 5 27 19 :=
  @Fills.splitC 6 8 4 6 0 2 2 3 12 15 19 (box_1471) (box_994)

private theorem box_1473 : Fills 6 14 10 3 7 26 35 :=
  @Fills.splitB 6 6 8 10 1 2 2 5 26 16 19 (box_1460) (box_1472)

private theorem box_1474 : Fills 6 14 20 7 11 52 31 :=
  @Fills.splitC 6 14 10 10 4 3 4 7 26 26 31 (box_1464) (box_1473)

private theorem box_1475 : Fills 6 28 20 15 18 44 62 :=
  @Fills.splitB 6 14 14 20 8 7 7 11 44 31 31 (box_1470) (box_1474)

private theorem box_1476 : Fills 6 28 40 29 32 90 48 :=
  @Fills.splitC 6 28 20 20 14 15 14 18 46 44 48 (box_1466) (box_1475)

private theorem box_1477 : Fills 6 42 40 40 47 79 76 :=
  @Fills.splitB 6 14 28 40 11 29 15 32 79 28 48 (box_1463) (box_1476)

private theorem box_1478 : Fills 6 42 60 60 67 119 56 :=
  @Fills.splitC 6 42 20 40 20 40 20 47 40 79 56 (box_1459) (box_1477)

private theorem box_1479 : Fills 6 62 60 92 99 87 79 :=
  @Fills.splitB 6 20 42 60 32 60 32 67 87 23 56 (box_1449) (box_1478)

private theorem box_1480 : Fills 6 62 62 95 102 90 76 :=
  @Fills.splitC 6 62 2 60 3 92 3 99 3 87 76 (box_1420) (box_1479)

private theorem box_1481 : Fills 6 121 62 185 197 0 149 :=
  @Fills.splitB 6 59 62 62 90 95 95 102 0 73 76 (box_1414) (box_1480)

private theorem box_1482 : Fills 6 9 6 0 0 18 27 :=
  @Fills.splitB 6 4 5 6 0 0 0 0 18 12 15 (box_1372) (box_1381.swap23)

private theorem box_1483 : Fills 6 3 7 0 1 19 9 :=
  check_sound (decodeTree 16 63 52387095723147344191836245856831444152117350503548607904819182108998304655474188471579777913010898997734936471575732599317856870541639142528440634769460).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1484 : Fills 6 9 7 0 3 19 27 :=
  @Fills.splitB 6 3 6 7 0 0 1 2 19 9 18 (box_1483) (box_1364.swap23)

private theorem box_1485 : Fills 6 9 13 0 3 37 27 :=
  @Fills.splitC 6 9 6 7 0 0 0 3 18 19 27 (box_1482) (box_1484)

private theorem box_1486 : Fills 6 6 6 0 2 17 17 :=
  check_sound (decodeTree 16 63 4563694001381471871451764656171966336526129144045369917203817954446621651242607744566906006283931109661772825982323343440848118547920959568756225915448730251252926939948616759155761422935883826).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1487 : Fills 6 10 6 1 3 16 27 :=
  @Fills.splitB 6 4 6 6 1 0 1 2 16 10 17 (box_710) (box_1486)

private theorem box_1488 : Fills 6 6 7 2 2 18 14 :=
  @Fills.splitC 6 6 3 4 0 2 1 1 9 9 14 (box_1126.swap23) (box_683.swap23)

private theorem box_1489 : Fills 6 10 7 3 2 17 25 :=
  @Fills.splitB 6 4 6 7 1 2 0 2 17 11 14 (box_1345.swap23) (box_1488)

private theorem box_1490 : Fills 6 10 13 4 5 33 24 :=
  @Fills.splitC 6 10 6 7 1 3 3 2 16 17 24 (box_1487) (box_1489)

private theorem box_1491 : Fills 6 19 13 4 8 33 51 :=
  @Fills.splitB 6 9 10 13 0 4 3 5 33 27 24 (box_1485) (box_1490)

private theorem box_1492 : Fills 6 4 8 1 2 21 10 :=
  @Fills.splitC 6 4 4 4 0 1 2 0 10 11 10 (box_446) (box_682)

private theorem box_1493 : Fills 6 9 8 2 3 20 24 :=
  @Fills.splitB 6 4 5 8 1 1 2 1 20 10 14 (box_1492) (box_1350.swap23)

private theorem box_1494 : Fills 6 9 16 4 6 40 22 :=
  @Fills.splitC 6 9 8 8 2 2 3 3 20 20 22 (box_1493) (box_1493)

private theorem box_1495 : Fills 6 19 16 9 12 35 46 :=
  @Fills.splitB 6 9 10 16 4 5 6 6 35 22 24 (box_1494) (box_1394.swap23)

private theorem box_1496 : Fills 6 19 29 13 20 68 42 :=
  @Fills.splitC 6 19 13 16 4 9 8 12 33 35 42 (box_1491) (box_1495)

private theorem box_1497 : Fills 6 10 14 2 2 38 28 :=
  @Fills.splitC 6 10 7 7 1 1 1 1 19 19 28 (box_1346.swap23) (box_1346.swap23)

private theorem box_1498 : Fills 6 5 4 0 3 10 13 :=
  check_sound (decodeTree 16 63 3122514231392582904805913320590939769275030515001100063376170937343656015451957927997872410390270298634474398652959010892172027575218381392523314).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1499 : Fills 6 5 7 0 4 19 13 :=
  @Fills.splitC 6 5 3 4 0 0 1 3 9 10 13 (box_1428) (box_1498)

private theorem box_1500 : Fills 6 10 7 1 5 18 27 :=
  @Fills.splitB 6 5 5 7 1 0 1 4 18 14 13 (box_1329.swap23) (box_1499)

private theorem box_1501 : Fills 6 10 14 3 6 37 25 :=
  @Fills.splitC 6 10 7 7 2 1 1 5 19 18 25 (box_1423) (box_1500)

private theorem box_1502 : Fills 6 20 14 5 8 35 53 :=
  @Fills.splitB 6 10 10 14 2 3 2 6 35 28 25 (box_1497) (box_1501)

private theorem box_1503 : Fills 6 5 8 2 3 20 11 :=
  @Fills.splitC 6 5 4 4 0 2 3 0 10 10 11 (box_1498) (box_738)

private theorem box_1504 : Fills 6 10 8 3 4 19 25 :=
  @Fills.splitB 6 5 5 8 2 1 3 1 19 11 14 (box_1503) (box_1350.swap23)

private theorem box_1505 : Fills 6 10 15 4 9 37 24 :=
  @Fills.splitC 6 10 7 8 1 3 5 4 18 19 24 (box_1500) (box_1504)

private theorem box_1506 : Fills 6 20 15 8 13 33 50 :=
  @Fills.splitB 6 10 10 15 4 4 4 9 33 26 24 (box_1352.swap23) (box_1505)

private theorem box_1507 : Fills 6 20 29 13 21 68 45 :=
  @Fills.splitC 6 20 14 15 5 8 8 13 35 33 45 (box_1502) (box_1506)

private theorem box_1508 : Fills 6 40 29 26 42 55 90 :=
  @Fills.splitB 6 20 20 29 13 13 21 21 55 45 45 (box_1507) (box_1507)

private theorem box_1509 : Fills 6 59 29 39 62 42 132 :=
  @Fills.splitB 6 19 40 29 13 26 20 42 42 42 90 (box_1496) (box_1508)

private theorem box_1510 : Fills 6 7 3 0 0 9 21 :=
  check_sound (decodeTree 16 63 32423038922446453010451284890621927227340168238722132200266636299113241217765067492161929210664855788984671731950162427371775593263444007400672898195939577006082309684814026440755).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1511 : Fills 6 7 7 2 1 17 19 :=
  @Fills.splitC 6 7 3 4 0 2 0 1 9 8 19 (box_1510) (box_1311)

private theorem box_1512 : Fills 6 3 4 0 1 10 9 :=
  check_sound (decodeTree 8 63 402536012227723008972468941005880396896381214088725271307802).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1513 : Fills 6 4 4 1 2 9 9 :=
  check_sound (decodeTree 8 63 662992972358831864785377819837919970990141415952849621856687003629000807642773469041895368804617550556549604357747182806610).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1514 : Fills 6 7 4 1 3 9 18 :=
  @Fills.splitB 6 3 4 4 0 1 1 2 9 9 9 (box_1512) (box_1513)

private theorem box_1515 : Fills 6 7 7 1 4 18 18 :=
  @Fills.splitC 6 7 3 4 0 1 1 3 9 9 18 (box_1483.swap23) (box_1514)

private theorem box_1516 : Fills 6 14 7 3 5 16 37 :=
  @Fills.splitB 6 7 7 7 2 1 1 4 16 19 18 (box_1511) (box_1515)

private theorem box_1517 : Fills 6 8 4 0 0 12 24 :=
  check_sound (decodeTree 16 63 2522853386429063484408629789023350396737983471147006964406075270184076142349557088065209593323597540486807619).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1518 : Fills 6 8 4 2 0 9 22 :=
  @Fills.splitB 6 4 4 4 1 1 0 0 9 11 11 (box_682.swap23) (box_682.swap23)

private theorem box_1519 : Fills 6 8 8 2 0 21 22 :=
  @Fills.splitC 6 8 4 4 0 2 0 0 12 9 22 (box_1517) (box_1518)

private theorem box_1520 : Fills 6 14 8 3 3 20 37 :=
  @Fills.splitB 6 6 8 8 1 2 3 0 20 15 22 (box_1127.swap23) (box_1519)

private theorem box_1521 : Fills 6 14 15 6 8 36 34 :=
  @Fills.splitC 6 14 7 8 3 3 5 3 16 20 34 (box_1516) (box_1520)

private theorem box_1522 : Fills 6 3 7 1 1 19 7 :=
  check_sound (decodeTree 16 63 43336185251451117649026611537913953776370821177852021008010789022361251212730779060668956702316575674653866628282683773975793716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1523 : Fills 6 9 7 1 2 19 25 :=
  @Fills.splitB 6 3 6 7 1 0 1 1 19 7 18 (box_1522) (box_1314.swap23)

private theorem box_1524 : Fills 6 15 7 1 3 19 43 :=
  @Fills.splitB 6 6 9 7 0 1 1 2 19 18 25 (box_1314.swap23) (box_1523)

private theorem box_1525 : Fills 6 7 4 0 3 10 20 :=
  @Fills.splitB 6 3 4 4 0 0 1 2 10 9 11 (box_1512) (box_446)

private theorem box_1526 : Fills 6 7 8 1 3 21 19 :=
  @Fills.splitC 6 7 4 4 0 1 3 0 10 11 19 (box_1525) (box_1345)

private theorem box_1527 : Fills 6 4 4 0 0 10 14 :=
  check_sound (decodeTree 16 63 2522853386429063484408596520790671019433356831627721106798290876797148169570876085329273971886009206151069746).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1528 : Fills 6 8 4 1 2 9 23 :=
  @Fills.splitB 6 4 4 4 0 1 0 2 9 14 9 (box_1527) (box_1513)

private theorem box_1529 : Fills 6 8 8 1 2 21 23 :=
  @Fills.splitC 6 8 4 4 0 1 0 2 12 9 23 (box_1517) (box_1528)

private theorem box_1530 : Fills 6 15 8 2 5 20 42 :=
  @Fills.splitB 6 7 8 8 1 1 3 2 20 19 23 (box_1526) (box_1529)

private theorem box_1531 : Fills 6 15 15 3 8 39 41 :=
  @Fills.splitC 6 15 7 8 1 2 3 5 19 20 41 (box_1524) (box_1530)

private theorem box_1532 : Fills 6 29 15 9 16 33 75 :=
  @Fills.splitB 6 14 15 15 6 3 8 8 33 34 41 (box_1521) (box_1531)

private theorem box_1533 : Fills 6 29 30 18 32 66 66 :=
  @Fills.splitC 6 29 15 15 9 9 16 16 33 33 66 (box_1532) (box_1532)

private theorem box_1534 : Fills 6 14 6 2 2 15 39 :=
  @Fills.splitB 6 6 8 6 0 2 1 1 15 18 21 (box_1135) (box_1467)

private theorem box_1535 : Fills 6 14 8 3 4 19 38 :=
  @Fills.splitB 6 7 7 8 2 1 1 3 19 19 19 (box_1312) (box_1526)

private theorem box_1536 : Fills 6 14 14 5 6 34 36 :=
  @Fills.splitC 6 14 6 8 2 3 2 4 15 19 36 (box_1534) (box_1535)

private theorem box_1537 : Fills 6 8 7 2 0 18 22 :=
  @Fills.splitB 6 4 4 7 1 1 0 0 18 11 11 (box_1345.swap23) (box_1345.swap23)

private theorem box_1538 : Fills 6 8 7 1 2 18 23 :=
  @Fills.splitB 6 3 5 7 0 1 1 1 18 9 14 (box_1483) (box_1329.swap23)

private theorem box_1539 : Fills 6 8 14 3 2 36 21 :=
  @Fills.splitC 6 8 7 7 2 1 0 2 18 18 21 (box_1537) (box_1538)

private theorem box_1540 : Fills 6 4 4 0 2 9 12 :=
  check_sound (decodeTree 8 63 140394222828418927240801537734703717580408738530228559935475196006207262789754973261827394582834988562).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1541 : Fills 6 4 7 0 2 18 12 :=
  @Fills.splitC 6 4 3 4 0 0 0 2 9 9 12 (box_723) (box_1540)

private theorem box_1542 : Fills 6 8 7 2 5 16 20 :=
  @Fills.splitB 6 4 4 7 0 2 2 3 16 12 8 (box_1541) (box_727)

private theorem box_1543 : Fills 6 8 14 4 6 35 18 :=
  @Fills.splitC 6 8 7 7 2 2 1 5 19 16 18 (box_1312.swap23) (box_1542)

private theorem box_1544 : Fills 6 16 14 7 8 32 39 :=
  @Fills.splitB 6 8 8 14 3 4 2 6 32 21 18 (box_1539) (box_1543)

private theorem box_1545 : Fills 6 30 14 12 14 27 75 :=
  @Fills.splitB 6 14 16 14 5 7 6 8 27 36 39 (box_1536) (box_1544)

private theorem box_1546 : Fills 6 6 8 0 1 23 18 :=
  @Fills.splitC 6 6 4 4 0 0 0 1 12 11 18 (box_1372.swap23) (box_685.swap23)

private theorem box_1547 : Fills 6 8 8 1 2 22 22 :=
  @Fills.splitC 6 8 4 4 0 1 2 0 11 11 22 (box_1444.swap23) (box_1125)

private theorem box_1548 : Fills 6 14 8 1 3 22 40 :=
  @Fills.splitB 6 6 8 8 0 1 1 2 22 18 22 (box_1546) (box_1547)

private theorem box_1549 : Fills 6 14 16 4 7 41 37 :=
  @Fills.splitC 6 14 8 8 1 3 3 4 22 19 37 (box_1548) (box_1535)

private theorem box_1550 : Fills 6 16 8 2 4 21 44 :=
  @Fills.splitB 6 8 8 8 1 1 2 2 21 22 22 (box_1547) (box_1547)

private theorem box_1551 : Fills 6 8 8 2 4 20 20 :=
  @Fills.splitC 6 8 4 4 1 1 2 2 10 10 20 (box_1492.swap23) (box_1492.swap23)

private theorem box_1552 : Fills 6 16 8 3 6 19 43 :=
  @Fills.splitB 6 8 8 8 2 1 4 2 19 20 23 (box_1551) (box_1529)

private theorem box_1553 : Fills 6 16 16 5 10 40 41 :=
  @Fills.splitC 6 16 8 8 2 3 4 6 21 19 41 (box_1550) (box_1552)

private theorem box_1554 : Fills 6 30 16 9 17 36 78 :=
  @Fills.splitB 6 14 16 16 4 5 7 10 36 37 41 (box_1549) (box_1553)

private theorem box_1555 : Fills 6 30 30 21 31 63 66 :=
  @Fills.splitC 6 30 14 16 12 9 14 17 27 36 66 (box_1545) (box_1554)

private theorem box_1556 : Fills 6 59 30 39 63 45 132 :=
  @Fills.splitB 6 29 30 30 18 21 32 31 45 66 66 (box_1533) (box_1555)

private theorem box_1557 : Fills 6 59 59 78 125 87 93 :=
  @Fills.splitC 6 59 29 30 39 39 62 63 42 45 93 (box_1509) (box_1556)

private theorem box_1558 : Fills 6 7 7 0 0 21 21 :=
  @Fills.splitC 6 7 3 4 0 0 0 0 9 12 21 (box_1510) (box_1310)

private theorem box_1559 : Fills 6 7 4 1 3 8 20 :=
  check_sound (decodeTree 16 63 21552091902905733363046914380179302360241852915066012807571255863630056153554649276638144605631091493855607628977145917248612844130889713943376418234427543920533870953215020477281965956902319425947250513906724638771).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1560 : Fills 6 7 7 1 3 17 20 :=
  @Fills.splitC 6 7 3 4 0 1 0 3 9 8 20 (box_1510) (box_1559)

private theorem box_1561 : Fills 6 7 14 1 3 38 20 :=
  @Fills.splitC 6 7 7 7 0 1 0 3 21 17 20 (box_1558) (box_1560)

private theorem box_1562 : Fills 6 8 14 2 5 37 21 :=
  @Fills.splitC 6 8 6 8 1 1 3 2 15 22 21 (box_1127) (box_1547)

private theorem box_1563 : Fills 6 15 14 3 8 36 41 :=
  @Fills.splitB 6 7 8 14 1 2 3 5 36 20 21 (box_1561) (box_1562)

private theorem box_1564 : Fills 6 7 7 2 1 18 18 :=
  @Fills.splitC 6 7 3 4 1 1 1 0 7 11 18 (box_1522.swap23) (box_1345)

private theorem box_1565 : Fills 6 15 7 4 1 16 40 :=
  @Fills.splitB 6 7 8 7 2 2 1 0 16 18 22 (box_1564) (box_1537)

private theorem box_1566 : Fills 6 15 15 6 6 36 38 :=
  @Fills.splitC 6 15 7 8 4 2 1 5 16 20 38 (box_1565) (box_1530)

private theorem box_1567 : Fills 6 15 29 9 14 72 35 :=
  @Fills.splitC 6 15 14 15 3 6 8 6 36 36 35 (box_1563) (box_1566)

private theorem box_1568 : Fills 6 7 14 2 1 38 19 :=
  @Fills.splitC 6 7 7 7 0 2 0 1 21 17 19 (box_1558) (box_1511)

private theorem box_1569 : Fills 6 8 14 2 6 38 20 :=
  @Fills.splitC 6 8 7 7 1 1 3 3 19 19 20 (box_1526.swap23) (box_1526.swap23)

private theorem box_1570 : Fills 6 15 14 4 7 36 39 :=
  @Fills.splitB 6 7 8 14 2 2 1 6 36 19 20 (box_1568) (box_1569)

private theorem box_1571 : Fills 6 15 7 2 6 17 41 :=
  @Fills.splitB 6 7 8 7 1 1 4 2 17 18 23 (box_1515) (box_1538)

private theorem box_1572 : Fills 6 15 8 4 5 18 39 :=
  @Fills.splitB 6 7 8 8 2 2 1 4 18 19 20 (box_1312) (box_1551)

private theorem box_1573 : Fills 6 15 15 6 11 35 37 :=
  @Fills.splitC 6 15 7 8 2 4 6 5 17 18 37 (box_1571) (box_1572)

private theorem box_1574 : Fills 6 15 29 10 18 71 33 :=
  @Fills.splitC 6 15 14 15 4 6 7 11 36 35 33 (box_1570) (box_1573)

private theorem box_1575 : Fills 6 30 29 19 32 62 68 :=
  @Fills.splitB 6 15 15 29 9 10 14 18 62 35 33 (box_1567) (box_1574)

private theorem box_1576 : Fills 6 30 59 40 63 125 47 :=
  @Fills.splitC 6 30 29 30 19 21 32 31 62 63 47 (box_1575) (box_1555)

private theorem box_1577 : Fills 6 16 14 6 6 34 40 :=
  @Fills.splitB 6 8 8 14 3 3 3 3 34 20 20 (box_1520.swap23) (box_1520.swap23)

private theorem box_1578 : Fills 6 8 4 2 4 7 20 :=
  @Fills.splitB 6 4 4 4 1 1 2 2 7 10 10 (box_954) (box_954)

private theorem box_1579 : Fills 6 8 8 3 6 17 19 :=
  @Fills.splitC 6 8 4 4 2 1 4 2 7 10 19 (box_1578) (box_1492.swap23)

private theorem box_1580 : Fills 6 8 15 5 7 36 17 :=
  @Fills.splitC 6 8 7 8 2 3 1 6 19 17 17 (box_1312.swap23) (box_1579)

private theorem box_1581 : Fills 6 8 15 2 4 39 22 :=
  @Fills.splitC 6 8 7 8 1 1 2 2 18 21 22 (box_1538) (box_1529)

private theorem box_1582 : Fills 6 16 15 7 11 34 39 :=
  @Fills.splitB 6 8 8 15 5 2 7 4 34 17 22 (box_1580) (box_1581)

private theorem box_1583 : Fills 6 16 29 13 17 68 33 :=
  @Fills.splitC 6 16 14 15 6 7 6 11 34 34 33 (box_1577) (box_1582)

private theorem box_1584 : Fills 6 16 14 4 10 35 42 :=
  @Fills.splitB 6 8 8 14 2 2 5 5 35 21 21 (box_1562) (box_1562)

private theorem box_1585 : Fills 6 8 15 3 2 39 21 :=
  @Fills.splitC 6 8 7 8 1 2 2 0 18 21 21 (box_1538) (box_1519)

private theorem box_1586 : Fills 6 8 15 3 7 39 19 :=
  @Fills.splitC 6 8 7 8 1 2 3 4 19 20 19 (box_1526.swap23) (box_1551)

private theorem box_1587 : Fills 6 16 15 6 9 36 40 :=
  @Fills.splitB 6 8 8 15 3 3 2 7 36 21 19 (box_1585) (box_1586)

private theorem box_1588 : Fills 6 16 29 10 19 71 36 :=
  @Fills.splitC 6 16 14 15 4 6 10 9 35 36 36 (box_1584) (box_1587)

private theorem box_1589 : Fills 6 32 29 23 36 58 69 :=
  @Fills.splitB 6 16 16 29 13 10 17 19 58 33 36 (box_1583) (box_1588)

private theorem box_1590 : Fills 6 16 30 12 18 72 34 :=
  @Fills.splitC 6 16 15 15 6 6 9 9 36 36 34 (box_1587) (box_1587)

private theorem box_1591 : Fills 6 32 30 24 36 60 68 :=
  @Fills.splitB 6 16 16 30 12 12 18 18 60 34 34 (box_1590) (box_1590)

private theorem box_1592 : Fills 6 32 59 47 72 118 45 :=
  @Fills.splitC 6 32 29 30 23 24 36 36 58 60 45 (box_1589) (box_1591)

private theorem box_1593 : Fills 6 62 59 87 135 78 92 :=
  @Fills.splitB 6 30 32 59 40 47 63 72 78 47 45 (box_1576) (box_1592)

private theorem box_1594 : Fills 6 121 59 165 260 0 185 :=
  @Fills.splitB 6 59 62 59 78 87 125 135 0 93 92 (box_1557) (box_1593)

private theorem box_1595 : Fills 4 7 3 0 0 6 14 :=
  check_sound (decodeTree 8 63 140394691458467564404213009521945680839654426581893863560830806877686540734410961768941650706885599259).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1596 : Fills 8 7 3 0 0 12 28 :=
  @Fills.splitA 4 4 7 3 0 0 0 6 6 14 14 (box_1595) (box_1595)

private theorem box_1597 : Fills 4 7 4 0 2 4 19 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579001512438869400755320031519787025005100158902210694386309713148351539981769183409249496416201301617144272029272944647071684384266633836751866903285046689906884659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1598 : Fills 4 7 4 1 1 9 8 :=
  check_sound (decodeTree 8 63 7791547797833205419548999944148642995107949043950176387710370519501378246491997843547).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1599 : Fills 8 7 4 1 1 13 27 :=
  @Fills.splitA 4 4 7 4 0 1 1 4 9 19 8 (box_1597) (box_1598)

private theorem box_1600 : Fills 8 7 7 1 1 25 27 :=
  @Fills.splitC 8 7 3 4 0 1 0 1 12 13 27 (box_1596) (box_1599)

private theorem box_1601 : Fills 8 14 7 2 2 24 54 :=
  @Fills.splitB 8 7 7 7 1 1 1 1 24 27 27 (box_1600) (box_1600)

private theorem box_1602 : Fills 8 7 4 0 0 16 28 :=
  @Fills.splitA 4 4 7 4 0 0 0 8 8 14 14 (box_1005) (box_1005)

private theorem box_1603 : Fills 8 7 8 1 1 29 27 :=
  @Fills.splitC 8 7 4 4 0 1 0 1 16 13 27 (box_1602) (box_1599)

private theorem box_1604 : Fills 8 14 8 2 2 28 54 :=
  @Fills.splitB 8 7 7 8 1 1 1 1 28 27 27 (box_1603) (box_1603)

private theorem box_1605 : Fills 8 14 15 4 4 52 52 :=
  @Fills.splitC 8 14 7 8 2 2 2 2 24 28 52 (box_1601) (box_1604)

private theorem box_1606 : Fills 4 7 3 1 2 4 12 :=
  check_sound (decodeTree 8 63 85240325089858410110170805088958570506).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1607 : Fills 4 7 4 0 1 8 13 :=
  check_sound (decodeTree 8 63 45560530134277385590550028066654715442657832333616788067326978952834393835590488646691166862605041832157194715541830281798588381683739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1608 : Fills 4 7 7 1 3 12 12 :=
  @Fills.splitC 4 7 3 4 1 0 2 1 4 8 12 (box_1606) (box_1607)

private theorem box_1609 : Fills 8 7 7 2 2 24 24 :=
  @Fills.splitA 4 4 7 7 1 1 2 12 12 12 12 (box_1608) (box_1608)

private theorem box_1610 : Fills 8 14 7 3 3 23 51 :=
  @Fills.splitB 8 7 7 7 2 1 2 1 23 24 27 (box_1609) (box_1600)

private theorem box_1611 : Fills 8 7 3 1 0 11 25 :=
  check_sound (decodeTree 16 63 361578586801251467626900348144103034233203456241223793524174767512009361488043337536749724921104479612585529142705139501561968905240159480584042374541269411894920670354279532108257916612848643195246469629973597723803070514).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1612 : Fills 4 7 5 2 2 7 11 :=
  check_sound (decodeTree 8 63 2529117478460151454809807377384849577943352559372565356485411556177395458823157280610390821020717196753653464467583643).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1613 : Fills 8 7 5 4 0 14 22 :=
  @Fills.splitA 4 4 7 5 2 2 0 7 7 11 11 (box_1612) (box_1612)

private theorem box_1614 : Fills 8 7 8 5 0 25 21 :=
  @Fills.splitC 8 7 3 5 1 4 0 0 11 14 21 (box_1611) (box_1613)

private theorem box_1615 : Fills 8 14 8 6 1 24 48 :=
  @Fills.splitB 8 7 7 8 1 5 1 0 24 27 21 (box_1603) (box_1614)

private theorem box_1616 : Fills 8 14 15 9 4 47 45 :=
  @Fills.splitC 8 14 7 8 3 6 3 1 23 24 45 (box_1610) (box_1615)

private theorem box_1617 : Fills 8 28 15 13 8 43 97 :=
  @Fills.splitB 8 14 14 15 4 9 4 4 43 52 45 (box_1605) (box_1616)

private theorem box_1618 : Fills 8 6 4 2 0 12 22 :=
  @Fills.splitA 4 4 6 4 1 1 0 6 6 11 11 (box_806) (box_806)

private theorem box_1619 : Fills 2 6 4 1 0 3 5 :=
  check_sound (decodeTree 8 63 6295515691437420978544455289158604135663152423014614315035).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1620 : Fills 8 6 4 1 0 14 23 :=
  @Fills.splitA 2 6 6 4 1 0 0 3 11 5 18 (box_1619) (box_685.swap23)

private theorem box_1621 : Fills 8 6 8 3 0 26 21 :=
  @Fills.splitC 8 6 4 4 2 1 0 0 12 14 21 (box_1618) (box_1620)

private theorem box_1622 : Fills 8 8 4 0 2 14 32 :=
  @Fills.splitB 8 4 4 4 0 0 1 1 14 16 16 (box_996) (box_996)

private theorem box_1623 : Fills 8 8 2 0 0 8 32 :=
  check_sound (decodeTree 32 63 8863615758389680471042973662111430841404884763868874921949438065545857522747320160396434338517572796688656134989558622158178761177561620180210982035273218577959396113822833960088391902489820750609408060304180351890396295892282445732957106568199643585151445022064294628677386371).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1624 : Fills 8 8 2 0 1 7 32 :=
  check_sound (decodeTree 32 63 5783779151084231077905669362102777036471860067963070854154180108599137237364044430332951448948540427158142006199546469127940767257977062810991063354046416072564483949063366559933339979389600933348602619368919571859224133763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1625 : Fills 8 8 4 0 1 15 32 :=
  @Fills.splitC 8 8 2 2 0 0 0 1 8 7 32 (box_1623) (box_1624)

private theorem box_1626 : Fills 8 8 8 0 3 29 32 :=
  @Fills.splitC 8 8 4 4 0 0 2 1 14 15 32 (box_1622) (box_1625)

private theorem box_1627 : Fills 8 14 8 3 3 26 53 :=
  @Fills.splitB 8 6 8 8 3 0 0 3 26 21 32 (box_1621) (box_1626)

private theorem box_1628 : Fills 8 14 16 5 5 54 51 :=
  @Fills.splitC 8 14 8 8 2 3 2 3 28 26 51 (box_1604) (box_1627)

private theorem box_1629 : Fills 8 14 8 2 4 28 52 :=
  @Fills.splitB 8 7 7 8 1 1 2 2 28 26 26 (box_1316) (box_1316)

private theorem box_1630 : Fills 8 6 2 1 1 5 22 :=
  check_sound (decodeTree 16 63 12846007482415971699544377891337843177756636809772393959499398121911518634254274160953321465931953221392828078295976139999133936399961155777846976578).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1631 : Fills 8 6 8 3 1 26 20 :=
  @Fills.splitC 8 6 2 6 1 2 1 0 5 21 20 (box_1630) (box_1108)

private theorem box_1632 : Fills 8 2 4 1 0 14 6 :=
  check_sound (decodeTree 8 63 432623100422761695226795491323898362866551845105759048502287243299874).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1633 : Fills 8 8 4 2 0 13 29 :=
  @Fills.splitB 8 2 6 4 1 1 0 0 13 6 23 (box_1632) (box_1620)

private theorem box_1634 : Fills 8 8 8 4 1 25 27 :=
  @Fills.splitC 8 8 4 4 2 2 0 1 13 12 27 (box_1633) (box_1130)

private theorem box_1635 : Fills 8 14 8 7 2 22 47 :=
  @Fills.splitB 8 6 8 8 3 4 1 1 22 20 27 (box_1631) (box_1634)

private theorem box_1636 : Fills 8 14 16 9 6 50 45 :=
  @Fills.splitC 8 14 8 8 2 7 4 2 28 22 45 (box_1629) (box_1635)

private theorem box_1637 : Fills 8 28 16 14 11 45 96 :=
  @Fills.splitB 8 14 14 16 5 9 5 6 45 51 45 (box_1628) (box_1636)

private theorem box_1638 : Fills 8 28 31 27 19 88 83 :=
  @Fills.splitC 8 28 15 16 13 14 8 11 43 45 83 (box_1617) (box_1637)

private theorem box_1639 : Fills 8 3 6 1 0 21 11 :=
  check_sound (decodeTree 16 63 57603673885612437314160995406326035170761291766980856432418115781427607645276137277389683048565429797090244262082583163157888813526637642648997947902179549426897186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1640 : Fills 8 4 6 0 1 22 16 :=
  @Fills.splitA 4 4 4 6 0 0 1 11 11 8 8 (box_864.swap23) (box_864.swap23)

private theorem box_1641 : Fills 8 7 6 1 1 21 27 :=
  @Fills.splitB 8 3 4 6 1 0 0 1 21 11 16 (box_1639) (box_1640)

private theorem box_1642 : Fills 8 8 6 1 2 21 30 :=
  @Fills.splitB 8 4 4 6 0 1 1 1 21 16 14 (box_1640) (box_962.swap23)

private theorem box_1643 : Fills 8 15 6 2 3 20 57 :=
  @Fills.splitB 8 7 8 6 1 1 1 2 20 27 30 (box_1641) (box_1642)

private theorem box_1644 : Fills 8 4 4 0 0 16 16 :=
  check_sound (decodeTree 16 63 361584101106922347887747008211966613942177220265503121488299446161168884790441454697075728011844887295365800976185159869436135917668449607887314750348476702669904964220401528753863102680914144715639819212861916207305490498).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1645 : Fills 8 8 4 0 0 16 32 :=
  @Fills.splitB 8 4 4 4 0 0 0 0 16 16 16 (box_1644) (box_1644)

private theorem box_1646 : Fills 4 4 5 0 2 8 8 :=
  check_sound (decodeTree 8 63 1650326158228918840274113990292910593751056203952236013814395412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1647 : Fills 4 4 5 2 0 7 6 :=
  check_sound (decodeTree 8 63 140394691458467564404209304175090086721400872310373211313443740886408938701761143298241199397789089812).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1648 : Fills 8 4 5 2 0 15 14 :=
  @Fills.splitA 4 4 4 5 0 2 0 8 7 8 6 (box_1646) (box_1647)

private theorem box_1649 : Fills 8 8 5 4 0 13 28 :=
  @Fills.splitB 8 4 4 5 2 2 0 0 13 14 14 (box_1648) (box_1648)

private theorem box_1650 : Fills 8 8 9 4 0 29 28 :=
  @Fills.splitC 8 8 4 5 0 4 0 0 16 13 28 (box_1645) (box_1649)

private theorem box_1651 : Fills 8 15 9 5 3 28 54 :=
  @Fills.splitB 8 7 8 9 1 4 3 0 28 26 28 (box_1334) (box_1650)

private theorem box_1652 : Fills 8 15 15 7 6 48 52 :=
  @Fills.splitC 8 15 6 9 2 5 3 3 20 28 52 (box_1643) (box_1651)

private theorem box_1653 : Fills 8 4 3 0 0 12 16 :=
  check_sound (decodeTree 16 63 57603673885609175911261879615800901992167644859118585072499497269752370158172424989330824416259340167232791512698187525977313211746924727617752835427989317144305730).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1654 : Fills 8 8 3 0 0 12 32 :=
  @Fills.splitB 8 4 4 3 0 0 0 0 12 16 16 (box_1653) (box_1653)

private theorem box_1655 : Fills 8 8 7 0 1 27 32 :=
  @Fills.splitC 8 8 3 4 0 0 0 1 12 15 32 (box_1654) (box_1625)

private theorem box_1656 : Fills 8 4 4 2 0 10 15 :=
  check_sound (decodeTree 16 63 361584101106900516269014995919578162568151594731490827597516244508202754301233355286327762554623929291842707782977816527856773982203593436809093928997167407742590065929472162269196477959337671768083813749290877730870149186).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1657 : Fills 8 4 4 2 1 10 13 :=
  check_sound (decodeTree 16 63 286475284663383513497968851967083165755574943464578352953313937539883900455428074867296338137100155051607477563165017154932464218263336268268617277071249373958270089571685739929772951895298114).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1658 : Fills 8 8 4 4 1 8 28 :=
  @Fills.splitB 8 4 4 4 2 2 0 1 8 15 13 (box_1656) (box_1657)

private theorem box_1659 : Fills 8 8 8 4 1 24 28 :=
  @Fills.splitC 8 8 4 4 0 4 0 1 16 8 28 (box_1645) (box_1658)

private theorem box_1660 : Fills 8 8 15 4 2 51 28 :=
  @Fills.splitC 8 8 7 8 0 4 1 1 27 24 28 (box_1655) (box_1659)

private theorem box_1661 : Fills 8 4 4 0 1 15 15 :=
  check_sound (decodeTree 16 63 4563832981003446368059606169912594065320704807486071623662982430317427288606284688177630832392196956333513271959504836121004658393211089916633865674087778869447677852061674114270203567760965698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1662 : Fills 8 8 4 0 2 15 30 :=
  @Fills.splitB 8 4 4 4 0 0 1 1 15 15 15 (box_1661) (box_1661)

private theorem box_1663 : Fills 8 4 4 2 0 11 14 :=
  check_sound (decodeTree 16 63 4563832981003720908747009207579226457712953901784668696712669932914452379786485287109766352115963417784540827077426084000913947989447043870496211432949784950655286157071414730416734681919152194).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1664 : Fills 8 8 4 4 1 9 26 :=
  @Fills.splitB 8 4 4 4 2 2 0 1 9 14 12 (box_1663) (box_997.swap23)

private theorem box_1665 : Fills 8 8 8 4 3 24 26 :=
  @Fills.splitC 8 8 4 4 0 4 2 1 15 9 26 (box_1662) (box_1664)

private theorem box_1666 : Fills 8 8 15 5 5 50 25 :=
  @Fills.splitC 8 8 7 8 1 4 2 3 26 24 25 (box_1316.swap23) (box_1665)

private theorem box_1667 : Fills 8 16 15 9 7 46 53 :=
  @Fills.splitB 8 8 8 15 4 5 2 5 46 28 25 (box_1660) (box_1666)

private theorem box_1668 : Fills 8 31 15 16 13 39 105 :=
  @Fills.splitB 8 15 16 15 7 9 6 7 39 52 53 (box_1652) (box_1667)

private theorem box_1669 : Fills 8 8 8 4 0 26 27 :=
  @Fills.splitC 8 8 4 4 2 2 0 0 13 13 27 (box_1633) (box_1633)

private theorem box_1670 : Fills 8 15 8 5 1 25 54 :=
  @Fills.splitB 8 7 8 8 1 4 1 0 25 27 27 (box_1603) (box_1669)

private theorem box_1671 : Fills 8 8 8 0 2 30 32 :=
  @Fills.splitC 8 8 4 4 0 0 1 1 15 15 32 (box_1625) (box_1625)

private theorem box_1672 : Fills 8 15 8 1 4 29 58 :=
  @Fills.splitB 8 7 8 8 1 0 2 2 29 26 32 (box_1316) (box_1671)

private theorem box_1673 : Fills 8 15 16 6 5 54 53 :=
  @Fills.splitC 8 15 8 8 5 1 1 4 25 29 53 (box_1670) (box_1672)

private theorem box_1674 : Fills 8 8 4 0 1 16 30 :=
  @Fills.splitB 8 4 4 4 0 0 0 1 16 16 14 (box_1644) (box_996.swap23)

private theorem box_1675 : Fills 8 4 4 2 0 12 13 :=
  check_sound (decodeTree 16 63 4563832981003446368044087637976746754959989768807062622080612891695600688975786488350401879856996868305991782934939866022037864938699557341007590405336817175368737945587612283415034474887929922).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1676 : Fills 8 8 4 4 0 10 26 :=
  @Fills.splitB 8 4 4 4 2 2 0 0 10 13 13 (box_1675) (box_1675)

private theorem box_1677 : Fills 8 8 8 4 1 26 26 :=
  @Fills.splitC 8 8 4 4 0 4 1 0 16 10 26 (box_1674) (box_1676)

private theorem box_1678 : Fills 8 16 8 4 3 26 58 :=
  @Fills.splitB 8 8 8 8 0 4 2 1 26 32 26 (box_1671) (box_1677)

private theorem box_1679 : Fills 8 16 16 8 6 52 54 :=
  @Fills.splitC 8 16 8 8 4 4 3 3 26 26 54 (box_1678) (box_1678)

private theorem box_1680 : Fills 8 31 16 14 11 46 107 :=
  @Fills.splitB 8 15 16 16 6 8 5 6 46 53 54 (box_1673) (box_1679)

private theorem box_1681 : Fills 8 31 31 30 24 85 91 :=
  @Fills.splitC 8 31 15 16 16 14 13 11 39 46 91 (box_1668) (box_1680)

private theorem box_1682 : Fills 8 59 31 57 43 58 174 :=
  @Fills.splitB 8 28 31 31 27 30 19 24 58 83 91 (box_1638) (box_1681)

private theorem box_1683 : Fills 8 14 14 6 6 46 48 :=
  @Fills.splitC 8 14 7 7 3 3 3 3 23 23 48 (box_1610) (box_1610)

private theorem box_1684 : Fills 2 7 6 0 3 6 6 :=
  check_sound (decodeTree 8 63 140360047053668691658996638453584884176311786927771257073282157070182870689989047104962213060998475803).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1685 : Fills 6 4 6 2 0 14 10 :=
  check_sound (decodeTree 8 63 45560530134277386142178112536533884755132045435419988273676343490475825978695509413653821899948894392034028153494038689609893229981788).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1686 : Fills 6 7 6 2 1 14 19 :=
  @Fills.splitB 6 3 4 6 0 2 1 0 14 9 10 (box_1126) (box_1685)

private theorem box_1687 : Fills 8 7 6 2 1 20 25 :=
  @Fills.splitA 2 6 7 6 0 2 1 6 14 6 19 (box_1684) (box_1686)

private theorem box_1688 : Fills 8 7 8 2 3 26 25 :=
  @Fills.splitC 8 7 2 6 0 2 2 1 6 20 25 (box_1313) (box_1687)

private theorem box_1689 : Fills 8 7 14 3 3 49 24 :=
  @Fills.splitC 8 7 6 8 1 2 0 3 23 26 24 (box_1315) (box_1688)

private theorem box_1690 : Fills 8 8 7 0 0 28 32 :=
  @Fills.splitB 8 4 4 7 0 0 0 0 28 16 16 (box_1602.swap23) (box_1602.swap23)

private theorem box_1691 : Fills 4 3 7 1 1 11 5 :=
  check_sound (decodeTree 8 63 17874474947451059753861343942423271656308966241491579212968866095330434282899344063841799714309234716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1692 : Fills 8 3 7 2 0 22 10 :=
  @Fills.splitA 4 4 3 7 1 1 0 11 11 5 5 (box_1691) (box_1691)

private theorem box_1693 : Fills 4 5 3 0 0 6 10 :=
  check_sound (decodeTree 8 63 432624544104365360557125553630661667331211493827271174758086111477779).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1694 : Fills 4 5 4 1 2 5 9 :=
  check_sound (decodeTree 8 63 17874474947451059753861343942423271656308966241491579212968866095184665319059817165336489542661325331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1695 : Fills 4 5 7 1 2 11 9 :=
  @Fills.splitC 4 5 3 4 0 1 0 2 6 5 9 (box_1693) (box_1694)

private theorem box_1696 : Fills 8 5 7 2 1 22 18 :=
  @Fills.splitA 4 4 5 7 1 1 1 11 11 9 9 (box_1695) (box_1695)

private theorem box_1697 : Fills 8 8 7 4 1 20 28 :=
  @Fills.splitB 8 3 5 7 2 2 0 1 20 10 18 (box_1692) (box_1696)

private theorem box_1698 : Fills 8 8 14 4 1 48 28 :=
  @Fills.splitC 8 8 7 7 0 4 0 1 28 20 28 (box_1690) (box_1697)

private theorem box_1699 : Fills 8 15 14 7 4 45 52 :=
  @Fills.splitB 8 7 8 14 3 4 3 1 45 24 28 (box_1689) (box_1698)

private theorem box_1700 : Fills 8 29 14 13 10 39 100 :=
  @Fills.splitB 8 14 15 14 6 7 6 4 39 48 52 (box_1683) (box_1699)

private theorem box_1701 : Fills 4 7 3 2 2 1 15 :=
  check_sound (decodeTree 8 63 260605169323664388349102719028544338332501308986654043569378468306028060001171148884042331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1702 : Fills 8 7 3 4 0 5 23 :=
  @Fills.splitA 4 4 7 3 2 2 0 1 4 15 8 (box_1701) (box_12.swap12)

private theorem box_1703 : Fills 8 7 9 5 0 28 22 :=
  @Fills.splitC 8 7 3 6 4 1 0 0 5 23 22 (box_1702) (box_1315)

private theorem box_1704 : Fills 8 14 9 6 3 27 48 :=
  @Fills.splitB 8 7 7 9 1 5 3 0 27 26 22 (box_1334) (box_1703)

private theorem box_1705 : Fills 8 14 17 8 7 55 46 :=
  @Fills.splitC 8 14 8 9 2 6 4 3 28 27 46 (box_1629) (box_1704)

private theorem box_1706 : Fills 8 15 17 6 7 57 53 :=
  @Fills.splitC 8 15 8 9 1 5 4 3 29 28 53 (box_1672) (box_1651)

private theorem box_1707 : Fills 8 29 17 14 14 49 99 :=
  @Fills.splitB 8 14 15 17 8 6 7 7 49 46 53 (box_1705) (box_1706)

private theorem box_1708 : Fills 8 29 31 27 24 88 86 :=
  @Fills.splitC 8 29 14 17 13 14 10 14 39 49 86 (box_1700) (box_1707)

private theorem box_1709 : Fills 8 4 7 0 1 26 16 :=
  @Fills.splitA 4 4 4 7 0 0 1 13 13 8 8 (box_1607.swap23) (box_1607.swap23)

private theorem box_1710 : Fills 8 8 7 0 2 26 32 :=
  @Fills.splitB 8 4 4 7 0 0 1 1 26 16 16 (box_1709) (box_1709)

private theorem box_1711 : Fills 8 15 7 1 3 25 59 :=
  @Fills.splitB 8 7 8 7 1 0 1 2 25 27 32 (box_1600) (box_1710)

private theorem box_1712 : Fills 8 6 8 2 0 28 22 :=
  @Fills.splitC 8 6 4 4 1 1 0 0 14 14 22 (box_1620) (box_1620)

private theorem box_1713 : Fills 8 3 4 1 0 13 11 :=
  check_sound (decodeTree 8 63 130630404483571446299995766280180698175047581478278084818410766274291243238712794477750806042).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1714 : Fills 8 3 8 1 0 29 11 :=
  @Fills.splitC 8 3 4 4 0 1 0 0 16 13 11 (box_1653.swap23) (box_1713)

private theorem box_1715 : Fills 8 9 8 3 0 27 33 :=
  @Fills.splitB 8 3 6 8 1 2 0 0 27 11 22 (box_1714) (box_1712)

private theorem box_1716 : Fills 8 15 8 5 0 25 55 :=
  @Fills.splitB 8 6 9 8 2 3 0 0 25 22 33 (box_1712) (box_1715)

private theorem box_1717 : Fills 8 15 15 6 3 50 54 :=
  @Fills.splitC 8 15 7 8 1 5 3 0 25 25 54 (box_1711) (box_1716)

private theorem box_1718 : Fills 4 4 7 0 3 11 8 :=
  check_sound (decodeTree 8 63 535561457933116635287481451929869528123507455941118468992138656639889744432145451305994822242844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1719 : Fills 4 4 7 1 2 14 5 :=
  check_sound (decodeTree 8 63 662831581656077213029529939389431383657623052039401747325303089106959942952514434546971591396995001787743671893989551362652).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1720 : Fills 8 4 7 1 2 25 13 :=
  @Fills.splitA 4 4 4 7 0 1 2 11 14 8 5 (box_1718) (box_1719)

private theorem box_1721 : Fills 8 8 7 1 3 25 29 :=
  @Fills.splitB 8 4 4 7 0 1 1 2 25 16 13 (box_1709) (box_1720)

private theorem box_1722 : Fills 8 15 7 2 4 24 56 :=
  @Fills.splitB 8 7 8 7 1 1 1 3 24 27 29 (box_1600) (box_1721)

private theorem box_1723 : Fills 8 15 8 5 2 25 53 :=
  @Fills.splitB 8 7 8 8 1 4 1 1 25 27 26 (box_1603) (box_1677)

private theorem box_1724 : Fills 8 15 15 7 6 49 51 :=
  @Fills.splitC 8 15 7 8 2 5 4 2 24 25 51 (box_1722) (box_1723)

private theorem box_1725 : Fills 8 30 15 13 9 43 105 :=
  @Fills.splitB 8 15 15 15 6 7 3 6 43 54 51 (box_1717) (box_1724)

private theorem box_1726 : Fills 8 8 8 4 2 25 26 :=
  @Fills.splitC 8 8 4 4 0 4 1 1 16 9 26 (box_1674) (box_1664)

private theorem box_1727 : Fills 8 16 8 4 5 25 58 :=
  @Fills.splitB 8 8 8 8 0 4 3 2 25 32 26 (box_1626) (box_1726)

private theorem box_1728 : Fills 8 16 16 8 8 51 54 :=
  @Fills.splitC 8 16 8 8 4 4 3 5 26 25 54 (box_1678) (box_1727)

private theorem box_1729 : Fills 8 30 16 13 13 46 105 :=
  @Fills.splitB 8 14 16 16 5 8 5 8 46 51 54 (box_1628) (box_1728)

private theorem box_1730 : Fills 8 30 31 26 22 89 92 :=
  @Fills.splitC 8 30 15 16 13 13 9 13 43 46 92 (box_1725) (box_1729)

private theorem box_1731 : Fills 8 59 31 53 46 62 178 :=
  @Fills.splitB 8 29 30 31 27 26 24 22 62 86 92 (box_1708) (box_1730)

private theorem box_1732 : Fills 8 59 62 110 89 120 121 :=
  @Fills.splitC 8 59 31 31 57 53 43 46 58 62 121 (box_1682) (box_1731)

private theorem box_1733 : Fills 8 62 31 60 48 55 182 :=
  @Fills.splitB 8 31 31 31 30 30 24 24 55 91 91 (box_1681) (box_1681)

private theorem box_1734 : Fills 8 62 62 120 96 110 122 :=
  @Fills.splitC 8 62 31 31 60 60 48 48 55 55 122 (box_1733) (box_1733)

private theorem box_1735 : Fills 8 121 62 230 185 0 243 :=
  @Fills.splitB 8 59 62 62 110 120 89 96 0 121 122 (box_1732) (box_1734)

private theorem box_1736 : Fills 4 3 6 0 0 12 6 :=
  check_sound (decodeTree 8 63 29729732294002541350849641481753374784454159456718960498878266246012758663979036).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1737 : Fills 4 7 6 1 1 11 12 :=
  @Fills.splitB 4 3 4 6 0 1 0 1 11 6 6 (box_1736) (box_806.swap23)

private theorem box_1738 : Fills 8 7 6 2 0 22 24 :=
  @Fills.splitA 4 4 7 6 1 1 0 11 11 12 12 (box_1737) (box_1737)

private theorem box_1739 : Fills 8 14 6 3 0 21 50 :=
  @Fills.splitB 8 7 7 6 2 1 0 0 21 24 26 (box_1738) (box_1315)

private theorem box_1740 : Fills 8 14 8 2 5 28 51 :=
  @Fills.splitB 8 7 7 8 1 1 2 3 28 26 25 (box_1316) (box_1721.swap23)

private theorem box_1741 : Fills 8 14 14 5 5 49 48 :=
  @Fills.splitC 8 14 6 8 3 2 0 5 21 28 48 (box_1739) (box_1740)

private theorem box_1742 : Fills 8 8 6 2 1 21 28 :=
  @Fills.splitB 8 2 6 6 0 2 1 0 21 7 21 (box_1131) (box_1108)

private theorem box_1743 : Fills 8 14 6 4 1 19 49 :=
  @Fills.splitB 8 6 8 6 2 2 0 1 19 21 28 (box_1108) (box_1742)

private theorem box_1744 : Fills 4 6 4 0 0 8 12 :=
  check_sound (decodeTree 8 63 662995184700636145862153702687408537145846183697510293881118516212302080486720988963434814960479076648109065117807111987227).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1745 : Fills 8 6 4 0 0 16 24 :=
  @Fills.splitA 4 4 6 4 0 0 0 8 8 12 12 (box_1744) (box_1744)

private theorem box_1746 : Fills 8 6 8 1 0 30 23 :=
  @Fills.splitC 8 6 4 4 0 1 0 0 16 14 23 (box_1745) (box_1620)

private theorem box_1747 : Fills 8 14 8 5 1 26 48 :=
  @Fills.splitB 8 6 8 8 1 4 0 1 26 23 25 (box_1746) (box_1634.swap23)

private theorem box_1748 : Fills 8 14 14 9 2 45 44 :=
  @Fills.splitC 8 14 6 8 4 5 1 1 19 26 44 (box_1743) (box_1747)

private theorem box_1749 : Fills 8 14 28 14 7 94 39 :=
  @Fills.splitC 8 14 14 14 5 9 5 2 49 45 39 (box_1741) (box_1748)

private theorem box_1750 : Fills 8 8 14 5 0 49 26 :=
  @Fills.splitC 8 8 6 8 1 4 0 0 23 26 26 (box_1746.swap23) (box_1669)

private theorem box_1751 : Fills 8 15 14 8 3 46 49 :=
  @Fills.splitB 8 7 8 14 3 5 3 0 46 23 26 (box_1610.swap23) (box_1750)

private theorem box_1752 : Fills 8 7 14 2 2 52 25 :=
  @Fills.splitC 8 7 6 8 1 1 0 2 23 29 25 (box_1315) (box_1316)

private theorem box_1753 : Fills 8 15 14 4 6 50 53 :=
  @Fills.splitB 8 7 8 14 2 2 2 4 50 25 28 (box_1752) (box_1629.swap23)

private theorem box_1754 : Fills 8 15 28 12 9 96 45 :=
  @Fills.splitC 8 15 14 14 8 4 3 6 46 50 45 (box_1751) (box_1753)

private theorem box_1755 : Fills 8 29 28 26 16 82 84 :=
  @Fills.splitB 8 14 15 28 14 12 7 9 82 39 45 (box_1749) (box_1754)

private theorem box_1756 : Fills 8 8 14 3 5 51 26 :=
  @Fills.splitC 8 8 6 8 3 0 2 3 19 32 26 (box_999) (box_1626.swap23)

private theorem box_1757 : Fills 8 15 14 5 7 49 51 :=
  @Fills.splitB 8 7 8 14 2 3 2 5 49 25 26 (box_1752) (box_1756)

private theorem box_1758 : Fills 8 15 28 14 11 94 42 :=
  @Fills.splitC 8 15 14 14 5 9 7 4 49 45 42 (box_1757) (box_1616.swap23)

private theorem box_1759 : Fills 8 30 28 26 20 82 87 :=
  @Fills.splitB 8 15 15 28 12 14 9 11 82 45 42 (box_1754) (box_1758)

private theorem box_1760 : Fills 8 59 28 52 36 56 171 :=
  @Fills.splitB 8 29 30 28 26 26 16 20 56 84 87 (box_1755) (box_1759)

private theorem box_1761 : Fills 8 14 7 4 4 22 48 :=
  @Fills.splitB 8 7 7 7 2 2 2 2 22 24 24 (box_1609) (box_1609)

private theorem box_1762 : Fills 8 14 8 5 2 26 47 :=
  @Fills.splitB 8 6 8 8 1 4 1 1 26 22 25 (box_1137.swap23) (box_1634.swap23)

private theorem box_1763 : Fills 8 14 15 9 6 48 43 :=
  @Fills.splitC 8 14 7 8 4 5 4 2 22 26 43 (box_1761) (box_1762)

private theorem box_1764 : Fills 4 7 4 0 2 8 12 :=
  check_sound (decodeTree 8 63 36803503149133050817011060381894930034849997202305566352002438386799438646294689563490226577385627079528987).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1765 : Fills 4 7 7 1 3 13 11 :=
  @Fills.splitC 4 7 3 4 1 0 1 2 5 8 11 (box_1691.swap23) (box_1764)

private theorem box_1766 : Fills 8 7 7 2 2 25 23 :=
  @Fills.splitA 4 4 7 7 1 1 2 12 13 12 11 (box_1608) (box_1765)

private theorem box_1767 : Fills 8 15 7 2 3 25 55 :=
  @Fills.splitB 8 7 8 7 2 0 2 1 25 23 32 (box_1766) (box_1655)

private theorem box_1768 : Fills 8 15 8 5 3 25 52 :=
  @Fills.splitB 8 7 8 8 1 4 1 2 25 27 25 (box_1603) (box_1726.swap23)

private theorem box_1769 : Fills 8 15 15 7 6 50 50 :=
  @Fills.splitC 8 15 7 8 2 5 3 3 25 25 50 (box_1767) (box_1768)

private theorem box_1770 : Fills 8 29 15 16 12 41 93 :=
  @Fills.splitB 8 14 15 15 9 7 6 6 41 43 50 (box_1763) (box_1769)

private theorem box_1771 : Fills 4 7 4 1 1 5 15 :=
  check_sound (decodeTree 8 63 9239293225055608872280076089578828680392289867123947232482727896151317149005738679729455556493327356507).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1772 : Fills 8 7 4 2 0 14 23 :=
  @Fills.splitA 4 4 7 4 1 1 0 5 9 15 8 (box_1771) (box_1598)

private theorem box_1773 : Fills 8 7 8 4 0 28 21 :=
  @Fills.splitC 8 7 4 4 2 2 0 0 14 14 21 (box_1772) (box_1772)

private theorem box_1774 : Fills 8 14 8 4 0 28 49 :=
  @Fills.splitB 8 7 7 8 0 4 0 0 28 28 21 (box_1690.swap23) (box_1773)

private theorem box_1775 : Fills 8 14 16 6 5 56 47 :=
  @Fills.splitC 8 14 8 8 4 2 0 5 28 28 47 (box_1774) (box_1740)

private theorem box_1776 : Fills 8 15 8 4 1 28 52 :=
  @Fills.splitB 8 7 8 8 0 4 0 1 28 28 24 (box_1690.swap23) (box_1659.swap23)

private theorem box_1777 : Fills 8 15 8 5 4 25 51 :=
  @Fills.splitB 8 7 8 8 1 4 2 2 25 26 25 (box_1316) (box_1726.swap23)

private theorem box_1778 : Fills 8 15 16 9 5 53 47 :=
  @Fills.splitC 8 15 8 8 4 5 1 4 28 25 47 (box_1776) (box_1777)

private theorem box_1779 : Fills 8 29 16 15 10 47 94 :=
  @Fills.splitB 8 14 15 16 6 9 5 5 47 47 47 (box_1775) (box_1778)

private theorem box_1780 : Fills 8 29 31 31 22 88 78 :=
  @Fills.splitC 8 29 15 16 16 15 12 10 41 47 78 (box_1770) (box_1779)

private theorem box_1781 : Fills 4 7 7 0 0 14 14 :=
  @Fills.splitC 4 7 3 4 0 0 0 0 6 8 14 (box_1595) (box_1005)

private theorem box_1782 : Fills 8 7 7 0 0 28 28 :=
  @Fills.splitA 4 4 7 7 0 0 0 14 14 14 14 (box_1781) (box_1781)

private theorem box_1783 : Fills 8 15 7 1 1 27 57 :=
  @Fills.splitB 8 7 8 7 0 1 0 1 27 28 29 (box_1782) (box_1603.swap23)

private theorem box_1784 : Fills 8 15 15 6 3 52 52 :=
  @Fills.splitC 8 15 7 8 1 5 1 2 27 25 52 (box_1783) (box_1723)

private theorem box_1785 : Fills 8 30 15 13 9 45 101 :=
  @Fills.splitB 8 15 15 15 6 7 3 6 45 52 49 (box_1784) (box_1724.swap23)

private theorem box_1786 : Fills 8 14 16 7 6 54 46 :=
  @Fills.splitC 8 14 8 8 5 2 1 5 26 28 46 (box_1747) (box_1740)

private theorem box_1787 : Fills 8 8 8 0 1 31 32 :=
  @Fills.splitC 8 8 4 4 0 0 0 1 16 15 32 (box_1645) (box_1625)

private theorem box_1788 : Fills 8 16 8 4 2 27 57 :=
  @Fills.splitB 8 8 8 8 0 4 1 1 27 32 25 (box_1787) (box_1634.swap23)

private theorem box_1789 : Fills 8 16 8 4 4 26 57 :=
  @Fills.splitB 8 8 8 8 0 4 2 2 26 32 25 (box_1671) (box_1726.swap23)

private theorem box_1790 : Fills 8 16 16 8 6 53 53 :=
  @Fills.splitC 8 16 8 8 4 4 2 4 27 26 53 (box_1788) (box_1789)

private theorem box_1791 : Fills 8 30 16 15 12 46 99 :=
  @Fills.splitB 8 14 16 16 7 8 6 6 46 46 53 (box_1786) (box_1790)

private theorem box_1792 : Fills 8 30 31 28 21 91 86 :=
  @Fills.splitC 8 30 15 16 13 15 9 12 45 46 86 (box_1785) (box_1791)

private theorem box_1793 : Fills 8 59 31 59 43 60 164 :=
  @Fills.splitB 8 29 30 31 31 28 22 21 60 78 86 (box_1780) (box_1792)

private theorem box_1794 : Fills 8 59 59 111 79 116 112 :=
  @Fills.splitC 8 59 28 31 52 59 36 43 56 60 112 (box_1760) (box_1793)

private theorem box_1795 : Fills 8 16 14 8 5 46 52 :=
  @Fills.splitB 8 8 8 14 5 3 0 5 46 26 26 (box_1750) (box_1756)

private theorem box_1796 : Fills 8 16 28 16 10 92 44 :=
  @Fills.splitC 8 16 14 14 8 8 5 5 46 46 44 (box_1795) (box_1795)

private theorem box_1797 : Fills 8 31 28 28 19 80 89 :=
  @Fills.splitB 8 15 16 28 12 16 9 10 80 45 44 (box_1754) (box_1796)

private theorem box_1798 : Fills 8 16 15 10 6 47 50 :=
  @Fills.splitB 8 8 8 15 5 5 3 3 47 25 25 (box_1768.swap23) (box_1768.swap23)

private theorem box_1799 : Fills 8 31 15 17 12 40 100 :=
  @Fills.splitB 8 15 16 15 7 10 6 6 40 50 50 (box_1769) (box_1798)

private theorem box_1800 : Fills 8 15 8 0 3 32 57 :=
  @Fills.splitB 8 7 8 8 0 0 1 2 32 27 30 (box_1655.swap23) (box_1671.swap23)

private theorem box_1801 : Fills 8 15 16 5 6 57 52 :=
  @Fills.splitC 8 15 8 8 0 5 3 3 32 25 52 (box_1800) (box_1768)

private theorem box_1802 : Fills 8 31 16 13 12 49 104 :=
  @Fills.splitB 8 15 16 16 5 8 6 6 49 52 52 (box_1801) (box_1679.swap23)

private theorem box_1803 : Fills 8 31 31 30 24 89 87 :=
  @Fills.splitC 8 31 15 16 17 13 12 12 40 49 87 (box_1799) (box_1802)

private theorem box_1804 : Fills 8 31 59 58 43 169 59 :=
  @Fills.splitC 8 31 28 31 28 30 19 24 80 89 59 (box_1797) (box_1803)

private theorem box_1805 : Fills 8 62 59 116 86 111 118 :=
  @Fills.splitB 8 31 31 59 58 58 43 43 111 59 59 (box_1804) (box_1804)

private theorem box_1806 : Fills 8 121 59 227 165 0 230 :=
  @Fills.splitB 8 59 62 59 111 116 79 86 0 112 118 (box_1794) (box_1805)

private theorem box_1807 : Fills 14 121 121 807 0 0 0 :=
  (@Fills.diag 6 8 121 62 59 185 149 197 227 33 16 (box_1481) (box_1594) (box_1735) (box_1806))

private theorem box_1808 : Fills 14 6 6 1 0 40 40 :=
  @Fills.splitA 6 8 6 6 0 1 0 17 23 18 22 (box_1135) (box_1136.swap23)

private theorem box_1809 : Fills 3 6 6 0 0 9 9 :=
  check_sound (decodeTree 8 63 26135314583069377247568117854112742743060500).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1810 : Fills 4 6 6 0 0 12 12 :=
  check_sound (decodeTree 8 63 14785286682049894425766085851421497795612253356950886195265728276747086132887051663570043599289362418266032880832805415477104187479760016173483198649466396080398524444).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1811 : Fills 7 6 6 0 0 21 21 :=
  @Fills.splitA 3 4 6 6 0 0 0 9 12 9 12 (box_1809) (box_1810)

private theorem box_1812 : Fills 7 12 6 1 1 20 39 :=
  @Fills.splitB 7 6 6 6 0 1 0 1 20 21 18 (box_1811) (box_898)

private theorem box_1813 : Fills 7 12 2 0 0 7 42 :=
  check_sound (decodeTree 32 63 7687961175994490662197322724021026803193856048550532186881818134478692072983828383697537838428829855826681365923802008205464597176692388828082983250300131289534553093890736416884340203563874883670592829339861539425433021200904597945716365856741121555061276867).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1814 : Fills 7 12 2 1 1 5 41 :=
  check_sound (decodeTree 32 63 223980425168597050454342514236309483848971371008331400505650176181302695417430559240654239316392316008966497533939675406278789821831850414922157090083630319787971295735498008607852968925497693446035454221659381572004234976055019500207555521753907395).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1815 : Fills 7 12 4 1 1 12 41 :=
  @Fills.splitC 7 12 2 2 0 1 0 1 7 5 41 (box_1813) (box_1814)

private theorem box_1816 : Fills 7 12 6 1 1 19 41 :=
  @Fills.splitC 7 12 2 4 0 1 0 1 7 12 41 (box_1813) (box_1815)

private theorem box_1817 : Fills 14 12 6 2 0 39 80 :=
  @Fills.splitA 7 7 12 6 1 1 0 20 19 39 41 (box_1812) (box_1816)

private theorem box_1818 : Fills 14 24 6 4 0 37 160 :=
  @Fills.splitB 14 12 12 6 2 2 0 0 37 80 80 (box_1817) (box_1817)

private theorem box_1819 : Fills 14 30 6 5 0 36 200 :=
  @Fills.splitB 14 6 24 6 1 4 0 0 36 40 160 (box_1808) (box_1818)

private theorem box_1820 : Fills 14 60 6 10 0 31 400 :=
  @Fills.splitB 14 30 30 6 5 5 0 0 31 200 200 (box_1819) (box_1819)

private theorem box_1821 : Fills 14 120 6 20 0 21 800 :=
  @Fills.splitB 14 60 60 6 10 10 0 0 21 400 400 (box_1820) (box_1820)

private theorem box_1822 : Fills 14 240 6 40 0 1 1600 :=
  @Fills.splitB 14 120 120 6 20 20 0 0 1 800 800 (box_1821) (box_1821)

private theorem box_1823 : Fills 14 246 6 41 0 0 1640 :=
  @Fills.splitB 14 6 240 6 1 40 0 0 0 40 1600 (box_1808) (box_1822)

private theorem box_1824 : Fills 2 8 6 0 0 6 8 :=
  check_sound (decodeTree 8 63 662995185316292492681762366868167374658645793235662074156084862062782799542869422645026596968432871283699202184028133146659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1825 : Fills 2 8 6 1 0 5 7 :=
  check_sound (decodeTree 8 63 662995185316292492681762366868167374658645793235662074156084862062782799542869422645026596968432871283699202184028133146659).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1826 : Fills 2 8 12 1 0 11 7 :=
  @Fills.splitC 2 8 6 6 0 1 0 0 6 5 7 (box_1824) (box_1825)

private theorem box_1827 : Fills 12 4 6 0 0 36 24 :=
  @Fills.splitA 6 6 4 6 0 0 0 18 18 12 12 (box_1372) (box_1372)

private theorem box_1828 : Fills 12 4 12 0 0 72 24 :=
  @Fills.splitC 12 4 6 6 0 0 0 0 36 36 24 (box_1827) (box_1827)

private theorem box_1829 : Fills 12 8 12 0 1 72 47 :=
  @Fills.splitB 12 4 4 12 0 0 0 1 72 24 23 (box_1828) (box_1306.swap23)

private theorem box_1830 : Fills 14 8 12 1 0 83 54 :=
  @Fills.splitA 2 12 8 12 1 0 0 11 72 7 47 (box_1826) (box_1829)

private theorem box_1831 : Fills 14 15 12 2 0 82 101 :=
  @Fills.splitB 14 7 8 12 1 1 0 0 82 47 54 (box_1308.swap23) (box_1830)

private theorem box_1832 : Fills 6 6 6 0 2 16 18 :=
  check_sound (decodeTree 16 63 1284604782039268813314849995385366818919291344697232277015317699598469423633854573900460355718823499905019113062074634652177226929322353525118051789044078460999609060441023848207512155982337467314992293875764).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1833 : Fills 6 6 12 0 3 33 18 :=
  @Fills.splitC 6 6 6 6 0 0 2 1 16 17 18 (box_1832) (box_1135)

private theorem box_1834 : Fills 8 6 12 3 0 44 20 :=
  @Fills.splitC 8 6 6 6 2 1 0 0 21 23 20 (box_1108) (box_1136.swap23)

private theorem box_1835 : Fills 14 6 12 3 0 77 38 :=
  @Fills.splitA 6 8 6 12 0 3 0 33 44 18 20 (box_1833) (box_1834)

private theorem box_1836 : Fills 6 9 6 3 1 13 24 :=
  @Fills.splitB 6 4 5 6 2 1 0 1 13 10 14 (box_1685) (box_1104.swap23)

private theorem box_1837 : Fills 6 9 12 3 1 31 24 :=
  @Fills.splitC 6 9 6 6 3 0 1 0 13 18 24 (box_1836) (box_1482)

private theorem box_1838 : Fills 8 5 6 0 2 22 19 :=
  check_sound (decodeTree 16 63 92559986309360520889557230474689703035077644588973934739034374306608186126764667772609051098736546080857274875059816809935236984427282033644072712191117441626290142694532116937541050746766720352830029421403880993028859060274).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1839 : Fills 8 9 6 0 3 22 35 :=
  @Fills.splitB 8 4 5 6 0 0 1 2 22 16 19 (box_1640) (box_1838)

private theorem box_1840 : Fills 8 9 6 1 0 23 34 :=
  @Fills.splitB 8 4 5 6 0 1 0 0 23 16 18 (box_1745.swap23) (box_1164)

private theorem box_1841 : Fills 8 9 12 1 3 45 34 :=
  @Fills.splitC 8 9 6 6 0 1 3 0 22 23 34 (box_1839) (box_1840)

private theorem box_1842 : Fills 14 9 12 4 0 76 58 :=
  @Fills.splitA 6 8 9 12 3 1 0 31 45 24 34 (box_1837) (box_1841)

private theorem box_1843 : Fills 14 15 12 7 0 73 96 :=
  @Fills.splitB 14 6 9 12 3 4 0 0 73 38 58 (box_1835) (box_1842)

private theorem box_1844 : Fills 14 15 24 9 0 155 94 :=
  @Fills.splitC 14 15 12 12 2 7 0 0 82 73 94 (box_1831) (box_1843)

private theorem box_1845 : Fills 6 5 6 3 0 15 10 :=
  check_sound (decodeTree 8 63 130407663911387954167860768990797952075251241637884336671793377475446853248206584803574501460).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1846 : Fills 6 9 6 3 0 15 22 :=
  @Fills.splitB 6 4 5 6 0 3 0 0 15 12 10 (box_1372) (box_1845)

private theorem box_1847 : Fills 6 9 6 0 2 18 25 :=
  @Fills.splitB 6 4 5 6 0 0 1 1 18 11 14 (box_685) (box_1162)

private theorem box_1848 : Fills 6 9 12 3 2 33 22 :=
  @Fills.splitC 6 9 6 6 3 0 0 2 15 18 22 (box_1846) (box_1847)

private theorem box_1849 : Fills 4 5 6 0 0 12 10 :=
  check_sound (decodeTree 8 63 3130906238574119373240790389538534136419036135933267854265176406453904362495401776005966593713896130952509476432363760226691523795380681849823260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1850 : Fills 8 5 6 0 0 24 20 :=
  @Fills.splitA 4 4 5 6 0 0 0 12 12 10 10 (box_1849) (box_1849)

private theorem box_1851 : Fills 8 9 6 0 0 24 36 :=
  @Fills.splitB 8 4 5 6 0 0 0 0 24 16 20 (box_1745.swap23) (box_1850)

private theorem box_1852 : Fills 4 4 6 0 3 9 8 :=
  check_sound (decodeTree 8 63 535561457933116635287481452739773887710963771636089033411822670838603355759923473628698946159644).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1853 : Fills 8 4 6 1 2 19 14 :=
  @Fills.splitA 4 4 4 6 0 1 2 9 10 8 6 (box_1852) (box_457)

private theorem box_1854 : Fills 8 5 2 0 1 6 21 :=
  check_sound (decodeTree 16 63 43335526617043272731352779679752920911040604567735649640054514287404668856924371620703729857029340386413187627042515167701966914).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1855 : Fills 8 5 4 1 0 13 20 :=
  check_sound (decodeTree 8 63 13756987257755476590783651058235941284995384626656901292103865127402467313727878552370322994502449854935678069526603814022137107606340568768217429108048119378).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1856 : Fills 8 5 6 1 1 19 20 :=
  @Fills.splitC 8 5 2 4 0 1 1 0 6 13 20 (box_1854) (box_1855)

private theorem box_1857 : Fills 8 9 6 2 3 18 34 :=
  @Fills.splitB 8 4 5 6 1 1 2 1 18 14 20 (box_1853) (box_1856)

private theorem box_1858 : Fills 8 9 12 2 3 42 34 :=
  @Fills.splitC 8 9 6 6 0 2 0 3 24 18 34 (box_1851) (box_1857)

private theorem box_1859 : Fills 14 9 12 5 0 75 56 :=
  @Fills.splitA 6 8 9 12 3 2 0 33 42 22 34 (box_1848) (box_1858)

private theorem box_1860 : Fills 14 15 12 8 0 72 94 :=
  @Fills.splitB 14 6 9 12 3 5 0 0 72 38 56 (box_1835) (box_1859)

private theorem box_1861 : Fills 7 4 12 0 0 42 14 :=
  @Fills.splitC 7 4 6 6 0 0 0 0 21 21 14 (box_1257.swap23) (box_1257.swap23)

private theorem box_1862 : Fills 7 8 12 1 1 41 26 :=
  @Fills.splitB 7 4 4 12 0 1 0 1 41 14 12 (box_1861) (box_1815.swap23)

private theorem box_1863 : Fills 14 8 12 2 0 82 52 :=
  @Fills.splitA 7 7 8 12 1 1 0 41 41 26 26 (box_1862) (box_1862)

private theorem box_1864 : Fills 14 15 12 3 0 81 99 :=
  @Fills.splitB 14 7 8 12 1 2 0 0 81 47 52 (box_1308.swap23) (box_1863)

private theorem box_1865 : Fills 14 15 24 11 0 153 91 :=
  @Fills.splitC 14 15 12 12 8 3 0 0 72 81 91 (box_1860) (box_1864)

private theorem box_1866 : Fills 14 30 24 20 0 144 185 :=
  @Fills.splitB 14 15 15 24 9 11 0 0 144 94 91 (box_1844) (box_1865)

private theorem box_1867 : Fills 14 30 30 25 0 180 180 :=
  @Fills.splitC 14 30 6 24 5 20 0 0 36 144 180 (box_1819) (box_1866)

private theorem box_1868 : Fills 14 60 30 50 0 155 360 :=
  @Fills.splitB 14 30 30 30 25 25 0 0 155 180 180 (box_1867) (box_1867)

private theorem box_1869 : Fills 14 60 60 100 0 310 310 :=
  @Fills.splitC 14 60 30 30 50 50 0 0 155 155 310 (box_1868) (box_1868)

private theorem box_1870 : Fills 14 120 60 200 0 210 620 :=
  @Fills.splitB 14 60 60 60 100 100 0 0 210 310 310 (box_1869) (box_1869)

private theorem box_1871 : Fills 14 120 120 400 0 420 420 :=
  @Fills.splitC 14 120 60 60 200 200 0 0 210 210 420 (box_1870) (box_1870)

private theorem box_1872 : Fills 14 240 120 800 0 20 840 :=
  @Fills.splitB 14 120 120 120 400 400 0 0 20 420 420 (box_1871) (box_1871)

private theorem box_1873 : Fills 14 240 240 1600 0 40 40 :=
  @Fills.splitC 14 240 120 120 800 800 0 0 20 20 40 (box_1872) (box_1872)

private theorem box_1874 : Fills 14 246 240 1640 0 0 41 :=
  @Fills.splitB 14 6 240 240 40 1600 0 0 0 1 40 (box_1822.swap23) (box_1873)

private theorem box_1875 : Fills 14 246 246 1681 0 0 0 :=
  @Fills.splitC 14 246 6 240 41 1640 0 0 0 0 0 (box_1823) (box_1874)

private theorem box_1876 : Fills 6 7 2 0 4 2 23 :=
  check_sound (decodeTree 16 63 2583037927833421502774917075611320001437950178512486422225762733679547607067038585831887032680396094804135093434290085939).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1877 : Fills 6 5 5 0 10 1 17 :=
  check_sound (decodeTree 16 63 248296830698273517246328391466381597170525446603046102749541891940726053556756158310062117885631648752527689672037089446684209110445120222448902100690512342231067046076547122).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1878 : Fills 6 7 5 1 14 0 22 :=
  @Fills.splitB 6 2 5 5 1 0 4 10 0 5 17 (box_1163.swap12.swap13) (box_1877)

private theorem box_1879 : Fills 6 7 7 1 18 2 22 :=
  @Fills.splitC 6 7 2 5 0 1 4 14 2 0 22 (box_1876) (box_1878)

private theorem box_1880 : Fills 7 7 3 0 8 1 28 :=
  check_sound (decodeTree 16 63 43336185251453724571071894667376479166258525520854507389138789526320000623693719846666032574075932877395125586115231464843915284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1881 : Fills 7 7 2 0 6 0 28 :=
  check_sound (decodeTree 16 63 3616704931118176489184790004337415695784647876992842945160588364477206187335498630839076834848221253752155071362020478292629624716022819559962335737215275498348595).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1882 : Fills 7 7 2 0 5 1 28 :=
  check_sound (decodeTree 16 63 2583037927833421502773278633795766780749471516660124503918814034838676489811761370102526698951478772008128499157144514611).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1883 : Fills 7 7 4 0 11 1 28 :=
  @Fills.splitC 7 7 2 2 0 0 6 5 0 1 28 (box_1881) (box_1882)

private theorem box_1884 : Fills 7 7 7 0 19 2 28 :=
  @Fills.splitC 7 7 3 4 0 0 8 11 1 1 28 (box_1880) (box_1883)

private theorem box_1885 : Fills 13 7 7 1 18 4 50 :=
  @Fills.splitA 6 7 7 7 1 0 18 2 2 22 28 (box_1879) (box_1884)

private theorem box_1886 : Fills 6 7 2 2 5 0 14 :=
  check_sound (decodeTree 8 63 3785067271280824386047560718916688000988663953550738725679062357181511871849563).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1887 : Fills 6 7 5 2 18 0 14 :=
  check_sound (decodeTree 8 63 14778039082466120790852558838289194433906730437565348167735760183293789134711805213971109526712742910800821418896165778929083929246176258124390094139889538413120800403).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1888 : Fills 6 7 7 4 23 0 12 :=
  @Fills.splitC 6 7 2 5 2 2 5 18 0 0 12 (box_1886) (box_1887)

private theorem box_1889 : Fills 7 3 3 0 6 0 7 :=
  check_sound (decodeTree 8 63 416209524530056669924806289639807300321479373055334344552755226).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1890 : Fills 7 7 3 0 12 0 21 :=
  @Fills.splitB 7 3 4 3 0 0 6 6 0 7 14 (box_1889) (box_1595.swap12)

private theorem box_1891 : Fills 7 7 2 0 8 0 21 :=
  check_sound (decodeTree 16 63 7215835980160132351549830892326474532374148249219715593204158632638861106002571013289411886385669259573778607369753443054270232072038473778855191264696094887387187).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1892 : Fills 7 7 4 0 15 1 21 :=
  @Fills.splitC 7 7 2 2 0 0 8 7 0 1 21 (box_1891) (box_439.swap12)

private theorem box_1893 : Fills 7 7 7 0 27 1 21 :=
  @Fills.splitC 7 7 3 4 0 0 12 15 0 1 21 (box_1890) (box_1892)

private theorem box_1894 : Fills 13 7 7 4 23 1 33 :=
  @Fills.splitA 6 7 7 7 4 0 23 0 1 12 21 (box_1888) (box_1893)

private theorem box_1895 : Fills 13 14 7 5 41 0 83 :=
  @Fills.splitB 13 7 7 7 1 4 18 23 0 50 33 (box_1885) (box_1894)

private theorem box_1896 : Fills 6 7 8 0 28 0 21 :=
  @Fills.splitC 6 7 4 4 0 0 14 14 0 0 21 (box_1257.swap12) (box_1257.swap12)

private theorem box_1897 : Fills 13 7 8 1 27 1 43 :=
  @Fills.splitA 6 7 7 8 0 1 27 0 1 21 22 (box_1896) (box_1233.swap12.swap13)

private theorem box_1898 : Fills 13 14 8 2 54 0 86 :=
  @Fills.splitB 13 7 7 8 1 1 27 27 0 43 43 (box_1897) (box_1897)

private theorem box_1899 : Fills 13 14 15 7 95 0 81 :=
  @Fills.splitC 13 14 7 8 5 2 41 54 0 0 81 (box_1895) (box_1898)

private theorem box_1900 : Fills 7 6 6 0 18 0 21 :=
  @Fills.splitA 3 4 6 6 0 0 18 0 0 9 12 (box_1133.swap12.swap13) (box_1372.swap12)

private theorem box_1901 : Fills 14 6 6 0 18 1 41 :=
  @Fills.splitA 7 7 6 6 0 0 18 0 1 21 20 (box_1900) (box_1314.swap12)

private theorem box_1902 : Fills 7 4 6 0 12 0 14 :=
  @Fills.splitA 3 4 4 6 0 0 12 0 0 6 8 (box_1736.swap12) (box_1744.swap12.swap13)

private theorem box_1903 : Fills 7 8 6 0 24 0 28 :=
  @Fills.splitB 7 4 4 6 0 0 12 12 0 14 14 (box_1902) (box_1902)

private theorem box_1904 : Fills 14 8 6 1 23 0 54 :=
  @Fills.splitA 7 7 8 6 0 1 23 0 0 28 26 (box_1903) (box_1315.swap12)

private theorem box_1905 : Fills 14 14 6 1 41 0 95 :=
  @Fills.splitB 14 6 8 6 0 1 18 23 0 41 54 (box_1901) (box_1904)

private theorem box_1906 : Fills 8 6 9 1 24 2 23 :=
  @Fills.splitC 8 6 4 5 0 1 12 12 0 2 23 (box_1517.swap12) (box_1430.swap12.swap13)

private theorem box_1907 : Fills 14 6 9 1 24 4 41 :=
  @Fills.splitA 6 8 6 9 0 1 24 2 2 18 23 (box_1847.swap12.swap13) (box_1906)

private theorem box_1908 : Fills 8 4 5 2 7 1 14 :=
  @Fills.splitA 4 4 4 5 0 2 7 1 0 8 6 (box_869.swap12.swap13) (box_1647.swap12)

private theorem box_1909 : Fills 8 4 5 1 9 2 13 :=
  @Fills.splitA 4 4 4 5 0 1 9 0 2 8 5 (box_793.swap12.swap13) (box_1694.swap12.swap13)

private theorem box_1910 : Fills 8 8 5 3 16 0 27 :=
  @Fills.splitB 8 4 4 5 2 1 7 9 0 14 13 (box_1908) (box_1909)

private theorem box_1911 : Fills 8 8 9 3 32 1 27 :=
  @Fills.splitC 8 8 4 5 0 3 16 16 1 0 27 (box_1674.swap12) (box_1910)

private theorem box_1912 : Fills 14 8 9 4 31 1 50 :=
  @Fills.splitA 6 8 8 9 1 3 31 0 1 23 27 (box_1840.swap12.swap13) (box_1911)

private theorem box_1913 : Fills 14 14 9 5 55 0 91 :=
  @Fills.splitB 14 6 8 9 1 4 24 31 0 41 50 (box_1907) (box_1912)

private theorem box_1914 : Fills 14 14 15 6 96 0 90 :=
  @Fills.splitC 14 14 6 9 1 5 41 55 0 0 90 (box_1905) (box_1913)

private theorem box_1915 : Fills 27 14 15 13 89 0 171 :=
  @Fills.splitA 13 14 14 15 7 6 89 0 0 81 90 (box_1899) (box_1914)

private theorem box_1916 : Fills 27 14 30 26 178 0 158 :=
  @Fills.splitC 27 14 15 15 13 13 89 89 0 0 158 (box_1915) (box_1915)

private theorem box_1917 : Fills 54 14 30 52 152 0 316 :=
  @Fills.splitA 27 27 14 30 26 26 152 0 0 158 158 (box_1916) (box_1916)

private theorem box_1918 : Fills 54 14 60 104 304 0 264 :=
  @Fills.splitC 54 14 30 30 52 52 152 152 0 0 264 (box_1917) (box_1917)

private theorem box_1919 : Fills 6 4 10 0 20 0 12 :=
  @Fills.splitC 6 4 5 5 0 0 10 10 0 0 12 (box_1849.swap12.swap13) (box_1849.swap12.swap13)

private theorem box_1920 : Fills 7 4 10 1 19 2 12 :=
  @Fills.splitC 7 4 4 6 0 1 8 11 1 1 12 (box_1607.swap12) (box_1737.swap12)

private theorem box_1921 : Fills 13 4 10 1 19 2 24 :=
  @Fills.splitA 6 7 4 10 0 1 19 0 2 12 12 (box_1919) (box_1920)

private theorem box_1922 : Fills 5 10 2 0 8 1 25 :=
  check_sound (decodeTree 16 63 2349118487530390326332230652201032866697482103430548193125203585236236095222357836335358012406536917954277459).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1923 : Fills 5 10 3 0 15 0 25 :=
  check_sound (decodeTree 16 63 22702446266365938363866957067058649183815848281483618323761297245014388771479858439507906825755821756701932097392682005977194204869271735135974568742407144357563635321840165851204832003291995307325735244690284673880461395).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1924 : Fills 5 10 5 0 23 1 25 :=
  @Fills.splitC 5 10 2 3 0 0 8 15 1 0 25 (box_1922) (box_1923)

private theorem box_1925 : Fills 5 5 5 0 10 0 15 :=
  check_sound (decodeTree 8 63 399376254231115023901796957850840085248665335145547123160298222654554487105453153147161850582791262728387426197109927078383773686838533137467412).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1926 : Fills 5 10 5 0 25 0 25 :=
  @Fills.splitB 5 5 5 5 0 0 10 15 0 15 10 (box_1925) (box_1925.swap13)

private theorem box_1927 : Fills 5 10 10 0 48 1 25 :=
  @Fills.splitC 5 10 5 5 0 0 23 25 1 0 25 (box_1924) (box_1926)

private theorem box_1928 : Fills 8 2 5 1 4 0 7 :=
  check_sound (decodeTree 8 63 17908183623231987280432020074983814992477267458760632249787739501473893789838779285210721297847959586).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1929 : Fills 8 8 3 0 11 1 32 :=
  check_sound (decodeTree 16 63 16213991859370889242995451376739766754645972199367547545779854270889458224616034376757384609362268282064581971413051164743189482338875839746298346507840992950110502538439431307284).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1930 : Fills 8 8 5 0 19 1 32 :=
  @Fills.splitC 8 8 2 3 0 0 8 11 0 1 32 (box_1623.swap12) (box_1929)

private theorem box_1931 : Fills 8 10 5 1 23 0 39 :=
  @Fills.splitB 8 2 8 5 1 0 4 19 0 7 32 (box_1928) (box_1930)

private theorem box_1932 : Fills 8 10 10 2 46 0 38 :=
  @Fills.splitC 8 10 5 5 1 1 23 23 0 0 38 (box_1931) (box_1931)

private theorem box_1933 : Fills 13 10 10 2 46 1 63 :=
  @Fills.splitA 5 8 10 10 0 2 46 1 0 25 38 (box_1927) (box_1932)

private theorem box_1934 : Fills 13 14 10 3 65 0 87 :=
  @Fills.splitB 13 4 10 10 1 2 19 46 0 24 63 (box_1921) (box_1933)

private theorem box_1935 : Fills 13 14 20 6 130 0 84 :=
  @Fills.splitC 13 14 10 10 3 3 65 65 0 0 84 (box_1934) (box_1934)

private theorem box_1936 : Fills 10 7 4 0 14 0 35 :=
  @Fills.splitA 4 6 7 4 0 0 14 0 0 14 21 (box_758.swap12) (box_1257.swap12)

private theorem box_1937 : Fills 10 2 6 2 4 0 8 :=
  check_sound (decodeTree 8 63 399376254100522261910680234206901870150218273125261016146110673018304032782403062542168695059273256966616905797747105486659624903188788026425450).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1938 : Fills 10 5 6 0 14 2 25 :=
  @Fills.splitC 10 5 2 4 0 0 5 9 0 2 25 (box_1241.swap12) (box_1243.swap12)

private theorem box_1939 : Fills 10 7 6 2 18 0 33 :=
  @Fills.splitB 10 2 5 6 2 0 4 14 0 8 25 (box_1937) (box_1938)

private theorem box_1940 : Fills 10 7 10 2 32 0 33 :=
  @Fills.splitC 10 7 4 6 0 2 14 18 0 0 33 (box_1936) (box_1939)

private theorem box_1941 : Fills 14 7 10 2 32 2 46 :=
  @Fills.splitA 4 10 7 10 0 2 32 2 0 13 33 (box_1244.swap12.swap13) (box_1940)

private theorem box_1942 : Fills 14 14 10 4 64 0 92 :=
  @Fills.splitB 14 7 7 10 2 2 32 32 0 46 46 (box_1941) (box_1941)

private theorem box_1943 : Fills 14 14 20 8 128 0 88 :=
  @Fills.splitC 14 14 10 10 4 4 64 64 0 0 88 (box_1942) (box_1942)

private theorem box_1944 : Fills 27 14 20 14 122 0 172 :=
  @Fills.splitA 13 14 14 20 6 8 122 0 0 84 88 (box_1935) (box_1943)

private theorem box_1945 : Fills 7 8 9 3 33 0 23 :=
  @Fills.splitC 7 8 3 6 1 2 11 22 0 0 23 (box_1611.swap12) (box_1738.swap12)

private theorem box_1946 : Fills 13 8 9 3 33 0 47 :=
  @Fills.splitA 6 7 8 9 0 3 33 0 0 24 23 (box_1851.swap12.swap13) (box_1945)

private theorem box_1947 : Fills 13 14 9 3 60 0 84 :=
  @Fills.splitB 13 6 8 9 0 3 27 33 0 37 47 (box_1485.swap12.swap13) (box_1946)

private theorem box_1948 : Fills 6 4 5 0 8 3 12 :=
  check_sound (decodeTree 8 63 2529117478166592590946318775252233109286137335702440777593544329765853842715848270426216395204613792717325133647856146).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1949 : Fills 6 4 11 0 20 3 12 :=
  @Fills.splitC 6 4 5 6 0 0 8 12 3 0 12 (box_1948) (box_1810.swap12)

private theorem box_1950 : Fills 7 4 5 0 10 0 14 :=
  @Fills.splitA 3 4 4 5 0 0 10 0 0 6 8 (box_1693.swap12.swap13) (box_793.swap12.swap13)

private theorem box_1951 : Fills 7 4 6 3 7 2 11 :=
  @Fills.splitA 3 4 4 6 1 2 7 1 1 5 6 (box_427.swap12.swap13) (box_456.swap12)

private theorem box_1952 : Fills 7 4 11 3 17 2 11 :=
  @Fills.splitC 7 4 5 6 0 3 10 7 0 2 11 (box_1950) (box_1951)

private theorem box_1953 : Fills 13 4 11 3 17 5 23 :=
  @Fills.splitA 6 7 4 11 0 3 17 3 2 12 11 (box_1949) (box_1952)

private theorem box_1954 : Fills 6 5 5 0 15 1 11 :=
  check_sound (decodeTree 8 63 173715014576699059858503748822057733222840703843904513695549959311551634910442286370945511556038575689952827612589418314503708698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1955 : Fills 6 10 5 0 25 1 28 :=
  @Fills.splitB 6 5 5 5 0 0 10 15 1 17 11 (box_1877) (box_1954)

private theorem box_1956 : Fills 6 6 2 1 5 0 15 :=
  check_sound (decodeTree 8 63 260605165529387411330413026656654314366008471148371047055482606959229635551658400361042963).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1957 : Fills 6 6 6 3 15 0 13 :=
  @Fills.splitC 6 6 2 4 1 2 5 10 0 0 13 (box_1956) (box_1685.swap12.swap13)

private theorem box_1958 : Fills 6 10 6 3 25 0 25 :=
  @Fills.splitB 6 4 6 6 0 3 10 15 0 12 13 (box_1070.swap12.swap13) (box_1957)

private theorem box_1959 : Fills 6 10 11 3 50 1 25 :=
  @Fills.splitC 6 10 5 6 0 3 25 25 1 0 25 (box_1955) (box_1958)

private theorem box_1960 : Fills 3 5 5 0 10 0 9 :=
  check_sound (decodeTree 8 63 3792304278099341174082163606048621977576128687732376616911602313144770979530772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1961 : Fills 4 5 5 0 10 1 11 :=
  check_sound (decodeTree 8 63 9099373191553409338574267534854541209382147766736116935590103595580193496481926836717310365244557254674).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1962 : Fills 7 5 5 0 10 1 20 :=
  @Fills.splitA 3 4 5 5 0 0 10 0 1 9 11 (box_1960) (box_1961)

private theorem box_1963 : Fills 3 5 5 0 15 0 6 :=
  check_sound (decodeTree 8 63 7497538055481313816727411460437342751466903078500841358242104822219828284197908).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1964 : Fills 4 5 5 0 15 1 7 :=
  check_sound (decodeTree 8 63 140325871257043027221861829757475538818911202035397419091950129990130472297520170104215697727578325010).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1965 : Fills 7 5 5 0 15 1 13 :=
  @Fills.splitA 3 4 5 5 0 0 15 0 1 6 7 (box_1963) (box_1964)

private theorem box_1966 : Fills 7 10 5 0 25 1 33 :=
  @Fills.splitB 7 5 5 5 0 0 10 15 1 20 13 (box_1962) (box_1965)

private theorem box_1967 : Fills 7 10 6 2 26 1 31 :=
  @Fills.splitB 7 2 8 6 0 2 6 20 1 6 25 (box_1684.swap12) (box_1687.swap12)

private theorem box_1968 : Fills 7 10 11 2 51 2 31 :=
  @Fills.splitC 7 10 5 6 0 2 25 26 1 1 31 (box_1966) (box_1967)

private theorem box_1969 : Fills 13 10 11 5 48 3 56 :=
  @Fills.splitA 6 7 10 11 3 2 48 1 2 25 31 (box_1959) (box_1968)

private theorem box_1970 : Fills 13 14 11 8 65 0 79 :=
  @Fills.splitB 13 4 10 11 3 5 17 48 0 23 56 (box_1953) (box_1969)

private theorem box_1971 : Fills 13 14 20 11 125 0 76 :=
  @Fills.splitC 13 14 9 11 3 8 60 65 0 0 76 (box_1947) (box_1970)

private theorem box_1972 : Fills 27 14 20 19 117 0 164 :=
  @Fills.splitA 13 14 14 20 11 8 117 0 0 76 88 (box_1971) (box_1943)

private theorem box_1973 : Fills 54 14 20 33 103 0 336 :=
  @Fills.splitA 27 27 14 20 14 19 103 0 0 172 164 (box_1944) (box_1972)

private theorem box_1974 : Fills 26 14 20 17 119 0 160 :=
  @Fills.splitA 13 13 14 20 6 11 119 0 0 84 76 (box_1935) (box_1971)

private theorem box_1975 : Fills 26 14 40 34 238 0 143 :=
  @Fills.splitC 26 14 20 20 17 17 119 119 0 0 143 (box_1974) (box_1974)

private theorem box_1976 : Fills 28 14 20 16 120 0 176 :=
  @Fills.splitA 14 14 14 20 8 8 120 0 0 88 88 (box_1943) (box_1943)

private theorem box_1977 : Fills 28 14 40 32 240 0 160 :=
  @Fills.splitC 28 14 20 20 16 16 120 120 0 0 160 (box_1976) (box_1976)

private theorem box_1978 : Fills 54 14 40 66 206 0 303 :=
  @Fills.splitA 26 28 14 40 34 32 206 0 0 143 160 (box_1975) (box_1977)

private theorem box_1979 : Fills 54 14 60 99 309 0 270 :=
  @Fills.splitC 54 14 20 40 33 66 103 206 0 0 270 (box_1973) (box_1978)

private theorem box_1980 : Fills 108 14 60 203 205 0 534 :=
  @Fills.splitA 54 54 14 60 104 99 205 0 0 264 270 (box_1918) (box_1979)

private theorem box_1981 : Fills 108 14 120 406 410 0 331 :=
  @Fills.splitC 108 14 60 60 203 203 205 205 0 0 331 (box_1980) (box_1980)

private theorem box_1982 : Fills 6 7 7 0 21 2 22 :=
  @Fills.splitA 3 3 7 7 0 0 21 1 1 11 11 (box_856.swap12) (box_856.swap12)

private theorem box_1983 : Fills 7 7 7 0 21 2 26 :=
  @Fills.splitA 3 4 7 7 0 0 21 1 1 11 15 (box_856.swap12) (box_1892.swap13)

private theorem box_1984 : Fills 13 7 7 0 21 4 48 :=
  @Fills.splitA 6 7 7 7 0 0 21 2 2 22 26 (box_1982) (box_1983)

private theorem box_1985 : Fills 5 7 3 0 12 0 15 :=
  check_sound (decodeTree 8 63 322613568853519175127954358888049989676915032302879107322022452568273957200304664322285497819734541787617219981171739).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1986 : Fills 5 7 7 1 26 0 14 :=
  @Fills.splitC 5 7 3 4 0 1 12 14 0 0 14 (box_1985) (box_1120.swap12)

private theorem box_1987 : Fills 3 7 7 2 25 0 6 :=
  check_sound (decodeTree 8 63 662670191103740920480742450035315449611056151285138752890256660861719045048808108683125213439504401829272628060176463531092).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1988 : Fills 8 7 7 3 24 0 20 :=
  @Fills.splitA 3 5 7 7 2 1 24 0 0 6 14 (box_1987) (box_1986)

private theorem box_1989 : Fills 13 7 7 4 23 0 34 :=
  @Fills.splitA 5 8 7 7 1 3 23 0 0 14 20 (box_1986) (box_1988)

private theorem box_1990 : Fills 13 14 7 4 44 0 82 :=
  @Fills.splitB 13 7 7 7 0 4 21 23 0 48 34 (box_1984) (box_1989)

private theorem box_1991 : Fills 14 7 7 0 21 3 53 :=
  @Fills.splitA 7 7 7 7 0 0 21 2 1 26 27 (box_1983) (box_1893.swap13)

private theorem box_1992 : Fills 4 7 4 1 14 0 11 :=
  check_sound (decodeTree 8 63 582834823634654818494667337371266861800598502270448896051323111030387661322924172401243).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_1993 : Fills 4 7 7 1 26 0 11 :=
  @Fills.splitC 4 7 3 4 0 1 12 14 0 0 11 (box_928.swap12) (box_1992)

private theorem box_1994 : Fills 10 7 7 2 25 0 28 :=
  @Fills.splitA 5 5 7 7 1 1 25 0 0 14 14 (box_1986) (box_1986)

private theorem box_1995 : Fills 14 7 7 3 24 0 39 :=
  @Fills.splitA 4 10 7 7 1 2 24 0 0 11 28 (box_1993) (box_1994)

private theorem box_1996 : Fills 14 14 7 3 45 0 92 :=
  @Fills.splitB 14 7 7 7 0 3 21 24 0 53 39 (box_1991) (box_1995)

private theorem box_1997 : Fills 27 14 7 7 41 0 174 :=
  @Fills.splitA 13 14 14 7 4 3 41 0 0 82 92 (box_1990) (box_1996)

private theorem box_1998 : Fills 27 14 7 4 44 0 182 :=
  @Fills.splitA 12 15 14 7 1 3 44 0 0 83 99 (box_1308.swap12) (box_1309.swap12)

private theorem box_1999 : Fills 54 14 7 11 37 0 356 :=
  @Fills.splitA 27 27 14 7 7 4 37 0 0 174 182 (box_1997) (box_1998)

private theorem box_2000 : Fills 54 14 7 8 40 0 364 :=
  @Fills.splitA 27 27 14 7 4 4 40 0 0 182 182 (box_1998) (box_1998)

private theorem box_2001 : Fills 108 14 7 19 29 0 720 :=
  @Fills.splitA 54 54 14 7 11 8 29 0 0 356 364 (box_1999) (box_2000)

private theorem box_2002 : Fills 6 7 3 0 9 0 24 :=
  check_sound (decodeTree 16 63 1018012898863039366207810294464324287038665950632480690785943412146231615079918692805249095561885789871031656828665194827076286025489697105132129130049392405708408690904866238515).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2003 : Fills 7 3 3 0 3 0 14 :=
  check_sound (decodeTree 8 63 210521454861912757874933759916938413373308765866944743256514586).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2004 : Fills 7 7 3 0 9 0 28 :=
  @Fills.splitB 7 3 4 3 0 0 3 6 0 14 14 (box_2003) (box_1595.swap12)

private theorem box_2005 : Fills 13 7 3 0 9 0 52 :=
  @Fills.splitA 6 7 7 3 0 0 9 0 0 24 28 (box_2002) (box_2004)

private theorem box_2006 : Fills 6 7 3 0 12 0 18 :=
  check_sound (decodeTree 8 63 5811689393893499246198225473077810585667581658537698274458630848725735010274498462427213601443031442639664430648306404069292959951899).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2007 : Fills 13 7 3 0 12 0 39 :=
  @Fills.splitA 6 7 7 3 0 0 12 0 0 18 21 (box_2006) (box_1890)

private theorem box_2008 : Fills 13 14 3 0 21 0 91 :=
  @Fills.splitB 13 7 7 3 0 0 9 12 0 52 39 (box_2005) (box_2007)

private theorem box_2009 : Fills 14 6 3 0 9 1 40 :=
  @Fills.splitA 7 7 6 3 0 0 9 0 1 21 19 (box_1510.swap12) (box_1483.swap12.swap13)

private theorem box_2010 : Fills 14 8 3 1 11 0 53 :=
  @Fills.splitA 7 7 8 3 0 1 11 0 0 28 25 (box_1596.swap12) (box_1611.swap12)

private theorem box_2011 : Fills 14 14 3 1 20 0 93 :=
  @Fills.splitB 14 6 8 3 0 1 9 11 0 40 53 (box_2009) (box_2010)

private theorem box_2012 : Fills 27 14 3 1 20 0 184 :=
  @Fills.splitA 13 14 14 3 0 1 20 0 0 91 93 (box_2008) (box_2011)

private theorem box_2013 : Fills 12 7 2 0 6 2 41 :=
  check_sound (decodeTree 32 63 4351231819842073063847037092881681679810406131984874090248955758818655397272360074041910896719440022976327309214554397035275612429979489616920662728729834159732717224641018602305664057538).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2014 : Fills 6 7 10 0 35 0 21 :=
  @Fills.splitC 6 7 4 6 0 0 14 21 0 0 21 (box_1257.swap12) (box_1811.swap12)

private theorem box_2015 : Fills 12 7 10 2 33 0 39 :=
  @Fills.splitA 6 6 7 10 0 2 33 0 0 21 18 (box_2014) (box_1939.swap13)

private theorem box_2016 : Fills 12 7 12 2 39 2 39 :=
  @Fills.splitC 12 7 2 10 0 2 6 33 2 0 39 (box_2013) (box_2015)

private theorem box_2017 : Fills 12 14 12 4 78 0 78 :=
  @Fills.splitB 12 7 7 12 2 2 39 39 0 39 39 (box_2016) (box_2016)

private theorem box_2018 : Fills 12 14 24 8 156 0 74 :=
  @Fills.splitC 12 14 12 12 4 4 78 78 0 0 74 (box_2017) (box_2017)

private theorem box_2019 : Fills 27 14 24 17 147 0 168 :=
  @Fills.splitA 12 15 14 24 8 9 147 0 0 74 94 (box_2018) (box_1844.swap12)

private theorem box_2020 : Fills 27 14 27 18 167 0 167 :=
  @Fills.splitC 27 14 3 24 1 17 20 147 0 0 167 (box_2012) (box_2019)

private theorem box_2021 : Fills 27 14 30 19 187 0 166 :=
  @Fills.splitC 27 14 3 27 1 18 20 167 0 0 166 (box_2012) (box_2020)

private theorem box_2022 : Fills 54 14 30 38 168 0 332 :=
  @Fills.splitA 27 27 14 30 19 19 168 0 0 166 166 (box_2021) (box_2021)

private theorem box_2023 : Fills 54 14 60 76 336 0 294 :=
  @Fills.splitC 54 14 30 30 38 38 168 168 0 0 294 (box_2022) (box_2022)

private theorem box_2024 : Fills 6 6 4 0 10 0 21 :=
  check_sound (decodeTree 16 63 56261507422256096267458173927410064762238428458961867046422805593880141351890141237263397517804337882135819830762516970612446723013931221749071589687347).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2025 : Fills 7 6 4 0 10 1 23 :=
  check_sound (decodeTree 16 63 1254673541508972654978659824710914538000926138628885768280444134830645489638437364364449327330565795380800383910148469704099497578166663123174448726859825100122762976258956422504267178325222953010).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2026 : Fills 13 6 4 0 10 1 44 :=
  @Fills.splitA 6 7 6 4 0 0 10 0 1 21 23 (box_2024) (box_2025)

private theorem box_2027 : Fills 6 4 4 0 10 0 9 :=
  check_sound (decodeTree 8 63 6851190426462705663876547712083971033907470151698).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2028 : Fills 6 8 4 0 18 0 21 :=
  @Fills.splitB 6 4 4 4 0 0 8 10 0 12 9 (box_1744.swap12) (box_2027)

private theorem box_2029 : Fills 7 4 4 1 9 0 9 :=
  check_sound (decodeTree 8 63 1795998463154639513551253723436540502712639852223213658).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2030 : Fills 7 8 4 1 17 0 22 :=
  @Fills.splitB 7 4 4 4 0 1 8 9 0 13 9 (box_1607.swap12) (box_2029)

private theorem box_2031 : Fills 13 8 4 1 17 0 43 :=
  @Fills.splitA 6 7 8 4 0 1 17 0 0 21 22 (box_2028) (box_2030)

private theorem box_2032 : Fills 13 14 4 1 27 0 87 :=
  @Fills.splitB 13 6 8 4 0 1 10 17 0 44 43 (box_2026) (box_2031)

private theorem box_2033 : Fills 14 6 4 1 11 0 40 :=
  @Fills.splitA 7 7 6 4 0 1 11 0 0 21 19 (box_1310.swap12) (box_1345.swap12)

private theorem box_2034 : Fills 14 8 4 0 16 1 54 :=
  @Fills.splitA 7 7 8 4 0 0 16 0 1 28 26 (box_1602.swap12) (box_1709.swap12.swap13)

private theorem box_2035 : Fills 14 14 4 1 27 0 94 :=
  @Fills.splitB 14 6 8 4 1 0 11 16 0 40 54 (box_2033) (box_2034)

private theorem box_2036 : Fills 27 14 4 2 26 0 181 :=
  @Fills.splitA 13 14 14 4 1 1 26 0 0 87 94 (box_2032) (box_2035)

private theorem box_2037 : Fills 6 3 4 0 4 0 12 :=
  check_sound (decodeTree 8 63 3792304278099340989887576463727347622748214437385301542253888973664641601921050).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2038 : Fills 6 7 4 0 12 0 24 :=
  @Fills.splitB 6 3 4 4 0 0 4 8 0 12 12 (box_2037) (box_1744.swap12)

private theorem box_2039 : Fills 7 3 4 0 4 0 14 :=
  check_sound (decodeTree 8 63 17909184736784774542700263032780651344593407149638714924845005321394793774270166369097630476267053082).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2040 : Fills 7 7 4 0 12 0 28 :=
  @Fills.splitB 7 3 4 4 0 0 4 8 0 14 14 (box_2039) (box_1005.swap12)

private theorem box_2041 : Fills 13 7 4 0 12 0 52 :=
  @Fills.splitA 6 7 7 4 0 0 12 0 0 24 28 (box_2038) (box_2040)

private theorem box_2042 : Fills 6 7 4 0 16 0 18 :=
  check_sound (decodeTree 16 63 2522853237115166466229092116152342577758652905763263966039654489449900806849592514726996329608013477585707059).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2043 : Fills 7 3 4 0 8 0 7 :=
  check_sound (decodeTree 8 63 35407190535080698624751221646896907904024888991892224594504789783748078755078905367394754253845835802).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2044 : Fills 7 7 4 0 16 0 21 :=
  @Fills.splitB 7 3 4 4 0 0 8 8 0 7 14 (box_2043) (box_1005.swap12)

private theorem box_2045 : Fills 13 7 4 0 16 0 39 :=
  @Fills.splitA 6 7 7 4 0 0 16 0 0 18 21 (box_2042) (box_2044)

private theorem box_2046 : Fills 13 14 4 0 28 0 91 :=
  @Fills.splitB 13 7 7 4 0 0 12 16 0 52 39 (box_2041) (box_2045)

private theorem box_2047 : Fills 27 14 4 1 27 0 185 :=
  @Fills.splitA 13 14 14 4 0 1 27 0 0 91 94 (box_2046) (box_2035)

private theorem box_2048 : Fills 54 14 4 3 25 0 366 :=
  @Fills.splitA 27 27 14 4 2 1 25 0 0 181 185 (box_2036) (box_2047)

private theorem box_2049 : Fills 12 14 14 2 94 0 82 :=
  @Fills.splitC 12 14 7 7 1 1 47 47 0 0 82 (box_1308.swap12) (box_1308.swap12)

private theorem box_2050 : Fills 14 7 6 1 20 1 46 :=
  @Fills.splitA 6 8 7 6 0 1 20 0 1 21 25 (box_1811.swap12) (box_1258.swap12.swap13)

private theorem box_2051 : Fills 14 14 6 2 40 0 92 :=
  @Fills.splitB 14 7 7 6 1 1 20 20 0 46 46 (box_2050) (box_2050)

private theorem box_2052 : Fills 14 6 8 1 21 4 41 :=
  @Fills.splitA 6 8 6 8 0 1 21 2 2 18 23 (box_1395.swap12.swap13) (box_1529.swap12)

private theorem box_2053 : Fills 14 14 8 5 49 0 89 :=
  @Fills.splitB 14 6 8 8 1 4 21 28 0 41 48 (box_2052) (box_1698.swap12.swap13)

private theorem box_2054 : Fills 14 14 14 7 89 0 87 :=
  @Fills.splitC 14 14 6 8 2 5 40 49 0 0 87 (box_2051) (box_2053)

private theorem box_2055 : Fills 26 14 14 9 87 0 169 :=
  @Fills.splitA 12 14 14 14 2 7 87 0 0 82 87 (box_2049) (box_2054)

private theorem box_2056 : Fills 26 14 28 18 174 0 160 :=
  @Fills.splitC 26 14 14 14 9 9 87 87 0 0 160 (box_2055) (box_2055)

private theorem box_2057 : Fills 4 14 4 1 26 0 25 :=
  @Fills.splitB 4 6 8 4 1 0 11 15 0 10 15 (box_682.swap12) (box_1661.swap12)

private theorem box_2058 : Fills 12 7 4 1 13 1 38 :=
  @Fills.splitA 6 6 7 4 0 1 13 0 1 21 17 (box_1257.swap12) (box_920.swap12)

private theorem box_2059 : Fills 12 14 4 2 25 0 79 :=
  @Fills.splitB 12 7 7 4 1 1 12 13 0 41 38 (box_1815.swap12) (box_2058)

private theorem box_2060 : Fills 12 2 4 1 3 0 11 :=
  check_sound (decodeTree 8 63 84571211392460127881941636963711401922516863162021511431832341208674652994029791234339643168188019683308866191486895349810).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2061 : Fills 12 14 4 1 26 0 83 :=
  @Fills.splitB 12 2 12 4 1 0 3 23 0 11 72 (box_2060) (box_1306.swap12)

private theorem box_2062 : Fills 24 14 4 3 24 0 162 :=
  @Fills.splitA 12 12 14 4 2 1 24 0 0 79 83 (box_2059) (box_2061)

private theorem box_2063 : Fills 28 14 4 4 23 0 187 :=
  @Fills.splitA 4 24 14 4 1 3 23 0 0 25 162 (box_2057) (box_2062)

private theorem box_2064 : Fills 4 14 12 0 84 0 28 :=
  @Fills.splitB 4 7 7 12 0 0 42 42 0 14 14 (box_1861.swap12) (box_1861.swap12)

private theorem box_2065 : Fills 4 6 12 1 34 0 11 :=
  @Fills.splitC 4 6 6 6 0 1 18 16 0 0 11 (box_1372.swap12) (box_1378.swap12.swap13)

private theorem box_2066 : Fills 4 8 12 0 46 1 16 :=
  @Fills.splitC 4 8 6 6 0 0 22 24 1 0 16 (box_1640.swap12) (box_1745.swap12.swap13)

private theorem box_2067 : Fills 4 14 12 1 80 0 27 :=
  @Fills.splitB 4 6 8 12 1 0 34 46 0 11 16 (box_2065) (box_2066)

private theorem box_2068 : Fills 4 14 24 1 164 0 27 :=
  @Fills.splitC 4 14 12 12 0 1 84 80 0 0 27 (box_2064) (box_2067)

private theorem box_2069 : Fills 12 7 12 2 40 2 38 :=
  @Fills.splitC 12 7 6 6 1 1 20 20 1 1 38 (box_1812.swap12) (box_1812.swap12)

private theorem box_2070 : Fills 12 14 12 4 79 0 77 :=
  @Fills.splitB 12 7 7 12 2 2 40 39 0 38 39 (box_2069) (box_2016)

private theorem box_2071 : Fills 6 6 8 0 24 0 18 :=
  check_sound (decodeTree 16 63 15836206491385934381407307436268329772411479134391091034039695563048576612681435198280987475545593468008975502660956090274567674070047032128375704033703260008246984772).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2072 : Fills 6 6 8 2 22 0 15 :=
  @Fills.splitC 6 6 4 4 1 1 11 11 0 0 15 (box_1378.swap12) (box_1378.swap12)

private theorem box_2073 : Fills 12 6 8 2 22 0 33 :=
  @Fills.splitA 6 6 6 8 0 2 22 0 0 18 15 (box_2071) (box_2072)

private theorem box_2074 : Fills 12 6 12 3 33 0 32 :=
  @Fills.splitC 12 6 4 8 1 2 11 22 0 0 32 (box_2065.swap13) (box_2073)

private theorem box_2075 : Fills 12 8 4 0 15 2 47 :=
  @Fills.splitA 4 8 8 4 0 0 15 1 1 15 32 (box_1661.swap12) (box_1625.swap12)

private theorem box_2076 : Fills 6 8 8 0 32 0 24 :=
  @Fills.splitC 6 8 4 4 0 0 16 16 0 0 24 (box_1745.swap12) (box_1745.swap12)

private theorem box_2077 : Fills 6 8 8 0 32 1 23 :=
  @Fills.splitA 3 3 8 8 0 0 32 0 1 12 11 (box_1654.swap12.swap13) (box_1929.swap13)

private theorem box_2078 : Fills 12 8 8 0 32 1 47 :=
  @Fills.splitA 6 6 8 8 0 0 32 0 1 24 23 (box_2076) (box_2077)

private theorem box_2079 : Fills 12 8 12 0 47 3 47 :=
  @Fills.splitC 12 8 4 8 0 0 15 32 2 1 47 (box_2075) (box_2078)

private theorem box_2080 : Fills 12 14 12 3 80 0 79 :=
  @Fills.splitB 12 6 8 12 3 0 33 47 0 32 47 (box_2074) (box_2079)

private theorem box_2081 : Fills 24 14 12 7 76 0 156 :=
  @Fills.splitA 12 12 14 12 4 3 76 0 0 77 79 (box_2070) (box_2080)

private theorem box_2082 : Fills 6 6 6 0 18 0 18 :=
  @Fills.splitC 6 6 3 3 0 0 9 9 0 0 18 (box_1133.swap12) (box_1133.swap12)

private theorem box_2083 : Fills 12 6 6 3 15 0 31 :=
  @Fills.splitA 6 6 6 6 3 0 15 0 0 13 18 (box_1957) (box_2082)

private theorem box_2084 : Fills 12 6 6 0 18 2 34 :=
  @Fills.splitA 6 6 6 6 0 0 18 1 1 17 17 (box_1135.swap12.swap13) (box_1135.swap12.swap13)

private theorem box_2085 : Fills 12 6 12 3 33 2 31 :=
  @Fills.splitC 12 6 6 6 3 0 15 18 0 2 31 (box_2083) (box_2084)

private theorem box_2086 : Fills 12 8 6 1 21 3 46 :=
  @Fills.splitA 5 7 8 6 0 1 21 2 1 19 27 (box_1838.swap12) (box_1641.swap12)

private theorem box_2087 : Fills 6 8 6 0 24 0 24 :=
  @Fills.splitB 6 4 4 6 0 0 12 12 0 12 12 (box_1810.swap12) (box_1810.swap12)

private theorem box_2088 : Fills 12 8 6 1 23 0 46 :=
  @Fills.splitA 6 6 8 6 0 1 23 0 0 24 22 (box_2087) (box_1136.swap12.swap13)

private theorem box_2089 : Fills 12 8 12 2 44 3 45 :=
  @Fills.splitC 12 8 6 6 1 1 21 23 3 0 45 (box_2086) (box_2088)

private theorem box_2090 : Fills 12 14 12 5 77 0 76 :=
  @Fills.splitB 12 6 8 12 3 2 33 44 0 31 45 (box_2085) (box_2089)

private theorem box_2091 : Fills 24 14 12 9 73 0 154 :=
  @Fills.splitA 12 12 14 12 4 5 73 0 0 78 76 (box_2017) (box_2090)

private theorem box_2092 : Fills 24 14 24 16 149 0 147 :=
  @Fills.splitC 24 14 12 12 7 9 76 73 0 0 147 (box_2081) (box_2091)

private theorem box_2093 : Fills 28 14 24 17 148 0 174 :=
  @Fills.splitA 4 24 14 24 1 16 148 0 0 27 147 (box_2068) (box_2092)

private theorem box_2094 : Fills 28 14 28 21 171 0 170 :=
  @Fills.splitC 28 14 4 24 4 17 23 148 0 0 170 (box_2063) (box_2093)

private theorem box_2095 : Fills 54 14 28 39 153 0 330 :=
  @Fills.splitA 26 28 14 28 18 21 153 0 0 160 170 (box_2056) (box_2094)

private theorem box_2096 : Fills 54 14 56 78 306 0 291 :=
  @Fills.splitC 54 14 28 28 39 39 153 153 0 0 291 (box_2095) (box_2095)

private theorem box_2097 : Fills 54 14 60 81 331 0 288 :=
  @Fills.splitC 54 14 4 56 3 78 25 306 0 0 288 (box_2048) (box_2096)

private theorem box_2098 : Fills 108 14 60 157 255 0 582 :=
  @Fills.splitA 54 54 14 60 76 81 255 0 0 294 288 (box_2023) (box_2097)

private theorem box_2099 : Fills 108 14 120 314 510 0 425 :=
  @Fills.splitC 108 14 60 60 157 157 255 255 0 0 425 (box_2098) (box_2098)

private theorem box_2100 : Fills 108 14 127 333 539 0 406 :=
  @Fills.splitC 108 14 7 120 19 314 29 510 0 0 406 (box_2001) (box_2099)

private theorem box_2101 : Fills 7 8 5 0 20 0 28 :=
  @Fills.splitB 7 4 4 5 0 0 10 10 0 14 14 (box_1950) (box_1950)

private theorem box_2102 : Fills 3 8 5 1 17 0 11 :=
  check_sound (decodeTree 8 63 2353219205201630130016194131633849439548539344754862505433821861047724600888244426076219983629556764503599131).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2103 : Fills 4 8 5 0 18 1 16 :=
  check_sound (decodeTree 16 63 1284604782039195814334585359515692333118363165687026393653029691896584562311108841112468660759040596249005275089129309105097805533501187833269812559182749480324310471972048389824201527763419458245702741168195).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2104 : Fills 7 8 5 1 17 1 27 :=
  @Fills.splitA 3 4 8 5 1 0 17 0 1 11 16 (box_2102) (box_2103)

private theorem box_2105 : Fills 7 8 10 1 37 1 27 :=
  @Fills.splitC 7 8 5 5 0 1 20 17 0 1 27 (box_2101) (box_2104)

private theorem box_2106 : Fills 7 14 10 2 66 0 46 :=
  @Fills.splitB 7 6 8 10 1 1 29 37 0 19 27 (box_1346.swap12) (box_2105)

private theorem box_2107 : Fills 7 14 20 4 132 0 44 :=
  @Fills.splitC 7 14 10 10 2 2 66 66 0 0 44 (box_2106) (box_2106)

private theorem box_2108 : Fills 7 14 4 1 26 0 47 :=
  @Fills.splitB 7 7 7 4 0 1 11 15 0 28 19 (box_1883) (box_1083.swap12)

private theorem box_2109 : Fills 7 14 24 2 166 0 46 :=
  @Fills.splitC 7 14 12 12 1 1 83 83 0 0 46 (box_1308.swap12.swap13) (box_1308.swap12.swap13)

private theorem box_2110 : Fills 7 14 36 3 249 0 45 :=
  @Fills.splitC 7 14 12 24 1 2 83 166 0 0 45 (box_1308.swap12.swap13) (box_2109)

private theorem box_2111 : Fills 7 14 40 4 275 0 44 :=
  @Fills.splitC 7 14 4 36 1 3 26 249 0 0 44 (box_2108) (box_2110)

private theorem box_2112 : Fills 7 14 60 8 407 0 40 :=
  @Fills.splitC 7 14 20 40 4 4 132 275 0 0 40 (box_2107) (box_2111)

private theorem box_2113 : Fills 7 14 30 6 198 0 42 :=
  @Fills.splitC 7 14 15 15 3 3 99 99 0 0 42 (box_1309.swap12.swap13) (box_1309.swap12.swap13)

private theorem box_2114 : Fills 7 14 60 12 396 0 36 :=
  @Fills.splitC 7 14 30 30 6 6 198 198 0 0 36 (box_2113) (box_2113)

private theorem box_2115 : Fills 7 14 120 20 803 0 28 :=
  @Fills.splitC 7 14 60 60 8 12 407 396 0 0 28 (box_2112) (box_2114)

private theorem box_2116 : Fills 12 14 24 7 158 0 75 :=
  @Fills.splitC 12 14 12 12 4 3 78 80 0 0 75 (box_2017) (box_2080)

private theorem box_2117 : Fills 12 14 30 9 197 0 73 :=
  @Fills.splitC 12 14 6 24 2 7 39 158 0 0 73 (box_1817.swap12) (box_2116)

private theorem box_2118 : Fills 12 14 60 18 394 0 64 :=
  @Fills.splitC 12 14 30 30 9 9 197 197 0 0 64 (box_2117) (box_2117)

private theorem box_2119 : Fills 12 14 30 10 195 0 72 :=
  @Fills.splitC 12 14 6 24 2 8 39 156 0 0 72 (box_1817.swap12) (box_2018)

private theorem box_2120 : Fills 12 14 60 19 392 0 63 :=
  @Fills.splitC 12 14 30 30 10 9 195 197 0 0 63 (box_2119) (box_2117)

private theorem box_2121 : Fills 12 14 120 37 786 0 45 :=
  @Fills.splitC 12 14 60 60 18 19 394 392 0 0 45 (box_2118) (box_2120)

private theorem box_2122 : Fills 12 14 18 6 117 0 76 :=
  @Fills.splitC 12 14 6 12 2 4 39 78 0 0 76 (box_1817.swap12) (box_2017)

private theorem box_2123 : Fills 12 14 18 5 119 0 77 :=
  @Fills.splitC 12 14 6 12 2 3 39 80 0 0 77 (box_1817.swap12) (box_2080)

private theorem box_2124 : Fills 12 14 36 11 236 0 71 :=
  @Fills.splitC 12 14 18 18 6 5 117 119 0 0 71 (box_2122) (box_2123)

private theorem box_2125 : Fills 24 14 18 10 114 0 154 :=
  @Fills.splitA 12 12 14 18 5 5 114 0 0 77 77 (box_2123) (box_2123)

private theorem box_2126 : Fills 24 14 18 12 111 0 152 :=
  @Fills.splitA 12 12 14 18 6 6 111 0 0 76 76 (box_2122) (box_2122)

private theorem box_2127 : Fills 24 14 36 22 225 0 142 :=
  @Fills.splitC 24 14 18 18 10 12 114 111 0 0 142 (box_2125) (box_2126)

private theorem box_2128 : Fills 48 14 36 44 203 0 284 :=
  @Fills.splitA 24 24 14 36 22 22 203 0 0 142 142 (box_2127) (box_2127)

private theorem box_2129 : Fills 60 14 36 55 192 0 355 :=
  @Fills.splitA 12 48 14 36 11 44 192 0 0 71 284 (box_2124) (box_2128)

private theorem box_2130 : Fills 12 7 6 0 21 0 42 :=
  @Fills.splitA 6 6 7 6 0 0 21 0 0 21 21 (box_1811.swap12) (box_1811.swap12)

private theorem box_2131 : Fills 12 7 12 1 40 1 41 :=
  @Fills.splitC 12 7 6 6 0 1 21 19 0 1 41 (box_2130) (box_1816.swap12)

private theorem box_2132 : Fills 12 14 12 2 81 0 81 :=
  @Fills.splitB 12 7 7 12 1 1 40 41 0 41 40 (box_2131) (box_2131.swap13)

private theorem box_2133 : Fills 24 14 12 5 78 0 160 :=
  @Fills.splitA 12 12 14 12 2 3 78 0 0 81 79 (box_2132) (box_2080)

private theorem box_2134 : Fills 24 14 24 14 150 0 151 :=
  @Fills.splitC 24 14 12 12 7 7 75 75 0 0 151 (box_2116.swap13) (box_2116.swap13)

private theorem box_2135 : Fills 24 14 36 19 228 0 146 :=
  @Fills.splitC 24 14 12 24 5 14 78 150 0 0 146 (box_2133) (box_2134)

private theorem box_2136 : Fills 48 14 36 41 206 0 288 :=
  @Fills.splitA 24 24 14 36 19 22 206 0 0 146 142 (box_2135) (box_2127)

private theorem box_2137 : Fills 60 14 36 52 195 0 359 :=
  @Fills.splitA 12 48 14 36 11 41 195 0 0 71 288 (box_2124) (box_2136)

private theorem box_2138 : Fills 120 14 36 107 140 0 714 :=
  @Fills.splitA 60 60 14 36 55 52 140 0 0 355 359 (box_2129) (box_2137)

private theorem box_2139 : Fills 8 6 11 2 30 0 22 :=
  @Fills.splitC 8 6 5 6 0 2 15 15 0 0 22 (box_1434.swap12.swap13) (box_2072.swap13)

private theorem box_2140 : Fills 14 6 11 2 30 1 40 :=
  @Fills.splitA 6 8 6 11 0 2 30 1 0 18 22 (box_1382.swap12) (box_2139)

private theorem box_2141 : Fills 7 8 11 0 44 0 28 :=
  @Fills.splitC 7 8 5 6 0 0 20 24 0 0 28 (box_2101) (box_1903)

private theorem box_2142 : Fills 7 8 11 1 43 2 25 :=
  @Fills.splitC 7 8 4 7 0 1 16 27 1 1 25 (box_1709.swap12.swap13) (box_1600.swap12.swap13)

private theorem box_2143 : Fills 14 8 11 1 43 2 53 :=
  @Fills.splitA 7 7 8 11 0 1 43 0 2 28 25 (box_2141) (box_2142)

private theorem box_2144 : Fills 14 14 11 3 73 0 93 :=
  @Fills.splitB 14 6 8 11 2 1 30 43 0 40 53 (box_2140) (box_2143)

private theorem box_2145 : Fills 14 14 21 7 137 0 89 :=
  @Fills.splitC 14 14 10 11 4 3 64 73 0 0 89 (box_1942) (box_2144)

private theorem box_2146 : Fills 8 8 10 2 38 1 28 :=
  @Fills.splitC 8 8 4 6 0 2 16 22 1 0 28 (box_1674.swap12) (box_1712.swap12.swap13)

private theorem box_2147 : Fills 8 14 10 3 65 0 51 :=
  @Fills.splitB 8 6 8 10 1 2 27 38 0 23 28 (box_1435.swap12.swap13) (box_2146)

private theorem box_2148 : Fills 15 14 10 5 63 0 97 :=
  @Fills.splitA 7 8 14 10 2 3 63 0 0 46 51 (box_2106) (box_2147)

private theorem box_2149 : Fills 3 7 11 3 36 0 6 :=
  @Fills.splitC 3 7 5 6 0 3 20 16 0 0 6 (box_1254.swap12.swap13) (box_434.swap12)

private theorem box_2150 : Fills 3 7 2 0 8 0 9 :=
  check_sound (decodeTree 8 63 23103572876404899477677468771489057524328817691).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2151 : Fills 3 7 11 0 37 3 9 :=
  @Fills.splitC 3 7 2 9 0 0 8 29 0 3 9 (box_2150) (box_825.swap12)

private theorem box_2152 : Fills 3 14 11 3 73 0 15 :=
  @Fills.splitB 3 7 7 11 3 0 36 37 0 6 9 (box_2149) (box_2151)

private theorem box_2153 : Fills 6 2 11 0 11 0 6 :=
  check_sound (decodeTree 8 63 27444927202571664182826054771366270028558145819682991437215347196574928911218911550684290345032395342775692762326093098490653123608214560960105320436009516).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2154 : Fills 6 2 11 1 10 0 5 :=
  check_sound (decodeTree 8 63 27444927202571664182826054771366270028558145819682991437215347196574928911218911550684290345032395342775692762326093098490653123608214560960105320436009516).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2155 : Fills 12 2 11 1 10 0 11 :=
  @Fills.splitA 6 6 2 11 0 1 10 0 0 6 5 (box_2153) (box_2154)

private theorem box_2156 : Fills 12 6 5 0 15 0 36 :=
  @Fills.splitA 6 6 6 5 0 0 15 0 0 18 18 (box_1381.swap12) (box_1381.swap12)

private theorem box_2157 : Fills 12 12 5 0 30 0 72 :=
  @Fills.splitB 12 6 6 5 0 0 15 15 0 36 36 (box_2156) (box_2156)

private theorem box_2158 : Fills 12 12 1 0 6 0 72 :=
  check_sound (decodeTree 8 63 0).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2159 : Fills 12 12 3 0 17 1 72 :=
  @Fills.splitC 12 12 1 2 0 0 6 11 0 1 72 (box_2158) (box_1305.swap12)

private theorem box_2160 : Fills 12 12 6 0 35 1 72 :=
  @Fills.splitC 12 12 3 3 0 0 18 17 0 1 72 (box_1300.swap12) (box_2159)

private theorem box_2161 : Fills 12 12 11 0 65 1 72 :=
  @Fills.splitC 12 12 5 6 0 0 30 35 0 1 72 (box_2157) (box_2160)

private theorem box_2162 : Fills 12 14 11 1 75 0 83 :=
  @Fills.splitB 12 2 12 11 1 0 10 65 0 11 72 (box_2155) (box_2161)

private theorem box_2163 : Fills 15 14 11 4 72 0 98 :=
  @Fills.splitA 3 12 14 11 3 1 72 0 0 15 83 (box_2152) (box_2162)

private theorem box_2164 : Fills 15 14 21 9 135 0 93 :=
  @Fills.splitC 15 14 10 11 5 4 63 72 0 0 93 (box_2148) (box_2163)

private theorem box_2165 : Fills 29 14 21 16 128 0 182 :=
  @Fills.splitA 14 15 14 21 7 9 128 0 0 89 93 (box_2145) (box_2164)

private theorem box_2166 : Fills 29 14 42 32 256 0 166 :=
  @Fills.splitC 29 14 21 21 16 16 128 128 0 0 166 (box_2165) (box_2165)

private theorem box_2167 : Fills 6 6 9 0 26 1 18 :=
  @Fills.splitC 6 6 4 5 0 0 12 14 0 1 18 (box_1372.swap12.swap13) (box_1162.swap12.swap13)

private theorem box_2168 : Fills 6 14 9 1 60 0 41 :=
  @Fills.splitB 6 6 8 9 0 1 26 34 0 18 23 (box_2167) (box_1840.swap12.swap13)

private theorem box_2169 : Fills 9 6 4 0 10 3 27 :=
  @Fills.splitA 4 5 6 4 0 0 10 0 3 14 13 (box_1527.swap12) (box_1498.swap12)

private theorem box_2170 : Fills 9 6 5 0 15 0 27 :=
  @Fills.splitA 4 5 6 5 0 0 15 0 0 12 15 (box_1349.swap12) (box_1450.swap12)

private theorem box_2171 : Fills 9 6 9 0 25 3 27 :=
  @Fills.splitC 9 6 4 5 0 0 10 15 3 0 27 (box_2169) (box_2170)

private theorem box_2172 : Fills 9 8 3 1 11 0 33 :=
  @Fills.splitA 4 5 8 3 0 1 11 0 0 16 17 (box_1653.swap12) (box_2102.swap13)

private theorem box_2173 : Fills 9 8 6 2 22 0 32 :=
  @Fills.splitA 4 5 8 6 1 1 22 0 0 14 18 (box_1620.swap12.swap13) (box_1164.swap12)

private theorem box_2174 : Fills 9 8 9 3 33 0 31 :=
  @Fills.splitC 9 8 3 6 1 2 11 22 0 0 31 (box_2172) (box_2173)

private theorem box_2175 : Fills 9 14 9 3 58 0 58 :=
  @Fills.splitB 9 6 8 9 0 3 25 33 0 27 31 (box_2171) (box_2174)

private theorem box_2176 : Fills 15 14 9 4 57 0 99 :=
  @Fills.splitA 6 9 14 9 1 3 57 0 0 41 58 (box_2168) (box_2175)

private theorem box_2177 : Fills 15 14 21 6 139 0 97 :=
  @Fills.splitC 15 14 9 12 4 2 57 82 0 0 97 (box_2176) (box_1831.swap12)

private theorem box_2178 : Fills 30 14 21 12 133 0 194 :=
  @Fills.splitA 15 15 14 21 6 6 133 0 0 97 97 (box_2177) (box_2177)

private theorem box_2179 : Fills 3 6 10 0 30 0 9 :=
  @Fills.splitC 3 6 5 5 0 0 15 15 0 0 9 (box_1327.swap12) (box_1327.swap12)

private theorem box_2180 : Fills 3 8 5 0 20 0 12 :=
  check_sound (decodeTree 16 63 286545156998621407544810717478676244173264450056044877072113040862234625749236844173272229232593610700341516662055855386737324671410978376784581022645591770390341398824492786799192886011666499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2181 : Fills 3 8 10 0 40 0 12 :=
  @Fills.splitC 3 8 5 5 0 0 20 20 0 0 12 (box_2180) (box_2180)

private theorem box_2182 : Fills 3 14 10 0 70 0 21 :=
  @Fills.splitB 3 6 8 10 0 0 30 40 0 9 12 (box_2179) (box_2181)

private theorem box_2183 : Fills 3 6 11 0 31 1 9 :=
  @Fills.splitC 3 6 5 6 0 0 13 18 1 0 9 (box_1428.swap12.swap13) (box_1133.swap12.swap13)

private theorem box_2184 : Fills 3 8 11 1 41 0 11 :=
  @Fills.splitC 3 8 5 6 0 1 20 21 0 0 11 (box_2180) (box_1639.swap12)

private theorem box_2185 : Fills 3 14 11 1 72 0 20 :=
  @Fills.splitB 3 6 8 11 0 1 31 41 0 9 11 (box_2183) (box_2184)

private theorem box_2186 : Fills 3 14 21 1 142 0 20 :=
  @Fills.splitC 3 14 10 11 0 1 70 72 0 0 20 (box_2182) (box_2185)

private theorem box_2187 : Fills 9 6 10 0 30 0 27 :=
  @Fills.splitC 9 6 5 5 0 0 15 15 0 0 27 (box_2170) (box_2170)

private theorem box_2188 : Fills 4 8 5 0 20 0 16 :=
  @Fills.splitB 4 4 4 5 0 0 10 10 0 8 8 (box_793.swap12.swap13) (box_793.swap12.swap13)

private theorem box_2189 : Fills 5 4 5 0 10 0 10 :=
  check_sound (decodeTree 8 63 84571211393536930644742467456348976493865214228005940709824253806057607862183664618842803464667086179556833093793245366292).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2190 : Fills 5 8 5 0 20 0 20 :=
  @Fills.splitB 5 4 4 5 0 0 10 10 0 10 10 (box_2189) (box_2189)

private theorem box_2191 : Fills 9 8 5 0 20 0 36 :=
  @Fills.splitA 4 5 8 5 0 0 20 0 0 16 20 (box_2188) (box_2190)

private theorem box_2192 : Fills 9 8 10 0 40 0 36 :=
  @Fills.splitC 9 8 5 5 0 0 20 20 0 0 36 (box_2191) (box_2191)

private theorem box_2193 : Fills 9 14 10 0 70 0 63 :=
  @Fills.splitB 9 6 8 10 0 0 30 40 0 27 36 (box_2187) (box_2192)

private theorem box_2194 : Fills 9 6 5 0 13 3 27 :=
  @Fills.splitA 3 6 6 5 0 0 13 1 2 9 18 (box_1428.swap12.swap13) (box_1425.swap12.swap13)

private theorem box_2195 : Fills 9 6 11 0 31 3 27 :=
  @Fills.splitC 9 6 5 6 0 0 13 18 3 0 27 (box_2194) (box_1482.swap12)

private theorem box_2196 : Fills 6 8 6 2 20 0 22 :=
  @Fills.splitB 6 4 4 6 1 1 10 10 0 11 11 (box_874.swap12.swap13) (box_874.swap12.swap13)

private theorem box_2197 : Fills 9 8 6 3 19 0 33 :=
  @Fills.splitA 3 6 8 6 1 2 19 0 0 11 22 (box_1639.swap12) (box_2196)

private theorem box_2198 : Fills 9 8 11 3 39 0 33 :=
  @Fills.splitC 9 8 5 6 0 3 20 19 0 0 33 (box_2191) (box_2197)

private theorem box_2199 : Fills 9 14 11 3 70 0 60 :=
  @Fills.splitB 9 6 8 11 0 3 31 39 0 27 33 (box_2195) (box_2198)

private theorem box_2200 : Fills 9 14 21 3 140 0 60 :=
  @Fills.splitC 9 14 10 11 0 3 70 70 0 0 60 (box_2193) (box_2199)

private theorem box_2201 : Fills 18 14 9 6 55 0 116 :=
  @Fills.splitA 9 9 14 9 3 3 55 0 0 58 58 (box_2175) (box_2175)

private theorem box_2202 : Fills 18 14 12 7 75 0 115 :=
  @Fills.splitA 6 12 14 12 2 5 75 0 0 39 76 (box_1817.swap12.swap13) (box_2090)

private theorem box_2203 : Fills 18 14 21 13 130 0 109 :=
  @Fills.splitC 18 14 9 12 6 7 55 75 0 0 109 (box_2201) (box_2202)

private theorem box_2204 : Fills 27 14 21 16 127 0 169 :=
  @Fills.splitA 9 18 14 21 3 13 127 0 0 60 109 (box_2200) (box_2203)

private theorem box_2205 : Fills 30 14 21 17 126 0 189 :=
  @Fills.splitA 3 27 14 21 1 16 126 0 0 20 169 (box_2186) (box_2204)

private theorem box_2206 : Fills 30 14 42 29 259 0 177 :=
  @Fills.splitC 30 14 21 21 12 17 133 126 0 0 177 (box_2178) (box_2205)

private theorem box_2207 : Fills 59 14 42 61 227 0 343 :=
  @Fills.splitA 29 30 14 42 32 29 227 0 0 166 177 (box_2166) (box_2206)

private theorem box_2208 : Fills 59 14 84 122 454 0 282 :=
  @Fills.splitC 59 14 42 42 61 61 227 227 0 0 282 (box_2207) (box_2207)

private theorem box_2209 : Fills 5 4 13 1 23 2 9 :=
  @Fills.splitC 5 4 6 7 0 1 12 11 0 2 9 (box_1849.swap12) (box_1695.swap12)

private theorem box_2210 : Fills 5 4 8 0 16 2 9 :=
  check_sound (decodeTree 16 63 328919392775014099689449380715036090636532333415721304443496417317982639804242810110685870000121841668090305611723625437066465559715564219952217093723870043512288471467507624184459606464328726466977622036414532).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2211 : Fills 5 10 8 2 38 0 21 :=
  @Fills.splitB 5 4 6 8 0 2 16 22 0 9 12 (box_2210) (box_1427.swap12)

private theorem box_2212 : Fills 5 10 13 2 63 1 21 :=
  @Fills.splitC 5 10 5 8 0 2 25 38 1 0 21 (box_1924.swap13) (box_2211)

private theorem box_2213 : Fills 5 14 13 3 86 0 30 :=
  @Fills.splitB 5 4 10 13 1 2 23 63 0 9 21 (box_2209) (box_2212)

private theorem box_2214 : Fills 11 6 6 0 18 0 33 :=
  @Fills.splitA 5 6 6 6 0 0 18 0 0 15 18 (box_1381.swap12.swap13) (box_2082)

private theorem box_2215 : Fills 11 6 13 1 36 3 32 :=
  @Fills.splitC 11 6 6 7 0 1 18 18 0 3 32 (box_2214) (box_1365.swap12.swap13)

private theorem box_2216 : Fills 11 8 6 2 22 0 40 :=
  @Fills.splitA 5 6 8 6 1 1 22 0 0 18 22 (box_1164.swap12) (box_1136.swap12.swap13)

private theorem box_2217 : Fills 11 8 7 1 27 1 41 :=
  @Fills.splitA 5 6 8 7 0 1 27 0 1 20 21 (box_2101.swap13) (box_1641.swap12.swap13)

private theorem box_2218 : Fills 11 8 13 3 49 1 39 :=
  @Fills.splitC 11 8 6 7 2 1 22 27 0 1 39 (box_2216) (box_2217)

private theorem box_2219 : Fills 11 14 13 4 85 0 71 :=
  @Fills.splitB 11 6 8 13 1 3 36 49 0 32 39 (box_2215) (box_2218)

private theorem box_2220 : Fills 12 6 6 0 18 0 36 :=
  @Fills.splitA 6 6 6 6 0 0 18 0 0 18 18 (box_2082) (box_2082)

private theorem box_2221 : Fills 12 6 7 0 20 2 36 :=
  @Fills.splitA 6 6 6 7 0 0 20 1 1 18 18 (box_1314.swap12.swap13) (box_1314.swap12.swap13)

private theorem box_2222 : Fills 12 6 13 0 38 2 36 :=
  @Fills.splitC 12 6 6 7 0 0 18 20 0 2 36 (box_2220) (box_2221)

private theorem box_2223 : Fills 12 8 6 0 24 0 48 :=
  @Fills.splitA 6 6 8 6 0 0 24 0 0 24 24 (box_2087) (box_2087)

private theorem box_2224 : Fills 12 8 7 2 25 0 46 :=
  @Fills.splitA 6 6 8 7 1 1 25 0 0 23 23 (box_1315.swap12.swap13) (box_1315.swap12.swap13)

private theorem box_2225 : Fills 12 8 13 2 49 0 46 :=
  @Fills.splitC 12 8 6 7 0 2 24 25 0 0 46 (box_2223) (box_2224)

private theorem box_2226 : Fills 12 14 13 2 87 0 82 :=
  @Fills.splitB 12 6 8 13 0 2 38 49 0 36 46 (box_2222) (box_2225)

private theorem box_2227 : Fills 23 14 13 6 83 0 153 :=
  @Fills.splitA 11 12 14 13 4 2 83 0 0 71 82 (box_2219) (box_2226)

private theorem box_2228 : Fills 28 14 13 9 80 0 183 :=
  @Fills.splitA 5 23 14 13 3 6 80 0 0 30 153 (box_2213) (box_2227)

private theorem box_2229 : Fills 56 14 13 18 71 0 366 :=
  @Fills.splitA 28 28 14 13 9 9 71 0 0 183 183 (box_2228) (box_2228)

private theorem box_2230 : Fills 61 14 13 21 68 0 396 :=
  @Fills.splitA 5 56 14 13 3 18 68 0 0 30 366 (box_2213) (box_2229)

private theorem box_2231 : Fills 3 14 7 0 49 0 21 :=
  @Fills.splitB 3 6 8 7 0 0 21 28 0 9 12 (box_1510.swap12.swap13) (box_1596.swap12.swap13)

private theorem box_2232 : Fills 3 14 14 0 98 0 21 :=
  @Fills.splitC 3 14 7 7 0 0 49 49 0 0 21 (box_2231) (box_2231)

private theorem box_2233 : Fills 3 6 8 0 22 1 9 :=
  check_sound (decodeTree 16 63 571697423657403900348051176551564909651858835101696004782985556173605767910577270032808472250850547487974300842406634048656463804037032719937943286220440590386098139360848865267987319520075844).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2234 : Fills 3 14 8 1 51 0 20 :=
  @Fills.splitB 3 6 8 8 0 1 22 29 0 9 11 (box_2233) (box_1714.swap12)

private theorem box_2235 : Fills 3 14 15 1 100 0 20 :=
  @Fills.splitC 3 14 7 8 0 1 49 51 0 0 20 (box_2231) (box_2234)

private theorem box_2236 : Fills 3 14 29 1 198 0 20 :=
  @Fills.splitC 3 14 14 15 0 1 98 100 0 0 20 (box_2232) (box_2235)

private theorem box_2237 : Fills 3 14 58 2 396 0 19 :=
  @Fills.splitC 3 14 29 29 1 1 198 198 0 0 19 (box_2236) (box_2236)

private theorem box_2238 : Fills 7 7 5 0 14 1 28 :=
  @Fills.splitC 7 7 2 3 0 0 6 8 0 1 28 (box_1881) (box_1880)

private theorem box_2239 : Fills 14 7 5 0 14 2 56 :=
  @Fills.splitA 7 7 7 5 0 0 14 1 1 28 28 (box_2238) (box_2238)

private theorem box_2240 : Fills 7 2 5 1 4 0 6 :=
  check_sound (decodeTree 8 63 994103889386365584559080992021130318141279161789948940462663564672466812139840614426).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2241 : Fills 7 7 5 1 19 0 19 :=
  @Fills.splitB 7 2 5 5 1 0 4 15 0 6 13 (box_2240) (box_1965)

private theorem box_2242 : Fills 14 7 5 2 18 0 38 :=
  @Fills.splitA 7 7 7 5 1 1 18 0 0 19 19 (box_2241) (box_2241)

private theorem box_2243 : Fills 14 14 5 2 32 0 94 :=
  @Fills.splitB 14 7 7 5 0 2 14 18 0 56 38 (box_2239) (box_2242)

private theorem box_2244 : Fills 28 14 5 4 30 0 188 :=
  @Fills.splitA 14 14 14 5 2 2 30 0 0 94 94 (box_2243) (box_2243)

private theorem box_2245 : Fills 2 14 5 1 33 0 11 :=
  check_sound (decodeTree 16 63 2031077377958773068477423718991062697411694822282971341833186314671513939064019728313549975337650530072314163323041919195539391533313099691787762032247005746046843918258007433331).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2246 : Fills 16 14 5 3 31 0 105 :=
  @Fills.splitA 2 14 14 5 1 2 31 0 0 11 94 (box_2245) (box_2243)

private theorem box_2247 : Fills 30 14 5 5 29 0 199 :=
  @Fills.splitA 14 16 14 5 2 3 29 0 0 94 105 (box_2243) (box_2246)

private theorem box_2248 : Fills 58 14 5 9 25 0 387 :=
  @Fills.splitA 28 30 14 5 4 5 25 0 0 188 199 (box_2244) (box_2247)

private theorem box_2249 : Fills 29 14 10 9 59 0 189 :=
  @Fills.splitA 14 15 14 10 4 5 59 0 0 92 97 (box_1942) (box_2148)

private theorem box_2250 : Fills 14 14 22 6 146 0 90 :=
  @Fills.splitC 14 14 11 11 3 3 73 73 0 0 90 (box_2144) (box_2144)

private theorem box_2251 : Fills 15 14 22 8 144 0 94 :=
  @Fills.splitC 15 14 11 11 4 4 72 72 0 0 94 (box_2163) (box_2163)

private theorem box_2252 : Fills 29 14 22 14 138 0 184 :=
  @Fills.splitA 14 15 14 22 6 8 138 0 0 90 94 (box_2250) (box_2251)

private theorem box_2253 : Fills 29 14 43 30 266 0 168 :=
  @Fills.splitC 29 14 21 22 16 14 128 138 0 0 168 (box_2165) (box_2252)

private theorem box_2254 : Fills 29 14 53 39 325 0 159 :=
  @Fills.splitC 29 14 10 43 9 30 59 266 0 0 159 (box_2249) (box_2253)

private theorem box_2255 : Fills 58 14 53 78 286 0 318 :=
  @Fills.splitA 29 29 14 53 39 39 286 0 0 159 159 (box_2254) (box_2254)

private theorem box_2256 : Fills 58 14 58 87 311 0 309 :=
  @Fills.splitC 58 14 5 53 9 78 25 286 0 0 309 (box_2248) (box_2255)

private theorem box_2257 : Fills 61 14 58 89 309 0 328 :=
  @Fills.splitA 3 58 14 58 2 87 309 0 0 19 309 (box_2237) (box_2256)

private theorem box_2258 : Fills 61 14 71 110 377 0 307 :=
  @Fills.splitC 61 14 13 58 21 89 68 309 0 0 307 (box_2230) (box_2257)

private theorem box_2259 : Fills 61 14 84 131 445 0 286 :=
  @Fills.splitC 61 14 13 71 21 110 68 377 0 0 286 (box_2230) (box_2258)

private theorem box_2260 : Fills 120 14 84 253 323 0 568 :=
  @Fills.splitA 59 61 14 84 122 131 323 0 0 282 286 (box_2208) (box_2259)

private theorem box_2261 : Fills 120 14 120 360 463 0 461 :=
  @Fills.splitC 120 14 36 84 107 253 140 323 0 0 461 (box_2138) (box_2260)

private theorem box_2262 : Fills 132 14 120 397 426 0 506 :=
  @Fills.splitA 12 120 14 120 37 360 426 0 0 45 461 (box_2121) (box_2261)

private theorem box_2263 : Fills 139 14 120 417 406 0 534 :=
  @Fills.splitA 7 132 14 120 20 397 406 0 0 28 506 (box_2115) (box_2262)

private theorem box_2264 : Fills 11 7 3 0 9 0 44 :=
  @Fills.splitA 5 6 7 3 0 0 9 0 0 20 24 (box_1254.swap12) (box_2002)

private theorem box_2265 : Fills 11 7 3 0 12 0 33 :=
  @Fills.splitA 5 6 7 3 0 0 12 0 0 15 18 (box_1985) (box_2006)

private theorem box_2266 : Fills 11 14 3 0 21 0 77 :=
  @Fills.splitB 11 7 7 3 0 0 9 12 0 44 33 (box_2264) (box_2265)

private theorem box_2267 : Fills 12 6 3 0 9 1 34 :=
  @Fills.splitA 6 6 6 3 0 0 9 0 1 18 16 (box_1133.swap12) (box_1126.swap12.swap13)

private theorem box_2268 : Fills 6 8 3 0 12 0 24 :=
  check_sound (decodeTree 16 63 22702446266362166008162378283386741973820250454979127944280073356554542887677415671575776444470443707069986730111485919981224330296654203576252380982043416834864856814830934464294328992798553887843504790090722567997120579).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2269 : Fills 12 8 3 1 11 0 45 :=
  @Fills.splitA 6 6 8 3 0 1 11 0 0 24 21 (box_2268) (box_1639.swap12.swap13)

private theorem box_2270 : Fills 12 14 3 1 20 0 79 :=
  @Fills.splitB 12 6 8 3 0 1 9 11 0 34 45 (box_2267) (box_2269)

private theorem box_2271 : Fills 23 14 3 1 20 0 156 :=
  @Fills.splitA 11 12 14 3 0 1 20 0 0 77 79 (box_2266) (box_2270)

private theorem box_2272 : Fills 3 6 9 0 27 0 9 :=
  @Fills.splitC 3 6 4 5 0 0 12 15 0 0 9 (box_723.swap12.swap13) (box_1327.swap12)

private theorem box_2273 : Fills 3 8 9 0 36 0 12 :=
  @Fills.splitC 3 8 4 5 0 0 16 20 0 0 12 (box_1653.swap12.swap13) (box_2180)

private theorem box_2274 : Fills 3 14 9 0 63 0 21 :=
  @Fills.splitB 3 6 8 9 0 0 27 36 0 9 12 (box_2272) (box_2273)

private theorem box_2275 : Fills 3 6 10 0 28 1 9 :=
  check_sound (decodeTree 16 63 22702446266365938363866957067058649166819176142484204736695135812803533962935750262866577260450858386338812044467014198276088397717388053434343430860300321147538455181518039010667504707865208253237998031636505922051887188).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2276 : Fills 3 8 10 1 37 0 11 :=
  @Fills.splitC 3 8 5 5 0 1 20 17 0 0 11 (box_2180) (box_2102)

private theorem box_2277 : Fills 3 14 10 1 65 0 20 :=
  @Fills.splitB 3 6 8 10 0 1 28 37 0 9 11 (box_2275) (box_2276)

private theorem box_2278 : Fills 3 14 19 1 128 0 20 :=
  @Fills.splitC 3 14 9 10 0 1 63 65 0 0 20 (box_2274) (box_2277)

private theorem box_2279 : Fills 6 6 10 0 29 1 18 :=
  @Fills.splitC 6 6 5 5 0 0 14 15 1 0 18 (box_1162.swap12.swap13) (box_1381.swap12)

private theorem box_2280 : Fills 6 8 10 1 38 0 23 :=
  @Fills.splitC 6 8 5 5 0 1 20 18 0 0 23 (box_1850.swap12.swap13) (box_1164.swap12.swap13)

private theorem box_2281 : Fills 6 14 10 1 67 0 41 :=
  @Fills.splitB 6 6 8 10 0 1 29 38 0 18 23 (box_2279) (box_2280)

private theorem box_2282 : Fills 6 14 19 2 127 0 40 :=
  @Fills.splitC 6 14 9 10 1 1 60 67 0 0 40 (box_2168) (box_2281)

private theorem box_2283 : Fills 7 6 9 0 27 0 21 :=
  @Fills.splitC 7 6 4 5 0 0 12 15 0 0 21 (box_1310.swap12) (box_1421.swap12.swap13)

private theorem box_2284 : Fills 14 6 9 0 27 3 40 :=
  @Fills.splitA 7 7 6 9 0 0 27 3 0 19 21 (box_1484.swap12.swap13) (box_2283)

private theorem box_2285 : Fills 7 8 9 0 36 0 28 :=
  @Fills.splitC 7 8 4 5 0 0 16 20 0 0 28 (box_1602.swap12) (box_2101)

private theorem box_2286 : Fills 14 8 9 3 33 0 51 :=
  @Fills.splitA 7 7 8 9 3 0 33 0 0 23 28 (box_1945) (box_2285)

private theorem box_2287 : Fills 14 14 9 3 60 0 91 :=
  @Fills.splitB 14 6 8 9 0 3 27 33 0 40 51 (box_2284) (box_2286)

private theorem box_2288 : Fills 6 7 10 1 32 1 20 :=
  @Fills.splitC 6 7 4 6 0 1 14 18 0 1 20 (box_1257.swap12) (box_898.swap12.swap13)

private theorem box_2289 : Fills 14 7 10 4 29 4 43 :=
  @Fills.splitA 6 8 7 10 1 3 29 1 3 20 23 (box_2288) (box_1259.swap12.swap13)

private theorem box_2290 : Fills 14 14 10 8 58 0 86 :=
  @Fills.splitB 14 7 7 10 4 4 29 29 0 43 43 (box_2289) (box_2289)

private theorem box_2291 : Fills 14 14 19 11 118 0 83 :=
  @Fills.splitC 14 14 9 10 3 8 60 58 0 0 83 (box_2287) (box_2290)

private theorem box_2292 : Fills 20 14 19 13 116 0 123 :=
  @Fills.splitA 6 14 14 19 2 11 116 0 0 40 83 (box_2282) (box_2291)

private theorem box_2293 : Fills 23 14 19 14 115 0 143 :=
  @Fills.splitA 3 20 14 19 1 13 115 0 0 20 123 (box_2278) (box_2292)

private theorem box_2294 : Fills 23 14 38 28 230 0 129 :=
  @Fills.splitC 23 14 19 19 14 14 115 115 0 0 129 (box_2293) (box_2293)

private theorem box_2295 : Fills 23 14 57 42 345 0 115 :=
  @Fills.splitC 23 14 19 38 14 28 115 230 0 0 115 (box_2293) (box_2294)

private theorem box_2296 : Fills 23 14 60 43 365 0 114 :=
  @Fills.splitC 23 14 3 57 1 42 20 345 0 0 114 (box_2271) (box_2295)

private theorem box_2297 : Fills 23 14 63 44 385 0 113 :=
  @Fills.splitC 23 14 3 60 1 43 20 365 0 0 113 (box_2271) (box_2296)

private theorem box_2298 : Fills 23 14 15 12 90 0 144 :=
  @Fills.splitA 11 12 14 15 4 8 90 0 0 72 72 (box_2163.swap13) (box_1860.swap12.swap13)

private theorem box_2299 : Fills 23 14 30 24 180 0 132 :=
  @Fills.splitC 23 14 15 15 12 12 90 90 0 0 132 (box_2298) (box_2298)

private theorem box_2300 : Fills 5 3 4 0 4 0 10 :=
  check_sound (decodeTree 8 63 55185290375074560723261332368235854995847542938681330891391016517650).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2301 : Fills 5 7 4 0 12 0 20 :=
  @Fills.splitB 5 3 4 4 0 0 4 8 0 10 10 (box_2300) (box_793.swap12)

private theorem box_2302 : Fills 11 7 4 0 12 0 44 :=
  @Fills.splitA 5 6 7 4 0 0 12 0 0 20 24 (box_2301) (box_2038)

private theorem box_2303 : Fills 11 7 4 0 16 0 33 :=
  @Fills.splitA 5 6 7 4 0 0 16 0 0 15 18 (box_794.swap12) (box_2042)

private theorem box_2304 : Fills 11 14 4 0 28 0 77 :=
  @Fills.splitB 11 7 7 4 0 0 12 16 0 44 33 (box_2302) (box_2303)

private theorem box_2305 : Fills 23 14 4 1 27 0 157 :=
  @Fills.splitA 11 12 14 4 0 1 27 0 0 77 80 (box_2304) (box_2067.swap13)

private theorem box_2306 : Fills 11 7 5 2 14 2 35 :=
  @Fills.splitA 3 8 7 5 1 1 14 1 1 8 27 (box_356.swap12) (box_1175.swap12.swap13)

private theorem box_2307 : Fills 11 7 8 1 27 1 36 :=
  @Fills.splitA 5 6 7 8 1 0 27 1 0 15 21 (box_1175.swap12) (box_1896)

private theorem box_2308 : Fills 11 7 13 3 41 3 34 :=
  @Fills.splitC 11 7 5 8 2 1 14 27 2 1 34 (box_2306) (box_2307)

private theorem box_2309 : Fills 11 14 13 6 82 0 68 :=
  @Fills.splitB 11 7 7 13 3 3 41 41 0 34 34 (box_2308) (box_2308)

private theorem box_2310 : Fills 12 6 7 3 17 0 33 :=
  @Fills.splitA 4 8 6 7 1 2 17 0 0 11 22 (box_1345.swap12.swap13) (box_1537.swap12)

private theorem box_2311 : Fills 12 6 13 3 35 0 33 :=
  @Fills.splitC 12 6 6 7 0 3 18 17 0 0 33 (box_2220) (box_2310)

private theorem box_2312 : Fills 8 8 6 0 22 2 32 :=
  @Fills.splitB 8 4 4 6 0 0 11 11 2 16 16 (box_865.swap12.swap13) (box_865.swap12.swap13)

private theorem box_2313 : Fills 12 8 6 0 22 3 48 :=
  @Fills.splitA 4 8 8 6 0 0 22 1 2 16 32 (box_1640.swap12) (box_2312)

private theorem box_2314 : Fills 12 8 7 0 28 0 48 :=
  @Fills.splitA 6 6 8 7 0 0 28 0 0 24 24 (box_1903.swap13) (box_1903.swap13)

private theorem box_2315 : Fills 12 8 13 0 50 3 48 :=
  @Fills.splitC 12 8 6 7 0 0 22 28 3 0 48 (box_2313) (box_2314)

private theorem box_2316 : Fills 12 14 13 3 85 0 81 :=
  @Fills.splitB 12 6 8 13 3 0 35 50 0 33 48 (box_2311) (box_2315)

private theorem box_2317 : Fills 23 14 13 9 79 0 149 :=
  @Fills.splitA 11 12 14 13 6 3 79 0 0 68 81 (box_2309) (box_2316)

private theorem box_2318 : Fills 23 14 26 18 158 0 140 :=
  @Fills.splitC 23 14 13 13 9 9 79 79 0 0 140 (box_2317) (box_2317)

private theorem box_2319 : Fills 23 14 30 19 185 0 139 :=
  @Fills.splitC 23 14 4 26 1 18 27 158 0 0 139 (box_2305) (box_2318)

private theorem box_2320 : Fills 46 14 30 43 161 0 271 :=
  @Fills.splitA 23 23 14 30 24 19 161 0 0 132 139 (box_2299) (box_2319)

private theorem box_2321 : Fills 10 6 2 0 5 1 32 :=
  check_sound (decodeTree 16 63 204649348726870976522476586972055813016911079679973872312817575359384555639790422787055581733364599565496217954817506472945660245462778152667269955650).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2322 : Fills 5 8 2 0 8 0 20 :=
  check_sound (decodeTree 16 63 45649277178868084060231383145270689617542951880324684487170733089835628551004963682977124617809566282948613973854794855532852505362499).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2323 : Fills 5 8 2 1 7 0 16 :=
  check_sound (decodeTree 16 63 45649277178868235359009926516347560403561770372840460686526216505560778718255775933131062168995874254978081259248932571922926687240259).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2324 : Fills 10 8 2 1 7 0 36 :=
  @Fills.splitA 5 5 8 2 0 1 7 0 0 20 16 (box_2322) (box_2323)

private theorem box_2325 : Fills 10 14 2 1 12 0 68 :=
  @Fills.splitB 10 6 8 2 0 1 5 7 0 32 36 (box_2321) (box_2324)

private theorem box_2326 : Fills 10 2 6 0 6 0 10 :=
  check_sound (decodeTree 8 63 399376254100522261910680234206901870150218273125261016146110673018304032782403062542168695059273256966616905797747105486659624903188788026429482).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2327 : Fills 10 2 6 1 5 0 9 :=
  check_sound (decodeTree 8 63 399376254100522261910680234206901870150218273125261016146110673018304032782403062542168695059273256966616905797747105486659624903188788026429482).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2328 : Fills 10 2 12 1 11 0 9 :=
  @Fills.splitC 10 2 6 6 0 1 6 5 0 0 9 (box_2326) (box_2327)

private theorem box_2329 : Fills 5 12 12 0 72 1 29 :=
  @Fills.splitA 2 3 12 12 0 0 72 0 1 12 17 (box_1302.swap12.swap13) (box_2159.swap13)

private theorem box_2330 : Fills 10 12 12 0 72 1 59 :=
  @Fills.splitA 5 5 12 12 0 0 72 0 1 30 29 (box_2157.swap13) (box_2329)

private theorem box_2331 : Fills 10 14 12 1 83 0 68 :=
  @Fills.splitB 10 2 12 12 1 0 11 72 0 9 59 (box_2328) (box_2330)

private theorem box_2332 : Fills 10 14 14 2 95 0 67 :=
  @Fills.splitC 10 14 2 12 1 1 12 83 0 0 67 (box_2325) (box_2331)

private theorem box_2333 : Fills 10 14 16 3 107 0 66 :=
  @Fills.splitC 10 14 2 14 1 2 12 95 0 0 66 (box_2325) (box_2332)

private theorem box_2334 : Fills 6 6 8 1 23 2 15 :=
  @Fills.splitC 6 6 3 5 0 1 9 14 1 1 15 (box_1126.swap12.swap13) (box_1104.swap12)

private theorem box_2335 : Fills 12 6 8 1 23 2 33 :=
  @Fills.splitA 6 6 6 8 0 1 23 0 2 18 15 (box_2071) (box_2334)

private theorem box_2336 : Fills 12 8 8 2 29 1 45 :=
  @Fills.splitA 6 6 8 8 1 1 29 0 1 23 22 (box_1746.swap12) (box_1137.swap12.swap13)

private theorem box_2337 : Fills 12 14 8 3 52 0 78 :=
  @Fills.splitB 12 6 8 8 1 2 23 29 0 33 45 (box_2335) (box_2336)

private theorem box_2338 : Fills 12 14 16 6 104 0 75 :=
  @Fills.splitC 12 14 8 8 3 3 52 52 0 0 75 (box_2337) (box_2337)

private theorem box_2339 : Fills 22 14 16 9 101 0 141 :=
  @Fills.splitA 10 12 14 16 3 6 101 0 0 66 75 (box_2333) (box_2338)

private theorem box_2340 : Fills 3 6 8 0 24 0 9 :=
  check_sound (decodeTree 16 63 45294536390515025597317734188351885673649690612654952670348405435137300802631242008897990117913926697676205931204053250026243435453925683870520300696504851518570282621388664745317919051856448345092135825089037947622178884).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2341 : Fills 3 14 8 0 56 0 21 :=
  @Fills.splitB 3 6 8 8 0 0 24 32 0 9 12 (box_2340) (box_1654.swap12.swap13)

private theorem box_2342 : Fills 3 6 9 0 25 1 9 :=
  check_sound (decodeTree 16 63 80655291392751629913487068773245344625945478407246741656049720648992483386535036028656183974486489725346459225601642367124414071061084838302869096548446377460733072927843591198585910213137023879503802376260).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2343 : Fills 3 14 9 1 58 0 20 :=
  @Fills.splitB 3 6 8 9 0 1 25 33 0 9 11 (box_2342) (box_2172.swap13)

private theorem box_2344 : Fills 3 14 17 1 114 0 20 :=
  @Fills.splitC 3 14 8 9 0 1 56 58 0 0 20 (box_2341) (box_2343)

private theorem box_2345 : Fills 6 14 8 1 53 0 41 :=
  @Fills.splitB 6 6 8 8 0 1 23 30 0 18 23 (box_1546.swap12) (box_1746.swap12)

private theorem box_2346 : Fills 6 14 17 2 113 0 40 :=
  @Fills.splitC 6 14 8 9 1 1 53 60 0 0 40 (box_2345) (box_2168)

private theorem box_2347 : Fills 7 7 4 2 12 0 20 :=
  check_sound (decodeTree 16 63 45294536469169371877432709243841990778594351370739412554166760530950502135390786852445890731587676322031782484020567062249986201653751523887858608441186660740604482975920504922746849675171369051645453730475444309628563763).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2348 : Fills 7 7 8 4 23 1 18 :=
  @Fills.splitC 7 7 4 4 2 2 12 11 0 1 18 (box_2347) (box_846.swap12)

private theorem box_2349 : Fills 13 7 8 4 23 3 38 :=
  @Fills.splitA 6 7 7 8 0 4 23 2 1 20 18 (box_866.swap12) (box_2348)

private theorem box_2350 : Fills 10 2 4 2 2 0 8 :=
  check_sound (decodeTree 8 63 17908650609655490858089820512894249865026395105146911487213079791659476172137318078388484024543297642).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2351 : Fills 10 7 4 2 11 0 33 :=
  @Fills.splitB 10 2 5 4 2 0 2 9 0 8 25 (box_2350) (box_1243.swap12)

private theorem box_2352 : Fills 13 7 4 3 10 0 42 :=
  @Fills.splitA 3 10 7 4 1 2 10 0 0 9 33 (box_516.swap12) (box_2351)

private theorem box_2353 : Fills 7 3 4 0 4 4 11 :=
  check_sound (decodeTree 8 63 140360048288135619819640944750008345473458825199846185548033513379687339908138535221518413198078402586).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2354 : Fills 7 4 4 0 8 4 10 :=
  check_sound (decodeTree 8 63 3129370197260462394208544376155973231645380766837124258991677389666577643165033815197011610284854367842387117648222969714148227689714581586461722).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2355 : Fills 7 7 4 0 12 4 21 :=
  @Fills.splitB 7 3 4 4 0 0 4 8 4 11 10 (box_2353) (box_2354)

private theorem box_2356 : Fills 13 7 4 0 12 4 45 :=
  @Fills.splitA 6 7 7 4 0 0 12 0 4 24 21 (box_2038) (box_2355)

private theorem box_2357 : Fills 13 7 8 3 22 4 42 :=
  @Fills.splitC 13 7 4 4 3 0 10 12 0 4 42 (box_2352) (box_2356)

private theorem box_2358 : Fills 13 14 8 7 45 0 80 :=
  @Fills.splitB 13 7 7 8 4 3 23 22 0 38 42 (box_2349) (box_2357)

private theorem box_2359 : Fills 13 14 17 10 105 0 77 :=
  @Fills.splitC 13 14 8 9 7 3 45 60 0 0 77 (box_2358) (box_1947)

private theorem box_2360 : Fills 19 14 17 12 103 0 117 :=
  @Fills.splitA 6 13 14 17 2 10 103 0 0 40 77 (box_2346) (box_2359)

private theorem box_2361 : Fills 22 14 17 13 102 0 137 :=
  @Fills.splitA 3 19 14 17 1 12 102 0 0 20 117 (box_2344) (box_2360)

private theorem box_2362 : Fills 22 14 33 22 203 0 128 :=
  @Fills.splitC 22 14 16 17 9 13 101 102 0 0 128 (box_2339) (box_2361)

private theorem box_2363 : Fills 24 14 18 14 108 0 150 :=
  @Fills.splitA 12 12 14 18 7 7 108 0 0 75 75 (box_2202.swap13) (box_2202.swap13)

private theorem box_2364 : Fills 24 14 33 23 202 0 141 :=
  @Fills.splitC 24 14 15 18 9 14 94 108 0 0 141 (box_1844.swap12.swap13) (box_2363)

private theorem box_2365 : Fills 46 14 33 45 180 0 269 :=
  @Fills.splitA 22 24 14 33 22 23 180 0 0 128 141 (box_2362) (box_2364)

private theorem box_2366 : Fills 46 14 63 88 341 0 226 :=
  @Fills.splitC 46 14 30 33 43 45 161 180 0 0 226 (box_2320) (box_2365)

private theorem box_2367 : Fills 69 14 63 132 297 0 339 :=
  @Fills.splitA 23 46 14 63 44 88 297 0 0 113 226 (box_2297) (box_2366)

private theorem box_2368 : Fills 8 7 8 0 28 0 28 :=
  @Fills.splitC 8 7 4 4 0 0 14 14 0 0 28 (box_1216.swap12) (box_1216.swap12)

private theorem box_2369 : Fills 8 14 8 0 56 0 56 :=
  @Fills.splitB 8 7 7 8 0 0 28 28 0 28 28 (box_2368) (box_2368)

private theorem box_2370 : Fills 8 14 8 2 54 0 51 :=
  @Fills.splitB 8 6 8 8 2 0 22 32 0 21 30 (box_1519.swap12.swap13) (box_1671.swap12.swap13)

private theorem box_2371 : Fills 16 14 8 2 54 0 107 :=
  @Fills.splitA 8 8 14 8 0 2 54 0 0 56 51 (box_2369) (box_2370)

private theorem box_2372 : Fills 8 14 8 4 49 0 49 :=
  @Fills.splitB 8 7 7 8 2 2 24 25 0 25 24 (box_1318.swap12) (box_1318.swap12.swap13)

private theorem box_2373 : Fills 16 14 8 6 47 0 103 :=
  @Fills.splitA 8 8 14 8 2 4 47 0 0 54 49 (box_2370.swap13) (box_2372)

private theorem box_2374 : Fills 16 14 16 8 101 0 101 :=
  @Fills.splitC 16 14 8 8 2 6 54 47 0 0 101 (box_2371) (box_2373)

private theorem box_2375 : Fills 16 14 32 16 202 0 93 :=
  @Fills.splitC 16 14 16 16 8 8 101 101 0 0 93 (box_2374) (box_2374)

private theorem box_2376 : Fills 8 4 4 0 8 1 15 :=
  check_sound (decodeTree 16 63 328919392775014099689449380715036090634603591687243488148176736939962432424002134590554882494084392720464451015175927001408666301688217522669372270748319343603253168241306829334789994046838975389436091065434178).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2377 : Fills 8 4 8 0 16 2 15 :=
  @Fills.splitC 8 4 4 4 0 0 8 8 1 1 15 (box_2376) (box_2376)

private theorem box_2378 : Fills 8 8 8 0 31 2 31 :=
  @Fills.splitB 8 4 4 8 0 0 16 15 2 15 16 (box_2377) (box_2377.swap13)

private theorem box_2379 : Fills 8 14 8 2 53 0 52 :=
  @Fills.splitB 8 6 8 8 2 0 22 31 0 21 31 (box_1519.swap12.swap13) (box_2378)

private theorem box_2380 : Fills 8 14 16 4 106 0 50 :=
  @Fills.splitC 8 14 8 8 2 2 53 53 0 0 50 (box_2379) (box_2379)

private theorem box_2381 : Fills 18 14 16 7 103 0 116 :=
  @Fills.splitA 8 10 14 16 4 3 103 0 0 50 66 (box_2380) (box_2333)

private theorem box_2382 : Fills 9 6 8 0 22 3 27 :=
  @Fills.splitA 3 6 6 8 0 0 22 1 2 9 18 (box_2233) (box_1395.swap12.swap13)

private theorem box_2383 : Fills 9 14 8 3 49 0 60 :=
  @Fills.splitB 9 6 8 8 0 3 22 27 0 27 33 (box_2382) (box_1715.swap12)

private theorem box_2384 : Fills 9 6 8 0 24 0 27 :=
  @Fills.splitA 4 5 6 8 0 0 24 0 0 12 15 (box_1517.swap12.swap13) (box_1434.swap12)

private theorem box_2385 : Fills 5 8 8 0 32 0 20 :=
  @Fills.splitC 5 8 4 4 0 0 16 16 0 0 20 (box_2188.swap13) (box_2188.swap13)

private theorem box_2386 : Fills 9 8 8 0 32 0 36 :=
  @Fills.splitA 4 5 8 8 0 0 32 0 0 16 20 (box_1645.swap12.swap13) (box_2385)

private theorem box_2387 : Fills 9 14 8 0 56 0 63 :=
  @Fills.splitB 9 6 8 8 0 0 24 32 0 27 36 (box_2384) (box_2386)

private theorem box_2388 : Fills 9 14 16 3 105 0 60 :=
  @Fills.splitC 9 14 8 8 3 0 49 56 0 0 60 (box_2383) (box_2387)

private theorem box_2389 : Fills 9 14 8 2 54 0 58 :=
  @Fills.splitB 9 7 7 8 1 1 27 27 0 29 29 (box_1217.swap12.swap13) (box_1217.swap12.swap13)

private theorem box_2390 : Fills 9 14 16 7 101 0 53 :=
  @Fills.splitC 9 14 8 8 5 2 47 54 0 0 53 (box_1123.swap12) (box_2389)

private theorem box_2391 : Fills 18 14 16 10 98 0 113 :=
  @Fills.splitA 9 9 14 16 3 7 98 0 0 60 53 (box_2388) (box_2390)

private theorem box_2392 : Fills 18 14 32 17 201 0 106 :=
  @Fills.splitC 18 14 16 16 7 10 103 98 0 0 106 (box_2381) (box_2391)

private theorem box_2393 : Fills 34 14 32 33 185 0 199 :=
  @Fills.splitA 16 18 14 32 16 17 185 0 0 93 106 (box_2375) (box_2392)

private theorem box_2394 : Fills 34 14 64 66 370 0 166 :=
  @Fills.splitC 34 14 32 32 33 33 185 185 0 0 166 (box_2393) (box_2393)

private theorem box_2395 : Fills 2 6 7 0 21 0 6 :=
  check_sound (decodeTree 16 63 31517223013187140040500985660509312316991626367118448019531812841633093363208244).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2396 : Fills 2 8 7 0 28 0 8 :=
  check_sound (decodeTree 16 63 286544886048774120080496092420249980239329656107221902140887576953888264878309386064954378274664098743508537681132206296685253731128408436651904928886821323272855216741283915940724861900742723).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2397 : Fills 2 14 7 0 49 0 14 :=
  @Fills.splitB 2 6 8 7 0 0 21 28 0 6 8 (box_2395) (box_2396)

private theorem box_2398 : Fills 2 14 8 0 56 0 14 :=
  @Fills.splitB 2 7 7 8 0 0 28 28 0 7 7 (box_1173.swap12) (box_1173.swap12)

private theorem box_2399 : Fills 2 14 15 0 105 0 14 :=
  @Fills.splitC 2 14 7 8 0 0 49 56 0 0 14 (box_2397) (box_2398)

private theorem box_2400 : Fills 2 6 8 0 21 1 6 :=
  check_sound (decodeTree 16 63 2497051666887102683110182526204120650622941612108733769235399519544272082101576330941977108482825328039923780).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2401 : Fills 2 8 8 1 28 0 7 :=
  check_sound (decodeTree 32 63 277282781047954989735899299148703630113297366236217998434662129442817984467828483182268161805067436735629359821548785373411166154743417572885382534596929898168935002116499460740413567986505742996925857015034779365486857453073415445384048205139048236859701323280508330361487492).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2402 : Fills 2 14 8 1 49 0 13 :=
  @Fills.splitB 2 6 8 8 0 1 21 28 0 6 7 (box_2400) (box_2401)

private theorem box_2403 : Fills 2 14 16 1 105 0 13 :=
  @Fills.splitC 2 14 8 8 0 1 56 49 0 0 13 (box_2398) (box_2402)

private theorem box_2404 : Fills 2 14 31 1 210 0 13 :=
  @Fills.splitC 2 14 15 16 0 1 105 105 0 0 13 (box_2399) (box_2403)

private theorem box_2405 : Fills 2 14 14 0 98 0 14 :=
  @Fills.splitC 2 14 7 7 0 0 49 49 0 0 14 (box_2397) (box_2397)

private theorem box_2406 : Fills 2 14 15 1 98 0 13 :=
  @Fills.splitC 2 14 7 8 0 1 49 49 0 0 13 (box_2397) (box_2402)

private theorem box_2407 : Fills 2 14 29 1 196 0 13 :=
  @Fills.splitC 2 14 14 15 0 1 98 98 0 0 13 (box_2405) (box_2406)

private theorem box_2408 : Fills 7 4 13 1 23 3 13 :=
  @Fills.splitC 7 4 6 7 0 1 12 11 0 3 13 (box_1902) (box_1765.swap12.swap13)

private theorem box_2409 : Fills 7 4 4 3 3 2 11 :=
  check_sound (decodeTree 8 63 5811518450698139429953611790095742613994434485455894072959529984556271444880761263577535286377091154141769947436410907368752992113242).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2410 : Fills 7 4 7 3 9 2 11 :=
  @Fills.splitC 7 4 3 4 0 3 6 3 0 2 11 (box_1595.swap12) (box_2409)

private theorem box_2411 : Fills 7 4 13 3 21 2 11 :=
  @Fills.splitC 7 4 6 7 0 3 12 9 0 2 11 (box_1902) (box_2410)

private theorem box_2412 : Fills 14 4 13 4 20 5 24 :=
  @Fills.splitA 7 7 4 13 1 3 20 3 2 13 11 (box_2408) (box_2411)

private theorem box_2413 : Fills 6 10 6 1 28 1 27 :=
  @Fills.splitB 6 4 6 6 1 0 11 17 1 10 17 (box_874.swap12) (box_1486.swap12)

private theorem box_2414 : Fills 6 10 2 0 9 1 28 :=
  check_sound (decodeTree 16 63 16213991859370889242995451376739766741689325294082304392072733364992865630485364902096247770266009395451951579924651942404777567843837209220947779909954778703654153318671334391875).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2415 : Fills 6 10 7 0 34 2 28 :=
  @Fills.splitC 6 10 2 5 0 0 9 25 1 1 28 (box_2414) (box_1955)

private theorem box_2416 : Fills 6 10 13 1 62 3 27 :=
  @Fills.splitC 6 10 6 7 1 0 28 34 1 2 27 (box_2413) (box_2415)

private theorem box_2417 : Fills 3 5 5 1 8 1 7 :=
  check_sound (decodeTree 8 63 408030050695571818610362559328151671172562650582463298508308).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2418 : Fills 8 5 5 1 8 2 22 :=
  @Fills.splitA 3 5 5 5 1 0 8 1 1 7 15 (box_2417) (box_226.swap12.swap13)

private theorem box_2419 : Fills 3 5 5 1 13 1 4 :=
  check_sound (decodeTree 8 63 6292450694499691917641907699634573325767805341937833712148).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2420 : Fills 8 5 5 1 13 2 14 :=
  @Fills.splitA 3 5 5 5 1 0 13 1 1 4 10 (box_2419) (box_985.swap12)

private theorem box_2421 : Fills 8 10 5 2 21 1 36 :=
  @Fills.splitB 8 5 5 5 1 1 8 13 1 22 14 (box_2418) (box_2420)

private theorem box_2422 : Fills 4 5 8 0 20 0 10 :=
  check_sound (decodeTree 16 63 15836206491385934381407100037197203651081058634658610555754933318559536442858089617195532107451199685518159527579615915763272543404849972441628924565225799437740187716).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2423 : Fills 4 5 8 1 19 1 8 :=
  check_sound (decodeTree 16 63 22696930614427751916912302071636660859776889430507262863595736590857411437728836784420051413013548919452959921784937921845807403891978923241054843336560352885486785849045300916620194470911071143920015119243957446205833250).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2424 : Fills 8 5 8 1 19 1 18 :=
  @Fills.splitA 4 4 5 8 0 1 19 0 1 10 8 (box_2422) (box_2423)

private theorem box_2425 : Fills 8 10 8 2 38 0 36 :=
  @Fills.splitB 8 5 5 8 1 1 19 19 0 18 18 (box_2424) (box_2424)

private theorem box_2426 : Fills 8 10 13 4 59 1 34 :=
  @Fills.splitC 8 10 5 8 2 2 21 38 1 0 34 (box_2421) (box_2425)

private theorem box_2427 : Fills 14 10 13 5 58 4 61 :=
  @Fills.splitA 6 8 10 13 1 4 58 3 1 27 34 (box_2416) (box_2426)

private theorem box_2428 : Fills 14 14 13 9 78 0 85 :=
  @Fills.splitB 14 4 10 13 4 5 20 58 0 24 61 (box_2412) (box_2427)

private theorem box_2429 : Fills 14 14 27 16 167 0 78 :=
  @Fills.splitC 14 14 13 14 9 7 78 89 0 0 78 (box_2428) (box_2054)

private theorem box_2430 : Fills 7 14 6 0 42 0 49 :=
  @Fills.splitB 7 6 8 6 0 0 18 24 0 21 28 (box_1900) (box_1903)

private theorem box_2431 : Fills 15 14 6 1 41 0 102 :=
  @Fills.splitA 7 8 14 6 0 1 41 0 0 49 53 (box_2430) (box_2345.swap13)

private theorem box_2432 : Fills 15 14 15 5 98 0 98 :=
  @Fills.splitC 15 14 6 9 1 4 41 57 0 0 98 (box_2431) (box_2176)

private theorem box_2433 : Fills 15 14 27 12 171 0 91 :=
  @Fills.splitC 15 14 12 15 7 5 73 98 0 0 91 (box_1843.swap12) (box_2432)

private theorem box_2434 : Fills 29 14 27 28 155 0 169 :=
  @Fills.splitA 14 15 14 27 16 12 155 0 0 78 91 (box_2429) (box_2433)

private theorem box_2435 : Fills 29 14 29 29 168 0 168 :=
  @Fills.splitC 29 14 2 27 1 28 13 155 0 0 168 (box_2407.swap13) (box_2434)

private theorem box_2436 : Fills 31 14 29 30 167 0 181 :=
  @Fills.splitA 2 29 14 29 1 29 167 0 0 13 168 (box_2407) (box_2435)

private theorem box_2437 : Fills 31 14 31 31 180 0 180 :=
  @Fills.splitC 31 14 2 29 1 30 13 167 0 0 180 (box_2404.swap13) (box_2436)

private theorem box_2438 : Fills 33 14 31 32 179 0 193 :=
  @Fills.splitA 2 31 14 31 1 31 179 0 0 13 180 (box_2404) (box_2437)

private theorem box_2439 : Fills 35 14 31 33 178 0 206 :=
  @Fills.splitA 2 33 14 31 1 32 178 0 0 13 193 (box_2404) (box_2438)

private theorem box_2440 : Fills 11 7 2 2 2 2 41 :=
  check_sound (decodeTree 32 63 258231841107422150330706220438671284907935195164532741280476577342436806799473475340790093619463297584489716366689620453505017905382377332318761239279865644218562398501746928102849466031455298689465981733340076968465546643101820584780564482513544383827110743689430178).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2441 : Fills 5 7 2 1 5 1 13 :=
  check_sound (decodeTree 8 63 992232674762640427856051757099693306758051730939886337905110079683465848293392217115).1 _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2442 : Fills 11 7 2 2 4 2 30 :=
  @Fills.splitA 5 6 7 2 1 1 4 1 1 13 17 (box_2441) (box_976.swap12)

private theorem box_2443 : Fills 11 14 2 4 6 0 71 :=
  @Fills.splitB 11 7 7 2 2 2 2 4 0 41 30 (box_2440) (box_2442)

private theorem box_2444 : Fills 11 8 6 1 23 0 42 :=
  @Fills.splitA 5 6 8 6 0 1 23 0 0 20 22 (box_1850.swap12) (box_1136.swap12.swap13)

private theorem box_2445 : Fills 11 14 6 1 41 0 74 :=
  @Fills.splitB 11 6 8 6 0 1 18 23 0 32 42 (box_1382.swap12.swap13) (box_2444)

private theorem box_2446 : Fills 11 6 12 0 36 2 32 :=
  @Fills.splitC 11 6 6 6 0 0 18 18 1 1 32 (box_1382.swap12.swap13) (box_1382.swap12.swap13)

private theorem box_2447 : Fills 11 8 12 2 46 0 41 :=
  @Fills.splitC 11 8 6 6 1 1 23 23 0 0 41 (box_2444) (box_2444)

private theorem box_2448 : Fills 11 14 12 2 82 0 73 :=
  @Fills.splitB 11 6 8 12 0 2 36 46 0 32 41 (box_2446) (box_2447)

private theorem box_2449 : Fills 11 14 25 6 167 0 69 :=
  @Fills.splitC 11 14 12 13 2 4 82 85 0 0 69 (box_2448) (box_2219)

private theorem box_2450 : Fills 11 14 31 7 208 0 68 :=
  @Fills.splitC 11 14 6 25 1 6 41 167 0 0 68 (box_2445) (box_2449)

private theorem box_2451 : Fills 11 14 33 11 214 0 64 :=
  @Fills.splitC 11 14 2 31 4 7 6 208 0 0 64 (box_2443) (box_2450)

private theorem box_2452 : Fills 35 14 33 34 191 0 205 :=
  @Fills.splitA 11 24 14 33 11 23 191 0 0 64 141 (box_2451) (box_2364)

private theorem box_2453 : Fills 35 14 64 67 369 0 172 :=
  @Fills.splitC 35 14 31 33 33 34 178 191 0 0 172 (box_2439) (box_2452)

private theorem box_2454 : Fills 69 14 64 133 303 0 338 :=
  @Fills.splitA 34 35 14 64 66 67 303 0 0 166 172 (box_2394) (box_2453)

private theorem box_2455 : Fills 69 14 127 265 600 0 206 :=
  @Fills.splitC 69 14 63 64 132 133 297 303 0 0 206 (box_2367) (box_2454)

private theorem box_2456 : Fills 12 7 3 0 9 0 48 :=
  @Fills.splitA 6 6 7 3 0 0 9 0 0 24 24 (box_2002) (box_2002)

private theorem box_2457 : Fills 12 7 3 0 12 0 36 :=
  @Fills.splitA 6 6 7 3 0 0 12 0 0 18 18 (box_2006) (box_2006)

private theorem box_2458 : Fills 12 14 3 0 21 0 84 :=
  @Fills.splitB 12 7 7 3 0 0 9 12 0 48 36 (box_2456) (box_2457)

private theorem box_2459 : Fills 24 14 3 1 20 0 163 :=
  @Fills.splitA 12 12 14 3 0 1 20 0 0 84 79 (box_2458) (box_2270)

private theorem box_2460 : Fills 47 14 3 2 19 0 319 :=
  @Fills.splitA 23 24 14 3 1 1 19 0 0 156 163 (box_2271) (box_2459)

private theorem box_2461 : Fills 11 6 7 2 19 1 29 :=
  @Fills.splitA 5 6 6 7 0 2 19 0 1 15 14 (box_1421.swap12) (box_1686.swap12.swap13)

private theorem box_2462 : Fills 11 14 7 3 44 0 72 :=
  @Fills.splitB 11 6 8 7 2 1 19 25 0 29 43 (box_2461) (box_2142.swap13)

private theorem box_2463 : Fills 11 14 14 6 88 0 69 :=
  @Fills.splitC 11 14 7 7 3 3 44 44 0 0 69 (box_2462) (box_2462)

private theorem box_2464 : Fills 11 14 20 7 129 0 68 :=
  @Fills.splitC 11 14 6 14 1 6 41 88 0 0 68 (box_2445) (box_2463)

private theorem box_2465 : Fills 12 7 8 2 24 2 40 :=
  @Fills.splitA 6 6 7 8 1 1 24 1 1 20 20 (box_1258.swap12) (box_1258.swap12)

private theorem box_2466 : Fills 12 7 8 2 26 2 37 :=
  @Fills.splitA 6 6 7 8 0 2 26 0 2 21 16 (box_1896) (box_1102.swap12)

private theorem box_2467 : Fills 12 14 8 4 50 0 77 :=
  @Fills.splitB 12 7 7 8 2 2 24 26 0 40 37 (box_2465) (box_2466)

private theorem box_2468 : Fills 12 14 16 7 102 0 74 :=
  @Fills.splitC 12 14 8 8 4 3 50 52 0 0 74 (box_2467) (box_2337)

private theorem box_2469 : Fills 12 14 20 9 127 0 72 :=
  @Fills.splitC 12 14 4 16 2 7 25 102 0 0 72 (box_2059) (box_2468)

private theorem box_2470 : Fills 23 14 20 16 120 0 140 :=
  @Fills.splitA 11 12 14 20 7 9 120 0 0 68 72 (box_2464) (box_2469)

private theorem box_2471 : Fills 12 7 10 1 33 1 41 :=
  @Fills.splitC 12 7 4 6 0 1 14 19 0 1 41 (box_1861.swap12.swap13) (box_1816.swap12)

private theorem box_2472 : Fills 12 14 10 2 66 0 82 :=
  @Fills.splitB 12 7 7 10 1 1 33 33 0 41 41 (box_2471) (box_2471)

private theorem box_2473 : Fills 12 14 20 4 132 0 80 :=
  @Fills.splitC 12 14 10 10 2 2 66 66 0 0 80 (box_2472) (box_2472)

private theorem box_2474 : Fills 24 14 20 13 123 0 152 :=
  @Fills.splitA 12 12 14 20 4 9 123 0 0 80 72 (box_2473) (box_2469)

private theorem box_2475 : Fills 47 14 20 29 107 0 292 :=
  @Fills.splitA 23 24 14 20 16 13 107 0 0 140 152 (box_2470) (box_2474)

private theorem box_2476 : Fills 22 14 20 14 122 0 136 :=
  @Fills.splitA 11 11 14 20 7 7 122 0 0 68 68 (box_2464) (box_2464)

private theorem box_2477 : Fills 22 14 40 28 244 0 122 :=
  @Fills.splitC 22 14 20 20 14 14 122 122 0 0 122 (box_2476) (box_2476)

private theorem box_2478 : Fills 25 14 20 15 121 0 156 :=
  @Fills.splitA 12 13 14 20 9 6 121 0 0 72 84 (box_2469) (box_1935)

private theorem box_2479 : Fills 25 14 40 30 242 0 141 :=
  @Fills.splitC 25 14 20 20 15 15 121 121 0 0 141 (box_2478) (box_2478)

private theorem box_2480 : Fills 47 14 40 58 214 0 263 :=
  @Fills.splitA 22 25 14 40 28 30 214 0 0 122 141 (box_2477) (box_2479)

private theorem box_2481 : Fills 47 14 60 87 321 0 234 :=
  @Fills.splitC 47 14 20 40 29 58 107 214 0 0 234 (box_2475) (box_2480)

private theorem box_2482 : Fills 47 14 63 89 340 0 232 :=
  @Fills.splitC 47 14 3 60 2 87 19 321 0 0 232 (box_2460) (box_2481)

private theorem box_2483 : Fills 70 14 63 133 296 0 345 :=
  @Fills.splitA 23 47 14 63 44 89 296 0 0 113 232 (box_2297) (box_2482)

private theorem box_2484 : Fills 70 14 64 134 302 0 344 :=
  @Fills.splitA 35 35 14 64 67 67 302 0 0 172 172 (box_2453) (box_2453)

private theorem box_2485 : Fills 70 14 127 267 598 0 211 :=
  @Fills.splitC 70 14 63 64 133 134 296 302 0 0 211 (box_2483) (box_2484)

private theorem box_2486 : Fills 139 14 127 532 333 0 417 :=
  @Fills.splitA 69 70 14 127 265 267 333 0 0 206 211 (box_2455) (box_2485)

private theorem box_2487 : Fills 14 247 247 1688 0 0 0 :=
  (@Fills.diag 108 139 14 120 127 406 331 410 532 7 2 (box_1981) (box_2100) (box_2263) (box_2486)).swap12


theorem finiteWitnesses : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro m hm
  change m ∈ ([15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 30, 31, 36, 37, 45, 46, 57, 58, 78, 79, 120, 121, 246, 247] : List ℕ) at hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fills_iff_spans.mp (box_44)
  · exact fills_iff_spans.mp (box_58)
  · exact fills_iff_spans.mp (box_78)
  · exact fills_iff_spans.mp (box_126)
  · exact fills_iff_spans.mp (box_137)
  · exact fills_iff_spans.mp (box_196)
  · exact fills_iff_spans.mp (box_248)
  · exact fills_iff_spans.mp (box_315)
  · exact fills_iff_spans.mp (box_341)
  · exact fills_iff_spans.mp (box_420)
  · exact fills_iff_spans.mp (box_509)
  · exact fills_iff_spans.mp (box_565)
  · exact fills_iff_spans.mp (box_589)
  · exact fills_iff_spans.mp (box_748)
  · exact fills_iff_spans.mp (box_854)
  · exact fills_iff_spans.mp (box_1020)
  · exact fills_iff_spans.mp (box_1065)
  · exact fills_iff_spans.mp (box_1101)
  · exact fills_iff_spans.mp (box_1192)
  · exact fills_iff_spans.mp (box_1293)
  · exact fills_iff_spans.mp (box_1343)
  · exact fills_iff_spans.mp (box_1807)
  · exact fills_iff_spans.mp (box_1875)
  · exact fills_iff_spans.mp (box_2487)

end OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3.finiteWitnesses
