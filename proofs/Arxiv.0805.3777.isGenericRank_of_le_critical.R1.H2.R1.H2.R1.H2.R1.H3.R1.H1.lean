import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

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






private theorem box_1 : Fills 5 5 5 4 5 5 5 :=
  check_sound
    (Der.P 2 2 1 2 3 (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 1 1 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 2 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_2 : Fills 5 5 5 5 4 5 5 :=
  check_sound
    (Der.P 2 2 2 2 2 (Der.P 1 2 1 1 3 (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 3 (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 1 1 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 1 2 1 (Der.P 2 1 0 1 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 1 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_3 : Fills 10 5 5 9 0 10 10 :=
  @Fills.splitA 5 5 5 5 4 5 0 5 5 5 5 (box_1) (box_2)

private theorem box_4 : Fills 5 6 5 5 5 4 7 :=
  check_sound
    (Der.P 1 3 2 2 5 (Der.P 2 2 1 1 2 (Der.P 0 2 0 1 3 (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 2 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) (Der.P 2 2 1 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 2 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_5 : Fills 5 6 5 5 5 5 5 :=
  check_sound
    (Der.P 1 3 0 4 5 (Der.P 2 2 0 1 5 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U Der.W)))) (Der.P 2 2 2 1 1 (Der.P 0 2 1 1 0 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 1 1 0 0 Der.U Der.W)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_6 : Fills 10 6 5 10 0 9 12 :=
  @Fills.splitA 5 5 6 5 5 5 0 4 5 7 5 (box_4) (box_5)

private theorem box_7 : Fills 10 11 5 19 0 0 22 :=
  @Fills.splitB 10 5 6 5 9 10 0 0 0 10 12 (box_3) (box_6)

private theorem box_8 : Fills 5 6 6 6 6 5 5 :=
  check_sound
    (Der.P 2 3 2 3 4 (Der.P 1 3 1 3 2 (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U))))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 1 3 1 3 3 (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U))))) (Der.P 0 2 0 0 4 (Der.P 2 1 0 1 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_9 : Fills 10 6 6 12 0 10 10 :=
  @Fills.splitA 5 5 6 6 6 6 0 5 5 5 5 (box_8) (box_8)

private theorem box_10 : Fills 10 11 6 22 0 0 19 :=
  @Fills.splitB 10 5 6 6 10 12 0 0 0 9 10 (box_6.swap23) (box_9)

private theorem box_11 : Fills 10 11 11 41 0 0 0 :=
  @Fills.splitC 10 11 5 6 19 22 0 0 0 0 0 (box_7) (box_10)

private theorem box_12 : Fills 4 4 4 2 3 4 4 :=
  check_sound
    (Der.P 2 2 0 2 3 (Der.P 1 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_13 : Fills 6 4 4 3 2 6 6 :=
  check_sound
    (Der.P 0 2 1 2 2 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 2 3 (Der.P 1 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_14 : Fills 10 4 4 5 0 10 10 :=
  @Fills.splitA 4 6 4 4 2 3 0 4 6 4 6 (box_12) (box_13)

private theorem box_15 : Fills 5 4 4 2 2 5 7 :=
  check_sound
    (Der.P 0 2 0 2 4 (Der.P 2 2 0 2 1 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_16 : Fills 5 4 4 3 3 4 4 :=
  check_sound
    (Der.P 0 2 0 2 3 (Der.P 2 2 0 3 1 (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 2 2 0 (Der.P 1 2 1 1 1 (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_17 : Fills 5 8 4 5 5 2 11 :=
  @Fills.splitB 5 4 4 4 2 3 2 3 2 7 4 (box_15) (box_16)

private theorem box_18 : Fills 5 4 4 2 2 6 6 :=
  check_sound
    (Der.P 0 2 0 2 4 (Der.P 2 2 0 2 1 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_19 : Fills 5 4 4 3 3 5 3 :=
  check_sound
    (Der.P 0 2 0 2 3 (Der.P 2 2 0 3 1 (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 3 1 0 (Der.P 1 2 2 0 0 (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_20 : Fills 5 8 4 5 5 3 9 :=
  @Fills.splitB 5 4 4 4 2 3 2 3 3 6 3 (box_18) (box_19)

private theorem box_21 : Fills 10 8 4 10 0 5 20 :=
  @Fills.splitA 5 5 8 4 5 5 0 2 3 11 9 (box_17) (box_20)

private theorem box_22 : Fills 10 12 4 15 0 0 30 :=
  @Fills.splitB 10 4 8 4 5 10 0 0 0 10 20 (box_14) (box_21)

private theorem box_23 : Fills 5 4 4 1 5 6 5 :=
  check_sound
    (Der.P 0 2 0 2 3 (Der.P 2 2 0 3 1 (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 3 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_24 : Fills 5 8 4 3 7 4 12 :=
  @Fills.splitB 5 4 4 4 2 1 2 5 4 7 5 (box_15) (box_23)

private theorem box_25 : Fills 5 4 4 4 0 4 5 :=
  check_sound
    (Der.P 0 2 2 2 1 (Der.P 2 2 1 1 1 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 1 1 1 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_26 : Fills 5 8 4 7 3 1 8 :=
  @Fills.splitB 5 4 4 4 4 3 0 3 1 5 3 (box_25) (box_19)

private theorem box_27 : Fills 5 8 8 10 10 5 5 :=
  @Fills.splitC 5 8 4 4 3 7 7 3 4 1 5 (box_24) (box_26)

private theorem box_28 : Fills 10 8 8 20 0 10 10 :=
  @Fills.splitA 5 5 8 8 10 10 0 5 5 5 5 (box_27) (box_27)

private theorem box_29 : Fills 10 12 8 30 0 0 15 :=
  @Fills.splitB 10 4 8 8 10 20 0 0 0 5 10 (box_21.swap23) (box_28)

private theorem box_30 : Fills 10 12 12 45 0 0 0 :=
  @Fills.splitC 10 12 4 8 15 30 0 0 0 0 0 (box_22) (box_29)

private theorem box_31 : Fills 5 6 6 4 6 6 9 :=
  check_sound
    (Der.P 2 3 2 3 3 (Der.P 1 3 1 3 3 (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U))))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 3 1 3 3 (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U))))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_32 : Fills 5 6 3 2 2 5 9 :=
  check_sound
    (Der.P 1 3 0 2 5 (Der.P 0 2 0 3 2 (Der.P 2 1 0 1 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 2 1 1 (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_33 : Fills 5 6 3 4 2 2 7 :=
  check_sound
    (Der.P 1 3 2 0 5 (Der.P 0 2 2 1 1 (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 1 2 0 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 2 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_34 : Fills 5 6 6 6 4 7 5 :=
  @Fills.splitC 5 6 3 3 2 4 2 2 5 2 5 (box_32) (box_33)

private theorem box_35 : Fills 10 6 6 10 0 13 14 :=
  @Fills.splitA 5 5 6 6 4 6 0 6 7 9 5 (box_31) (box_34)

private theorem box_36 : Fills 5 3 6 2 3 9 4 :=
  check_sound
    (Der.P 2 3 1 3 2 (Der.P 0 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U))))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_37 : Fills 5 4 6 3 5 8 4 :=
  check_sound
    (Der.P 2 3 2 1 5 (Der.P 0 2 0 3 2 (Der.P 1 2 0 3 0 Der.W (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 1 0 3 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 1 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_38 : Fills 5 7 6 5 8 6 8 :=
  @Fills.splitB 5 3 4 6 2 3 3 5 6 4 4 (box_36) (box_37)

private theorem box_39 : Fills 5 3 6 3 2 9 3 :=
  check_sound
    (Der.P 2 3 2 0 5 (Der.P 0 2 2 1 1 (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_40 : Fills 5 4 6 5 3 7 2 :=
  check_sound
    (Der.P 2 3 2 1 5 (Der.P 0 2 0 3 2 (Der.P 1 2 0 3 0 Der.W (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 1 0 3 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 1 2 0 (Der.P 0 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_41 : Fills 5 7 6 8 5 4 5 :=
  @Fills.splitB 5 3 4 6 3 5 2 3 4 3 2 (box_39) (box_40)

private theorem box_42 : Fills 10 7 6 13 0 10 13 :=
  @Fills.splitA 5 5 7 6 5 8 0 6 4 8 5 (box_38) (box_41)

private theorem box_43 : Fills 10 13 6 23 0 0 27 :=
  @Fills.splitB 10 6 7 6 10 13 0 0 0 14 13 (box_35) (box_42)

private theorem box_44 : Fills 5 6 3 3 3 3 9 :=
  check_sound
    (Der.P 1 3 2 2 3 (Der.P 0 2 1 2 1 (Der.P 2 1 0 1 1 Der.U (Der.P 1 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 2 0 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 0 2 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_45 : Fills 5 6 4 3 3 5 9 :=
  check_sound
    (Der.P 1 3 2 2 3 (Der.P 0 2 1 1 2 (Der.P 2 2 0 3 0 Der.W (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 2 0 Der.U (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_46 : Fills 5 6 7 6 6 8 6 :=
  @Fills.splitC 5 6 3 4 3 3 3 3 3 5 6 (box_44) (box_45)

private theorem box_47 : Fills 5 6 3 3 3 2 9 :=
  check_sound
    (Der.P 1 3 2 3 1 (Der.P 0 2 2 0 0 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 2 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.W))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_48 : Fills 5 6 7 6 6 7 6 :=
  @Fills.splitC 5 6 3 4 3 3 3 3 2 5 6 (box_47) (box_45)

private theorem box_49 : Fills 10 6 7 12 0 15 12 :=
  @Fills.splitA 5 5 6 7 6 6 0 8 7 6 6 (box_46) (box_48)

private theorem box_50 : Fills 5 7 3 4 3 2 8 :=
  check_sound
    (Der.P 1 3 2 0 5 (Der.P 0 2 2 1 1 (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 0 2 2 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U))) (Der.P 1 2 1 2 0 (Der.P 0 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_51 : Fills 5 7 4 5 3 4 7 :=
  check_sound
    (Der.P 1 3 2 0 5 (Der.P 0 2 0 3 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W))) (Der.P 0 2 0 3 2 (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 2 3 1 0 (Der.P 1 2 2 0 0 (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_52 : Fills 5 7 7 9 6 6 3 :=
  @Fills.splitC 5 7 3 4 4 5 3 3 2 4 3 (box_50) (box_51)

private theorem box_53 : Fills 5 7 3 2 3 4 12 :=
  check_sound
    (Der.P 1 3 1 0 7 (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 0 2 0 1 4 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_54 : Fills 5 3 4 2 4 4 2 :=
  check_sound
    (Der.P 0 2 1 1 1 (Der.P 2 2 0 4 0 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 0 1 0 2 0 Der.U (Der.P 2 2 0 4 0 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_55 : Fills 5 4 4 2 2 4 8 :=
  check_sound
    (Der.P 0 2 0 2 4 (Der.P 2 2 0 2 1 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 1 1 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_56 : Fills 5 7 4 4 6 2 10 :=
  @Fills.splitB 5 3 4 4 2 2 4 2 2 2 8 (box_54) (box_55)

private theorem box_57 : Fills 5 7 7 6 9 6 8 :=
  @Fills.splitC 5 7 3 4 2 4 3 6 4 2 8 (box_53) (box_56)

private theorem box_58 : Fills 10 7 7 15 0 12 11 :=
  @Fills.splitA 5 5 7 7 9 6 0 6 6 3 8 (box_52) (box_57)

private theorem box_59 : Fills 10 13 7 27 0 0 23 :=
  @Fills.splitB 10 6 7 7 12 15 0 0 0 12 11 (box_49) (box_58)

private theorem box_60 : Fills 10 13 13 50 0 0 0 :=
  @Fills.splitC 10 13 6 7 23 27 0 0 0 0 0 (box_43) (box_59)

private theorem box_61 : Fills 5 8 4 4 4 4 12 :=
  check_sound
    (Der.P 1 4 2 2 6 (Der.P 0 2 0 2 4 (Der.P 2 2 0 2 1 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 0 2 4 (Der.P 2 2 0 2 1 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_62 : Fills 5 8 8 8 8 8 8 :=
  @Fills.splitC 5 8 4 4 4 4 4 4 4 4 8 (box_61) (box_61)

private theorem box_63 : Fills 10 8 8 16 0 16 16 :=
  @Fills.splitA 5 5 8 8 8 8 0 8 8 8 8 (box_62) (box_62)

private theorem box_64 : Fills 10 16 8 32 0 0 32 :=
  @Fills.splitB 10 8 8 8 16 16 0 0 0 16 16 (box_63) (box_63)

private theorem box_65 : Fills 10 16 16 64 0 0 0 :=
  @Fills.splitC 10 16 8 8 32 32 0 0 0 0 0 (box_64) (box_64)

private theorem box_66 : Fills 2 8 8 3 11 4 4 :=
  check_sound
    (Der.P 2 4 2 6 1 (Der.P 1 4 1 2 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 4 0 2 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_67 : Fills 2 4 8 2 6 5 1 :=
  check_sound
    (Der.P 2 4 1 2 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_68 : Fills 2 5 8 2 7 5 2 :=
  check_sound
    (Der.P 2 4 1 5 2 (Der.P 1 2 0 1 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 2 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 0 0 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_69 : Fills 2 9 8 4 13 3 3 :=
  @Fills.splitB 2 4 5 8 2 2 6 7 3 1 2 (box_67) (box_68)

private theorem box_70 : Fills 2 17 8 7 24 0 7 :=
  @Fills.splitB 2 8 9 8 3 4 11 13 0 4 3 (box_66) (box_69)

private theorem box_71 : Fills 2 8 4 1 6 2 6 :=
  check_sound
    (Der.P 1 4 0 2 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_72 : Fills 2 8 9 3 13 4 4 :=
  @Fills.splitC 2 8 4 5 1 2 6 7 2 2 4 (box_71) (box_68.swap23)

private theorem box_73 : Fills 2 9 4 4 4 0 3 :=
  check_sound
    (Der.P 1 4 2 2 1 (Der.P 2 2 1 1 1 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 1 0 1 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_74 : Fills 2 9 5 0 14 3 7 :=
  check_sound
    (Der.P 1 4 0 4 4 (Der.P 2 2 0 2 1 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_75 : Fills 2 9 9 4 18 3 3 :=
  @Fills.splitC 2 9 4 5 4 0 4 14 0 3 3 (box_73) (box_74)

private theorem box_76 : Fills 2 17 9 7 31 0 7 :=
  @Fills.splitB 2 8 9 9 3 4 13 18 0 4 3 (box_72) (box_75)

private theorem box_77 : Fills 2 17 17 14 55 0 0 :=
  @Fills.splitC 2 17 8 9 7 7 24 31 0 0 0 (box_70) (box_76)

private theorem box_78 : Fills 8 4 4 2 2 10 11 :=
  check_sound
    (Der.P 0 4 0 5 7 (Der.P 0 2 0 2 4 (Der.P 2 2 0 2 1 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_79 : Fills 8 4 4 4 1 8 8 :=
  check_sound
    (Der.P 0 4 2 4 4 (Der.P 2 2 0 2 3 (Der.P 1 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 3 (Der.P 1 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_80 : Fills 8 8 4 6 3 6 19 :=
  @Fills.splitB 8 4 4 4 2 4 2 1 6 11 8 (box_78) (box_79)

private theorem box_81 : Fills 8 8 8 12 6 12 13 :=
  @Fills.splitC 8 8 4 4 6 6 3 3 6 6 13 (box_80) (box_80)

private theorem box_82 : Fills 8 4 4 2 2 9 12 :=
  check_sound
    (Der.P 0 4 0 4 8 (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_83 : Fills 8 4 4 2 1 11 12 :=
  check_sound
    (Der.P 0 4 0 6 7 (Der.P 1 2 0 2 3 (Der.P 2 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 1 0 3 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_84 : Fills 8 4 8 4 3 20 10 :=
  @Fills.splitC 8 4 4 4 2 2 2 1 9 11 10 (box_82) (box_83)

private theorem box_85 : Fills 4 5 4 2 2 6 5 :=
  check_sound
    (Der.P 1 2 0 1 3 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_86 : Fills 4 5 4 1 3 5 8 :=
  check_sound
    (Der.P 1 2 0 1 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_87 : Fills 8 5 4 3 1 11 13 :=
  @Fills.splitA 4 4 5 4 2 1 1 6 5 5 8 (box_85) (box_86)

private theorem box_88 : Fills 8 5 8 8 3 16 8 :=
  @Fills.splitC 8 5 4 4 3 5 1 2 11 5 8 (box_87) (box_17.swap12)

private theorem box_89 : Fills 8 9 8 12 6 12 18 :=
  @Fills.splitB 8 4 5 8 4 8 3 3 12 10 8 (box_84) (box_88)

private theorem box_90 : Fills 8 17 8 24 12 0 31 :=
  @Fills.splitB 8 8 9 8 12 12 6 6 0 13 18 (box_81) (box_89)

private theorem box_91 : Fills 8 4 4 4 0 9 9 :=
  check_sound
    (Der.P 0 4 2 4 5 (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_92 : Fills 8 4 4 4 1 9 7 :=
  check_sound
    (Der.P 0 4 2 4 4 (Der.P 2 2 0 2 3 (Der.P 1 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 1 2 2 (Der.P 1 2 0 1 3 (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 1 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 0 (Der.P 2 1 0 0 2 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_93 : Fills 8 8 4 8 1 5 16 :=
  @Fills.splitB 8 4 4 4 4 4 0 1 5 9 7 (box_91) (box_92)

private theorem box_94 : Fills 4 4 5 2 1 6 6 :=
  check_sound
    (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_95 : Fills 4 4 5 1 2 9 5 :=
  check_sound
    (Der.P 2 2 0 1 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_96 : Fills 8 4 5 3 0 15 11 :=
  @Fills.splitA 4 4 4 5 2 1 0 6 9 6 5 (box_94) (box_95)

private theorem box_97 : Fills 8 4 5 5 1 13 5 :=
  @Fills.splitA 4 4 4 5 2 3 1 8 5 2 3 (box_55.swap13.swap12) (box_19.swap13)

private theorem box_98 : Fills 8 8 5 8 1 10 16 :=
  @Fills.splitB 8 4 4 5 3 5 0 1 10 11 5 (box_96) (box_97)

private theorem box_99 : Fills 8 8 9 16 2 15 8 :=
  @Fills.splitC 8 8 4 5 8 8 1 1 5 10 8 (box_93) (box_98)

private theorem box_100 : Fills 8 3 3 1 0 10 10 :=
  check_sound
    (Der.P 0 3 0 3 5 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_101 : Fills 8 6 3 3 0 8 17 :=
  check_sound
    (Der.P 0 4 3 3 7 (Der.P 1 3 3 0 1 (Der.P 0 2 3 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.W)) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_102 : Fills 8 9 3 4 0 7 27 :=
  @Fills.splitB 8 3 6 3 1 3 0 0 7 10 17 (box_100) (box_101)

private theorem box_103 : Fills 4 3 6 2 2 8 3 :=
  check_sound
    (Der.P 2 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_104 : Fills 8 3 6 4 0 16 6 :=
  @Fills.splitA 4 4 3 6 2 2 0 8 8 3 3 (box_103) (box_103)

private theorem box_105 : Fills 4 6 6 5 2 6 5 :=
  check_sound
    (Der.P 2 3 2 2 3 (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 1 3 3 0 1 (Der.P 0 2 3 0 0 (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.W)) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_106 : Fills 4 6 6 2 5 7 9 :=
  check_sound
    (Der.P 2 2 1 3 1 (Der.P 1 3 0 2 5 (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 0 4 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 1 2 1 1 2 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 0 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_107 : Fills 8 6 6 7 0 13 14 :=
  @Fills.splitA 4 4 6 6 5 2 0 6 7 5 9 (box_105) (box_106)

private theorem box_108 : Fills 8 9 6 11 0 9 20 :=
  @Fills.splitB 8 3 6 6 4 7 0 0 9 6 14 (box_104) (box_107)

private theorem box_109 : Fills 8 9 9 15 0 16 16 :=
  @Fills.splitC 8 9 3 6 4 11 0 0 7 9 16 (box_102) (box_108)

private theorem box_110 : Fills 8 17 9 31 2 0 24 :=
  @Fills.splitB 8 8 9 9 16 15 2 0 0 8 16 (box_99) (box_109)

private theorem box_111 : Fills 8 17 17 55 14 0 0 :=
  @Fills.splitC 8 17 8 9 24 31 12 2 0 0 0 (box_90) (box_110)

private theorem box_112 : Fills 10 17 17 69 0 0 0 :=
  @Fills.splitA 2 8 17 17 14 55 0 0 0 0 0 (box_77) (box_111)

private theorem box_113 : Fills 5 5 5 0 3 10 12 :=
  check_sound
    (Der.P 1 2 0 1 5 (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 1 0 0 3 Der.U (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_114 : Fills 5 6 5 5 3 5 7 :=
  check_sound
    (Der.P 1 3 0 2 7 (Der.P 1 1 0 0 3 Der.U (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 2 2 2 1 1 (Der.P 0 2 1 1 0 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 0 1 1 0 0 Der.U Der.W)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_115 : Fills 5 11 5 5 6 5 19 :=
  @Fills.splitB 5 5 6 5 0 5 3 3 5 12 7 (box_113) (box_114)

private theorem box_116 : Fills 5 5 6 2 5 10 8 :=
  check_sound
    (Der.P 2 3 0 2 7 (Der.P 2 1 0 0 3 Der.U (Der.P 1 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 1 2 1 1 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_117 : Fills 5 6 2 1 1 3 13 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_118 : Fills 5 6 4 2 2 6 12 :=
  check_sound
    (Der.P 1 3 1 1 6 (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_119 : Fills 5 6 6 3 3 9 11 :=
  @Fills.splitC 5 6 2 4 1 2 1 2 3 6 11 (box_117) (box_118)

private theorem box_120 : Fills 5 11 6 5 8 7 19 :=
  @Fills.splitB 5 5 6 6 2 3 5 3 7 8 11 (box_116) (box_119)

private theorem box_121 : Fills 5 11 11 10 14 12 14 :=
  @Fills.splitC 5 11 5 6 5 5 6 8 5 7 14 (box_115) (box_120)

private theorem box_122 : Fills 5 6 5 2 5 7 11 :=
  check_sound
    (Der.P 1 3 1 2 6 (Der.P 0 2 0 3 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U Der.W)) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_123 : Fills 5 6 6 3 3 10 10 :=
  check_sound
    (Der.P 2 3 3 0 4 (Der.P 0 2 0 3 4 (Der.P 1 3 0 3 1 (Der.P 1 1 0 0 1 Der.U Der.W) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W)))) (Der.P 1 3 0 3 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_124 : Fills 5 6 11 5 8 17 8 :=
  @Fills.splitC 5 6 5 6 2 3 5 3 7 10 8 (box_122) (box_123)

private theorem box_125 : Fills 5 6 5 3 3 8 9 :=
  check_sound
    (Der.P 1 2 1 1 3 (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 1 1 3 (Der.P 0 2 0 1 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 2 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_126 : Fills 5 6 6 4 6 7 8 :=
  check_sound
    (Der.P 2 3 2 0 6 (Der.P 1 3 1 0 5 (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 1 3 1 3 5 (Der.P 0 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U))))) (Der.P 0 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 3 Der.U (Der.P 0 1 0 0 0 Der.U (Der.P 2 1 0 2 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_127 : Fills 5 6 11 7 9 15 5 :=
  @Fills.splitC 5 6 5 6 3 4 3 6 8 7 5 (box_125) (box_126)

private theorem box_128 : Fills 5 12 11 12 17 10 13 :=
  @Fills.splitB 5 6 6 11 5 7 8 9 10 8 5 (box_124) (box_127)

private theorem box_129 : Fills 5 23 11 22 31 0 27 :=
  @Fills.splitB 5 11 12 11 10 12 14 17 0 14 13 (box_121) (box_128)

private theorem box_130 : Fills 5 5 6 3 1 11 8 :=
  check_sound
    (Der.P 2 2 1 0 4 (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U Der.W))) (Der.P 0 2 1 3 3 (Der.P 1 2 0 0 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_131 : Fills 5 11 6 6 4 8 17 :=
  @Fills.splitB 5 5 6 6 3 3 1 3 8 8 9 (box_130) (box_119.swap23)

private theorem box_132 : Fills 5 5 6 3 2 10 8 :=
  check_sound
    (Der.P 2 2 1 1 3 (Der.P 1 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 1 3 3 (Der.P 1 2 0 0 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_133 : Fills 5 6 6 5 3 8 7 :=
  check_sound
    (Der.P 2 3 2 0 6 (Der.P 1 3 1 0 5 (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 1 3 2 3 1 (Der.P 0 2 2 0 0 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 2 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.W))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_134 : Fills 5 11 6 8 5 5 15 :=
  @Fills.splitB 5 5 6 6 3 5 2 3 5 8 7 (box_132) (box_133)

private theorem box_135 : Fills 5 11 12 14 9 13 9 :=
  @Fills.splitC 5 11 6 6 6 8 4 5 8 5 9 (box_131) (box_134)

private theorem box_136 : Fills 5 6 6 4 0 10 10 :=
  check_sound
    (Der.P 0 2 1 4 5 (Der.P 2 3 0 3 2 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 3 0 0 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 2 0 1 (Der.P 1 3 1 0 3 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W)) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_137 : Fills 5 12 6 7 3 7 19 :=
  @Fills.splitB 5 6 6 6 4 3 0 3 7 10 9 (box_136) (box_119.swap23)

private theorem box_138 : Fills 5 12 6 6 6 7 20 :=
  @Fills.splitB 5 6 6 6 3 3 3 3 7 10 10 (box_123) (box_123)

private theorem box_139 : Fills 5 12 12 13 9 14 13 :=
  @Fills.splitC 5 12 6 6 7 6 3 6 7 7 13 (box_137) (box_138)

private theorem box_140 : Fills 5 23 12 27 18 0 22 :=
  @Fills.splitB 5 11 12 12 14 13 9 9 0 9 13 (box_135) (box_139)

private theorem box_141 : Fills 5 23 23 49 49 0 0 :=
  @Fills.splitC 5 23 11 12 22 27 31 18 0 0 0 (box_129) (box_140)

private theorem box_142 : Fills 10 23 23 98 0 0 0 :=
  @Fills.splitA 5 5 23 23 49 49 0 0 0 0 0 (box_141) (box_141)

private theorem box_143 : Fills 10 6 3 3 0 10 23 :=
  check_sound
    (Der.P 0 5 3 4 10 (Der.P 0 2 0 3 4 (Der.P 1 3 0 3 1 (Der.P 1 1 0 0 1 Der.U Der.W) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W)))) (Der.P 1 3 0 3 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_144 : Fills 10 12 3 6 0 7 46 :=
  @Fills.splitB 10 6 6 3 3 3 0 0 7 23 23 (box_143) (box_143)

private theorem box_145 : Fills 5 6 3 2 2 4 11 :=
  check_sound
    (Der.P 1 3 1 0 7 (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 1 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_146 : Fills 5 6 3 2 2 5 10 :=
  check_sound
    (Der.P 1 3 1 1 5 (Der.P 0 2 0 2 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 0 2 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_147 : Fills 10 6 3 4 0 9 21 :=
  @Fills.splitA 5 5 6 3 2 2 0 4 5 11 10 (box_145) (box_146)

private theorem box_148 : Fills 10 12 3 7 0 6 44 :=
  @Fills.splitB 10 6 6 3 4 3 0 0 6 21 23 (box_147) (box_143)

private theorem box_149 : Fills 10 24 3 13 0 0 90 :=
  @Fills.splitB 10 12 12 3 6 7 0 0 0 46 44 (box_144) (box_148)

private theorem box_150 : Fills 5 5 5 0 5 7 13 :=
  check_sound
    (Der.P 0 2 0 3 5 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U Der.W))) (Der.P 2 2 0 3 1 (Der.P 1 2 0 2 2 (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_151 : Fills 5 5 5 5 0 7 5 :=
  check_sound
    (Der.P 2 2 0 0 6 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 2 2 0 2 (Der.P 0 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 1 3 (Der.P 2 1 0 0 1 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_152 : Fills 10 5 5 5 0 14 18 :=
  @Fills.splitA 5 5 5 5 0 5 0 7 7 13 5 (box_150) (box_151)

private theorem box_153 : Fills 5 5 5 0 2 10 13 :=
  check_sound
    (Der.P 1 2 0 1 5 (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 1 1 0 0 3 Der.U (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_154 : Fills 5 5 5 2 0 12 8 :=
  check_sound
    (Der.P 2 2 0 0 6 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 2 1 0 3 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 2 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_155 : Fills 10 5 5 2 0 22 21 :=
  @Fills.splitA 5 5 5 5 0 2 0 10 12 13 8 (box_153) (box_154)

private theorem box_156 : Fills 10 5 10 7 0 36 16 :=
  @Fills.splitC 10 5 5 5 5 2 0 0 14 22 16 (box_152) (box_155)

private theorem box_157 : Fills 10 6 5 6 0 16 18 :=
  @Fills.splitA 5 5 6 5 3 3 0 8 8 9 9 (box_125) (box_125)

private theorem box_158 : Fills 5 6 5 4 3 6 9 :=
  check_sound
    (Der.P 1 3 2 2 4 (Der.P 2 2 1 0 4 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U Der.W)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))) (Der.P 2 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 2 1 1 (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_159 : Fills 5 2 5 1 1 10 3 :=
  check_sound
    (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_160 : Fills 5 4 5 2 3 9 5 :=
  check_sound
    (Der.P 2 2 1 3 1 (Der.P 0 2 0 0 4 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 1 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_161 : Fills 5 6 5 3 4 8 8 :=
  @Fills.splitB 5 2 4 5 1 2 1 3 8 3 5 (box_159) (box_160)

private theorem box_162 : Fills 10 6 5 7 0 14 17 :=
  @Fills.splitA 5 5 6 5 4 3 0 6 8 9 8 (box_158) (box_161)

private theorem box_163 : Fills 10 6 10 13 0 30 11 :=
  @Fills.splitC 10 6 5 5 6 7 0 0 16 14 11 (box_157) (box_162)

private theorem box_164 : Fills 10 11 10 20 0 23 27 :=
  @Fills.splitB 10 5 6 10 7 13 0 0 23 16 11 (box_156) (box_163)

private theorem box_165 : Fills 10 5 2 1 0 9 20 :=
  check_sound
    (Der.P 0 5 0 5 10 (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_166 : Fills 10 6 2 1 0 9 25 :=
  check_sound
    (Der.P 0 4 0 4 10 (Der.P 1 3 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))) (Der.P 1 3 0 0 9 (Der.P 0 3 0 2 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 3 0 3 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_167 : Fills 10 11 2 2 0 8 45 :=
  @Fills.splitB 10 5 6 2 1 1 0 0 8 20 25 (box_165) (box_166)

private theorem box_168 : Fills 4 3 9 0 3 14 6 :=
  check_sound
    (Der.P 2 4 0 0 8 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 1 3 (Der.P 2 1 0 0 1 Der.U Der.W) (Der.P 2 1 0 0 1 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_169 : Fills 6 3 9 3 0 20 6 :=
  check_sound
    (Der.P 2 4 0 0 12 (Der.P 0 3 0 4 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 3 2 3 3 (Der.P 2 2 2 0 0 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_170 : Fills 10 3 9 3 0 34 12 :=
  @Fills.splitA 4 6 3 9 0 3 0 14 20 6 6 (box_168) (box_169)

private theorem box_171 : Fills 5 4 4 0 0 8 12 :=
  check_sound
    (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_172 : Fills 5 4 4 1 5 7 4 :=
  check_sound
    (Der.P 0 2 0 3 2 (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 3 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_173 : Fills 5 8 4 1 5 7 16 :=
  @Fills.splitB 5 4 4 4 0 1 0 5 7 12 4 (box_171) (box_172)

private theorem box_174 : Fills 5 4 5 3 2 6 6 :=
  check_sound
    (Der.P 2 2 0 2 3 (Der.P 0 2 0 1 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 1 1 3 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_175 : Fills 5 4 5 3 3 6 5 :=
  check_sound
    (Der.P 2 2 1 1 3 (Der.P 0 2 0 1 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 1 2 1 (Der.P 1 2 0 3 0 Der.W (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_176 : Fills 5 8 5 6 5 3 11 :=
  @Fills.splitB 5 4 4 5 3 3 2 3 3 6 5 (box_174) (box_175)

private theorem box_177 : Fills 5 8 9 7 10 10 10 :=
  @Fills.splitC 5 8 4 5 1 6 5 5 7 3 10 (box_173) (box_176)

private theorem box_178 : Fills 5 8 4 5 1 5 10 :=
  check_sound
    (Der.P 1 4 1 1 7 (Der.P 0 2 0 4 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 2 2 2 1 (Der.P 2 2 1 1 1 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_179 : Fills 5 4 5 0 3 10 9 :=
  check_sound
    (Der.P 1 2 0 2 4 (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_180 : Fills 5 4 5 5 3 5 1 :=
  check_sound
    (Der.P 2 2 2 2 1 (Der.P 0 2 1 0 2 (Der.P 1 2 0 2 1 (Der.P 0 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 2 0 2 1 (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 1 2 1 (Der.P 1 2 0 3 0 Der.W (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_181 : Fills 5 8 5 5 6 5 10 :=
  @Fills.splitB 5 4 4 5 0 5 3 3 5 9 1 (box_179) (box_180)

private theorem box_182 : Fills 5 8 9 10 7 10 5 :=
  @Fills.splitC 5 8 4 5 5 5 1 6 5 5 5 (box_178) (box_181)

private theorem box_183 : Fills 10 8 9 17 0 20 15 :=
  @Fills.splitA 5 5 8 9 7 10 0 10 10 10 5 (box_177) (box_182)

private theorem box_184 : Fills 10 11 9 20 0 17 27 :=
  @Fills.splitB 10 3 8 9 3 17 0 0 17 12 15 (box_170) (box_183)

private theorem box_185 : Fills 10 11 11 22 0 25 25 :=
  @Fills.splitC 10 11 2 9 2 20 0 0 8 17 25 (box_167) (box_184)

private theorem box_186 : Fills 10 11 21 42 0 48 5 :=
  @Fills.splitC 10 11 10 11 20 22 0 0 23 25 5 (box_164) (box_185)

private theorem box_187 : Fills 10 6 10 12 0 32 12 :=
  @Fills.splitC 10 6 5 5 6 6 0 0 16 16 12 (box_157) (box_157)

private theorem box_188 : Fills 5 7 4 2 3 7 12 :=
  check_sound
    (Der.P 1 3 1 2 4 (Der.P 0 2 0 2 3 (Der.P 2 2 0 3 0 Der.W (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 0 3 0 Der.U (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 0 3 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_189 : Fills 5 7 4 3 2 4 15 :=
  check_sound
    (Der.P 1 3 1 0 8 (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 4 (Der.P 2 2 0 2 1 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_190 : Fills 10 7 4 5 0 11 27 :=
  @Fills.splitA 5 5 7 4 2 3 0 7 4 12 15 (box_188) (box_189)

private theorem box_191 : Fills 5 7 2 1 0 4 15 :=
  check_sound
    (Der.P 1 3 1 0 5 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U Der.W)) (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W)))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_192 : Fills 5 7 4 1 2 8 15 :=
  check_sound
    (Der.P 2 2 0 2 4 (Der.P 1 3 0 0 9 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 2 2 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 1 3 1 0 5 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U Der.W)) (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_193 : Fills 5 7 6 2 2 12 14 :=
  @Fills.splitC 5 7 2 4 1 1 0 2 4 8 14 (box_191) (box_192)

private theorem box_194 : Fills 10 7 6 4 0 24 28 :=
  @Fills.splitA 5 5 7 6 2 2 0 12 12 14 14 (box_193) (box_193)

private theorem box_195 : Fills 10 7 10 9 0 35 23 :=
  @Fills.splitC 10 7 4 6 5 4 0 0 11 24 23 (box_190) (box_194)

private theorem box_196 : Fills 10 13 10 21 0 23 35 :=
  @Fills.splitB 10 6 7 10 12 9 0 0 23 12 23 (box_187) (box_195)

private theorem box_197 : Fills 10 4 5 5 0 15 11 :=
  @Fills.splitA 5 5 4 5 2 3 0 9 6 5 6 (box_160) (box_174)

private theorem box_198 : Fills 4 4 6 2 3 9 4 :=
  check_sound
    (Der.P 2 3 1 2 4 (Der.P 1 2 0 2 2 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 4 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_199 : Fills 6 4 6 3 2 12 7 :=
  check_sound
    (Der.P 2 3 2 1 5 (Der.P 0 3 0 3 5 (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 0 3 0 3 6 (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W)) (Der.P 1 1 1 0 0 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_200 : Fills 10 4 6 5 0 21 11 :=
  @Fills.splitA 4 6 4 6 2 3 0 9 12 4 7 (box_198) (box_199)

private theorem box_201 : Fills 10 4 11 10 0 36 6 :=
  @Fills.splitC 10 4 5 6 5 5 0 0 15 21 6 (box_197) (box_200)

private theorem box_202 : Fills 5 5 4 2 1 7 9 :=
  check_sound
    (Der.P 0 2 1 3 3 (Der.P 1 2 0 0 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_203 : Fills 5 9 4 4 3 5 14 :=
  @Fills.splitB 5 4 5 4 2 2 2 1 5 5 9 (box_15.swap23) (box_202)

private theorem box_204 : Fills 5 4 4 1 1 6 10 :=
  check_sound
    (Der.P 0 2 0 3 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 2 0 0 4 (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_205 : Fills 5 9 4 3 4 4 19 :=
  @Fills.splitB 5 4 5 4 1 2 1 3 4 10 9 (box_204) (box_160.swap23)

private theorem box_206 : Fills 10 9 4 7 0 9 33 :=
  @Fills.splitA 5 5 9 4 4 3 0 5 4 14 19 (box_203) (box_205)

private theorem box_207 : Fills 5 4 7 0 2 15 10 :=
  check_sound
    (Der.P 2 3 0 2 5 (Der.P 0 2 0 2 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))) (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_208 : Fills 5 5 7 5 3 10 5 :=
  check_sound
    (Der.P 2 3 0 1 8 (Der.P 2 1 0 0 3 Der.U (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 1 2 2 0 3 (Der.P 0 2 1 2 1 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W (Der.P 0 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 1 3 0 (Der.P 2 2 0 2 2 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 1 2 0 (Der.P 0 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_209 : Fills 5 9 7 5 5 10 15 :=
  @Fills.splitB 5 4 5 7 0 5 2 3 10 10 5 (box_207) (box_208)

private theorem box_210 : Fills 10 9 7 10 0 20 30 :=
  @Fills.splitA 5 5 9 7 5 5 0 10 10 15 15 (box_209) (box_209)

private theorem box_211 : Fills 10 9 11 17 0 29 23 :=
  @Fills.splitC 10 9 4 7 7 10 0 0 9 20 23 (box_206) (box_210)

private theorem box_212 : Fills 10 13 11 27 0 19 29 :=
  @Fills.splitB 10 4 9 11 10 17 0 0 19 6 23 (box_201) (box_211)

private theorem box_213 : Fills 10 13 21 48 0 42 8 :=
  @Fills.splitC 10 13 10 11 21 27 0 0 23 19 8 (box_196) (box_212)

private theorem box_214 : Fills 10 24 21 90 0 0 13 :=
  @Fills.splitB 10 11 13 21 42 48 0 0 0 5 8 (box_186) (box_213)

private theorem box_215 : Fills 10 24 24 103 0 0 0 :=
  @Fills.splitC 10 24 3 21 13 90 0 0 0 0 0 (box_149) (box_214)

private theorem box_216 : Fills 5 6 4 2 0 7 13 :=
  check_sound
    (Der.P 0 2 2 2 4 (Der.P 1 3 1 0 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 1 3 0 0 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_217 : Fills 5 6 4 1 3 6 14 :=
  check_sound
    (Der.P 1 3 0 3 6 (Der.P 0 2 0 2 3 (Der.P 2 2 0 3 0 Der.W (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_218 : Fills 5 6 8 3 3 13 12 :=
  @Fills.splitC 5 6 4 4 2 1 0 3 7 6 12 (box_216) (box_217)

private theorem box_219 : Fills 5 6 4 2 0 9 10 :=
  check_sound
    (Der.P 1 3 1 0 5 (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_220 : Fills 5 6 4 1 3 8 11 :=
  check_sound
    (Der.P 1 2 0 2 3 (Der.P 0 2 0 4 1 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 3 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_221 : Fills 5 6 8 3 3 17 9 :=
  @Fills.splitC 5 6 4 4 2 1 0 3 9 8 9 (box_219) (box_220)

private theorem box_222 : Fills 10 6 8 6 0 30 21 :=
  @Fills.splitA 5 5 6 8 3 3 0 13 17 12 9 (box_218) (box_221)

private theorem box_223 : Fills 10 12 8 12 0 24 42 :=
  @Fills.splitB 10 6 6 8 6 6 0 0 24 21 21 (box_222) (box_222)

private theorem box_224 : Fills 5 6 4 2 2 8 9 :=
  check_sound
    (Der.P 1 3 0 2 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_225 : Fills 10 6 4 4 0 14 21 :=
  @Fills.splitA 5 5 6 4 2 2 0 6 8 12 9 (box_118) (box_224)

private theorem box_226 : Fills 10 6 6 6 0 21 19 :=
  @Fills.splitA 5 5 6 6 3 3 0 10 11 10 9 (box_123) (box_119.swap23)

private theorem box_227 : Fills 10 6 10 10 0 35 15 :=
  @Fills.splitC 10 6 4 6 4 6 0 0 14 21 15 (box_225) (box_226)

private theorem box_228 : Fills 5 6 4 1 1 7 15 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 2 0 4 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_229 : Fills 5 6 4 1 1 9 12 :=
  check_sound
    (Der.P 1 2 0 0 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 4 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_230 : Fills 10 6 4 2 0 16 27 :=
  @Fills.splitA 5 5 6 4 1 1 0 7 9 15 12 (box_228) (box_229)

private theorem box_231 : Fills 4 6 3 0 3 4 12 :=
  check_sound
    (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_232 : Fills 4 6 3 0 0 6 12 :=
  check_sound
    (Der.P 1 3 0 0 6 (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_233 : Fills 4 6 6 0 3 10 12 :=
  @Fills.splitC 4 6 3 3 0 0 3 0 4 6 12 (box_231) (box_232)

private theorem box_234 : Fills 6 6 2 2 0 3 15 :=
  check_sound
    (Der.P 1 2 1 0 4 (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_235 : Fills 6 6 4 1 0 11 16 :=
  check_sound
    (Der.P 1 3 0 0 9 (Der.P 0 3 0 4 6 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_236 : Fills 6 6 6 3 0 14 14 :=
  @Fills.splitC 6 6 2 4 2 1 0 0 3 11 14 (box_234) (box_235)

private theorem box_237 : Fills 10 6 6 3 0 24 26 :=
  @Fills.splitA 4 6 6 6 0 3 0 10 14 12 14 (box_233) (box_236)

private theorem box_238 : Fills 10 6 10 5 0 40 24 :=
  @Fills.splitC 10 6 4 6 2 3 0 0 16 24 24 (box_230) (box_237)

private theorem box_239 : Fills 10 12 10 15 0 30 39 :=
  @Fills.splitB 10 6 6 10 10 5 0 0 30 15 24 (box_227) (box_238)

private theorem box_240 : Fills 10 12 18 27 0 54 27 :=
  @Fills.splitC 10 12 8 10 12 15 0 0 24 30 27 (box_223) (box_239)

private theorem box_241 : Fills 10 24 18 54 0 27 54 :=
  @Fills.splitB 10 12 12 18 27 27 0 0 27 27 27 (box_240) (box_240)

private theorem box_242 : Fills 10 36 18 81 0 0 81 :=
  @Fills.splitB 10 12 24 18 27 54 0 0 0 27 54 (box_240) (box_241)

private theorem box_243 : Fills 10 36 36 162 0 0 0 :=
  @Fills.splitC 10 36 18 18 81 81 0 0 0 0 0 (box_242) (box_242)

private theorem box_244 : Fills 5 5 4 3 0 8 6 :=
  check_sound
    (Der.P 1 2 2 0 1 (Der.P 0 2 0 4 1 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_245 : Fills 5 9 4 4 1 7 12 :=
  @Fills.splitB 5 4 5 4 1 3 1 0 7 6 6 (box_204.swap23) (box_244)

private theorem box_246 : Fills 5 4 5 3 1 11 3 :=
  check_sound
    (Der.P 2 2 1 1 4 (Der.P 0 2 0 2 2 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 2 1 2 (Der.P 1 2 1 0 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_247 : Fills 5 5 5 0 1 14 10 :=
  check_sound
    (Der.P 2 2 0 0 6 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 2 1 0 0 3 Der.U (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_248 : Fills 5 9 5 3 2 11 13 :=
  @Fills.splitB 5 4 5 5 3 0 1 1 11 3 10 (box_246) (box_247)

private theorem box_249 : Fills 5 9 9 7 3 18 9 :=
  @Fills.splitC 5 9 4 5 4 3 1 2 7 11 9 (box_245) (box_248)

private theorem box_250 : Fills 5 5 4 0 1 11 10 :=
  check_sound
    (Der.P 2 2 0 0 6 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_251 : Fills 5 9 4 1 2 10 16 :=
  @Fills.splitB 5 4 5 4 1 0 1 1 10 6 10 (box_204.swap23) (box_250)

private theorem box_252 : Fills 5 4 5 3 0 11 4 :=
  check_sound
    (Der.P 2 2 2 0 3 (Der.P 0 2 1 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 1 2 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_253 : Fills 5 9 5 3 1 11 14 :=
  @Fills.splitB 5 4 5 5 3 0 0 1 11 4 10 (box_252) (box_247)

private theorem box_254 : Fills 5 9 9 4 3 21 13 :=
  @Fills.splitC 5 9 4 5 1 3 2 1 10 11 13 (box_251) (box_253)

private theorem box_255 : Fills 5 18 9 11 6 14 22 :=
  @Fills.splitB 5 9 9 9 7 4 3 3 14 9 13 (box_249) (box_254)

private theorem box_256 : Fills 5 5 4 2 0 9 8 :=
  check_sound
    (Der.P 1 2 1 0 3 (Der.P 0 2 0 3 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 2 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_257 : Fills 5 9 4 3 1 8 14 :=
  @Fills.splitB 5 4 5 4 1 2 1 0 8 6 8 (box_204.swap23) (box_256)

private theorem box_258 : Fills 5 9 9 6 2 19 11 :=
  @Fills.splitC 5 9 4 5 3 3 1 1 8 11 11 (box_257) (box_253)

private theorem box_259 : Fills 5 18 9 13 5 12 20 :=
  @Fills.splitB 5 9 9 9 6 7 2 3 12 11 9 (box_258) (box_249)

private theorem box_260 : Fills 5 18 18 24 11 26 9 :=
  @Fills.splitC 5 18 9 9 11 13 6 5 14 12 9 (box_255) (box_259)

private theorem box_261 : Fills 5 9 18 14 6 36 2 :=
  @Fills.splitC 5 9 9 9 7 7 3 3 18 18 2 (box_249) (box_249)

private theorem box_262 : Fills 5 5 4 3 1 7 6 :=
  check_sound
    (Der.P 1 2 1 1 2 (Der.P 0 2 0 4 1 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_263 : Fills 5 5 5 0 1 15 9 :=
  check_sound
    (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 2 0 0 7 (Der.P 0 2 0 4 0 (Der.P 2 1 0 0 2 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_264 : Fills 5 5 9 3 2 22 6 :=
  @Fills.splitC 5 5 4 5 3 0 1 1 7 15 6 (box_262) (box_263)

private theorem box_265 : Fills 5 10 9 6 4 19 12 :=
  @Fills.splitB 5 5 5 9 3 3 2 2 19 6 6 (box_264) (box_264)

private theorem box_266 : Fills 5 10 18 12 8 38 6 :=
  @Fills.splitC 5 10 9 9 6 6 4 4 19 19 6 (box_265) (box_265)

private theorem box_267 : Fills 5 19 18 26 14 24 8 :=
  @Fills.splitB 5 9 10 18 14 12 6 8 24 2 6 (box_261) (box_266)

private theorem box_268 : Fills 5 37 18 50 25 0 17 :=
  @Fills.splitB 5 18 19 18 24 26 11 14 0 9 8 (box_260) (box_267)

private theorem box_269 : Fills 5 9 4 1 0 9 21 :=
  check_sound
    (Der.P 1 4 0 0 10 (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 1 2 0 0 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 1 1 Der.U (Der.P 2 2 0 0 3 Der.W Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_270 : Fills 5 5 5 0 5 9 11 :=
  check_sound
    (Der.P 0 2 0 4 4 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_271 : Fills 5 9 5 3 5 6 19 :=
  @Fills.splitB 5 4 5 5 3 0 0 5 6 8 11 (box_244.swap23) (box_270)

private theorem box_272 : Fills 5 9 9 4 5 15 18 :=
  @Fills.splitC 5 9 4 5 1 3 0 5 9 6 18 (box_269) (box_271)

private theorem box_273 : Fills 5 4 4 1 1 7 9 :=
  check_sound
    (Der.P 0 2 0 3 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_274 : Fills 5 5 4 2 2 6 9 :=
  check_sound
    (Der.P 1 2 1 1 3 (Der.P 0 2 0 2 2 (Der.P 2 2 0 1 1 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_275 : Fills 5 9 4 3 3 5 18 :=
  @Fills.splitB 5 4 5 4 1 2 1 2 5 9 9 (box_273) (box_274)

private theorem box_276 : Fills 5 2 5 1 0 10 4 :=
  check_sound
    (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 1 0 0 Der.U Der.W)))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_277 : Fills 5 7 5 1 3 10 15 :=
  check_sound
    (Der.P 2 2 1 0 4 (Der.P 1 3 1 0 5 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U Der.W)) (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 1 3 0 0 9 (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 0 3 2 (Der.P 1 2 0 3 0 Der.W (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 2 2 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_278 : Fills 5 9 5 2 3 9 19 :=
  @Fills.splitB 5 2 7 5 1 1 0 3 9 4 15 (box_276) (box_277)

private theorem box_279 : Fills 5 9 9 5 6 14 16 :=
  @Fills.splitC 5 9 4 5 3 2 3 3 5 9 16 (box_275) (box_278)

private theorem box_280 : Fills 5 18 9 9 11 10 34 :=
  @Fills.splitB 5 9 9 9 4 5 5 6 10 18 16 (box_272) (box_279)

private theorem box_281 : Fills 5 4 5 0 2 10 10 :=
  check_sound
    (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 2 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 3 (Der.P 2 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 1 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_282 : Fills 5 9 5 0 5 10 22 :=
  @Fills.splitB 5 4 5 5 0 0 2 3 10 10 12 (box_281) (box_113)

private theorem box_283 : Fills 5 5 5 5 1 5 6 :=
  check_sound
    (Der.P 2 2 1 0 4 (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U Der.W))) (Der.P 1 2 1 1 3 (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))) (Der.P 0 2 0 0 4 (Der.P 2 1 0 1 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 1 0 0 Der.U (Der.P 0 1 1 0 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_284 : Fills 5 9 5 5 2 5 17 :=
  @Fills.splitB 5 4 5 5 0 5 1 1 5 11 6 (box_250.swap23) (box_283)

private theorem box_285 : Fills 5 9 10 5 7 15 17 :=
  @Fills.splitC 5 9 5 5 0 5 5 2 10 5 17 (box_282) (box_284)

private theorem box_286 : Fills 5 9 5 3 6 6 18 :=
  @Fills.splitB 5 4 5 5 3 0 1 5 6 7 11 (box_262.swap23) (box_270)

private theorem box_287 : Fills 5 9 10 5 9 15 16 :=
  @Fills.splitC 5 9 5 5 2 3 3 6 9 6 16 (box_278) (box_286)

private theorem box_288 : Fills 5 18 10 10 16 10 33 :=
  @Fills.splitB 5 9 9 10 5 5 7 9 10 17 16 (box_285) (box_287)

private theorem box_289 : Fills 5 18 19 19 27 20 24 :=
  @Fills.splitC 5 18 9 10 9 10 11 16 10 10 24 (box_280) (box_288)

private theorem box_290 : Fills 5 4 9 3 1 16 7 :=
  check_sound
    (Der.P 2 4 1 1 7 (Der.P 0 2 0 3 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 2 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_291 : Fills 5 6 4 0 0 10 15 :=
  check_sound
    (Der.P 1 2 0 0 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_292 : Fills 5 6 5 2 3 7 13 :=
  check_sound
    (Der.P 1 3 1 2 6 (Der.P 0 2 0 3 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U Der.W)) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 2 2 0 1 3 (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_293 : Fills 5 6 9 2 3 17 13 :=
  @Fills.splitC 5 6 4 5 0 2 0 3 10 7 13 (box_291) (box_292)

private theorem box_294 : Fills 5 10 9 5 4 14 20 :=
  @Fills.splitB 5 4 6 9 3 2 1 3 14 7 13 (box_290) (box_293)

private theorem box_295 : Fills 5 19 9 10 10 9 36 :=
  @Fills.splitB 5 9 10 9 5 5 6 4 9 16 20 (box_279) (box_294)

private theorem box_296 : Fills 5 5 4 1 1 7 12 :=
  check_sound
    (Der.P 1 2 0 0 6 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 1 1 0 0 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_297 : Fills 5 10 4 3 3 5 21 :=
  @Fills.splitB 5 5 5 4 2 1 2 1 5 9 12 (box_274) (box_296)

private theorem box_298 : Fills 5 5 6 1 3 11 11 :=
  check_sound
    (Der.P 1 2 0 0 6 (Der.P 2 3 0 0 6 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))))) (Der.P 2 3 0 3 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_299 : Fills 5 10 6 2 6 10 22 :=
  @Fills.splitB 5 5 5 6 1 1 3 3 10 11 11 (box_298) (box_298)

private theorem box_300 : Fills 5 10 10 5 9 15 19 :=
  @Fills.splitC 5 10 4 6 3 2 3 6 5 10 19 (box_297) (box_299)

private theorem box_301 : Fills 5 19 10 10 16 10 36 :=
  @Fills.splitB 5 9 10 10 5 5 7 9 10 17 19 (box_285) (box_300)

private theorem box_302 : Fills 5 19 19 20 26 19 26 :=
  @Fills.splitC 5 19 9 10 10 10 10 16 9 10 26 (box_295) (box_301)

private theorem box_303 : Fills 5 37 19 39 53 0 50 :=
  @Fills.splitB 5 18 19 19 19 20 27 26 0 24 26 (box_289) (box_302)

private theorem box_304 : Fills 5 5 4 1 2 6 12 :=
  check_sound
    (Der.P 1 2 0 2 4 (Der.P 0 2 0 2 2 (Der.P 2 2 0 1 1 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_305 : Fills 5 9 4 2 3 5 22 :=
  @Fills.splitB 5 4 5 4 1 1 1 2 5 10 12 (box_204) (box_304)

private theorem box_306 : Fills 5 9 5 3 3 6 21 :=
  @Fills.splitB 5 4 5 5 3 0 2 1 6 6 15 (box_174) (box_263.swap23)

private theorem box_307 : Fills 5 9 9 5 6 11 19 :=
  @Fills.splitC 5 9 4 5 2 3 3 3 5 6 19 (box_305) (box_306)

private theorem box_308 : Fills 5 9 4 1 1 7 24 :=
  @Fills.splitB 5 4 5 4 0 1 0 1 7 12 12 (box_171) (box_296)

private theorem box_309 : Fills 5 4 5 1 3 7 9 :=
  check_sound
    (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 1 4 (Der.P 1 2 0 2 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 2 0 Der.U (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_310 : Fills 5 5 5 0 2 8 15 :=
  check_sound
    (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 7 (Der.P 0 2 0 0 4 (Der.P 2 1 0 0 0 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 2 0 0 7 (Der.P 0 2 0 0 4 (Der.P 2 1 0 0 0 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_311 : Fills 5 9 5 1 5 7 24 :=
  @Fills.splitB 5 4 5 5 1 0 3 2 7 9 15 (box_309) (box_310)

private theorem box_312 : Fills 5 9 9 2 6 14 23 :=
  @Fills.splitC 5 9 4 5 1 1 1 5 7 7 23 (box_308) (box_311)

private theorem box_313 : Fills 5 18 9 7 12 9 42 :=
  @Fills.splitB 5 9 9 9 5 2 6 6 9 19 23 (box_307) (box_312)

private theorem box_314 : Fills 5 18 18 14 24 18 35 :=
  @Fills.splitC 5 18 9 9 7 7 12 12 9 9 35 (box_313) (box_313)

private theorem box_315 : Fills 5 9 18 10 12 22 14 :=
  @Fills.splitC 5 9 9 9 5 5 6 6 11 11 14 (box_307) (box_307)

private theorem box_316 : Fills 5 5 4 1 3 5 12 :=
  check_sound
    (Der.P 1 2 0 0 7 (Der.P 0 2 0 0 4 (Der.P 2 2 0 0 0 (Der.P 2 1 0 0 0 Der.U Der.U) (Der.P 2 1 0 0 0 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 0 4 (Der.P 2 2 0 2 0 (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 1 0 2 0 Der.U (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_317 : Fills 5 5 9 1 5 15 12 :=
  @Fills.splitC 5 5 4 5 1 0 3 2 5 10 12 (box_316) (box_153)

private theorem box_318 : Fills 5 10 9 4 7 12 23 :=
  @Fills.splitB 5 5 5 9 1 3 5 2 12 12 11 (box_317) (box_248.swap23)

private theorem box_319 : Fills 5 10 18 8 14 24 19 :=
  @Fills.splitC 5 10 9 9 4 4 7 7 12 12 19 (box_318) (box_318)

private theorem box_320 : Fills 5 19 18 18 26 14 33 :=
  @Fills.splitB 5 9 10 18 10 8 12 14 14 14 19 (box_315) (box_319)

private theorem box_321 : Fills 5 37 18 32 50 0 68 :=
  @Fills.splitB 5 18 19 18 14 18 24 26 0 35 33 (box_314) (box_320)

private theorem box_322 : Fills 5 2 9 0 2 22 4 :=
  check_sound
    (Der.P 2 4 0 0 12 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 0 2 0 1 2 (Der.P 2 1 0 1 0 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_323 : Fills 2 3 9 0 0 9 3 :=
  check_sound
    (Der.P 2 4 0 0 4 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_324 : Fills 2 8 4 0 4 4 6 :=
  check_sound
    (Der.P 1 4 0 2 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_325 : Fills 2 8 5 0 5 5 6 :=
  check_sound
    (Der.P 1 4 0 0 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 3 0 Der.W (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_326 : Fills 2 8 9 0 9 9 6 :=
  @Fills.splitC 2 8 4 5 0 0 4 5 4 5 6 (box_324) (box_325)

private theorem box_327 : Fills 2 11 9 0 9 9 9 :=
  @Fills.splitB 2 3 8 9 0 0 0 9 9 3 6 (box_323) (box_326)

private theorem box_328 : Fills 3 11 9 4 5 9 11 :=
  check_sound
    (Der.P 1 4 2 0 4 (Der.P 2 4 0 0 6 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W)))) (Der.P 2 4 0 2 6 (Der.P 1 3 0 2 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 1 3 0 3 3 (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_329 : Fills 5 11 9 4 5 18 20 :=
  @Fills.splitA 2 3 11 9 0 4 5 9 9 9 11 (box_327) (box_328)

private theorem box_330 : Fills 5 16 9 9 7 13 25 :=
  @Fills.splitB 5 5 11 9 5 4 2 5 13 5 20 (box_284.swap23) (box_329)

private theorem box_331 : Fills 5 18 9 9 9 13 29 :=
  @Fills.splitB 5 2 16 9 0 9 2 7 13 4 25 (box_322) (box_330)

private theorem box_332 : Fills 5 9 4 2 1 8 18 :=
  check_sound
    (Der.P 1 4 1 1 7 (Der.P 0 2 0 4 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))) (Der.P 1 2 0 0 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 2 1 3 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 1 1 Der.U (Der.P 2 2 0 0 3 Der.W Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_333 : Fills 5 4 6 0 2 14 9 :=
  check_sound
    (Der.P 0 2 0 5 4 (Der.P 2 3 0 0 3 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 2 3 0 0 6 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_334 : Fills 5 9 6 3 3 11 17 :=
  @Fills.splitB 5 4 5 6 0 3 2 1 11 9 8 (box_333) (box_130)

private theorem box_335 : Fills 5 9 10 5 4 19 15 :=
  @Fills.splitC 5 9 4 6 2 3 1 3 8 11 15 (box_332) (box_334)

private theorem box_336 : Fills 5 4 5 4 0 8 4 :=
  check_sound
    (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 2 2 0 2 (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 1 0 Der.U Der.U))) (Der.P 1 2 1 1 1 (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_337 : Fills 5 9 5 4 3 8 14 :=
  @Fills.splitB 5 4 5 5 4 0 0 3 8 4 10 (box_336) (box_113.swap23)

private theorem box_338 : Fills 5 9 10 8 6 16 10 :=
  @Fills.splitC 5 9 5 5 4 4 3 3 8 8 10 (box_337) (box_337)

private theorem box_339 : Fills 5 18 10 13 10 11 25 :=
  @Fills.splitB 5 9 9 10 5 8 4 6 11 15 10 (box_335) (box_338)

private theorem box_340 : Fills 5 18 19 22 19 24 16 :=
  @Fills.splitC 5 18 9 10 9 13 9 10 13 11 16 (box_331) (box_339)

private theorem box_341 : Fills 5 8 4 4 0 6 13 :=
  check_sound
    (Der.P 1 4 0 0 10 (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 0 2 2 2 1 (Der.P 2 2 1 1 1 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 2 2 1 1 2 (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_342 : Fills 3 8 5 3 2 4 8 :=
  check_sound
    (Der.P 1 4 2 0 4 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W))) (Der.P 1 2 0 2 2 (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 2 1 0 0 2 Der.U (Der.P 0 1 0 0 1 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 3 Der.W (Der.P 2 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_343 : Fills 5 8 5 3 2 9 14 :=
  @Fills.splitA 2 3 8 5 0 3 2 5 4 6 8 (box_325) (box_342)

private theorem box_344 : Fills 5 8 9 7 2 15 10 :=
  @Fills.splitC 5 8 4 5 4 3 0 2 6 9 10 (box_341) (box_343)

private theorem box_345 : Fills 5 10 9 7 4 15 14 :=
  @Fills.splitB 5 2 8 9 0 7 2 2 15 4 10 (box_322) (box_344)

private theorem box_346 : Fills 5 19 9 11 9 11 29 :=
  @Fills.splitB 5 9 10 9 4 7 5 4 11 15 14 (box_272.swap23) (box_345)

private theorem box_347 : Fills 2 9 5 1 5 4 6 :=
  check_sound
    (Der.P 1 4 0 0 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 2 2 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_348 : Fills 3 9 5 3 3 4 9 :=
  check_sound
    (Der.P 1 4 2 0 4 (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W))) (Der.P 2 2 0 1 3 (Der.P 1 2 0 0 3 Der.W (Der.P 1 1 0 1 0 Der.U Der.W)) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_349 : Fills 5 9 5 4 2 8 15 :=
  @Fills.splitA 2 3 9 5 1 3 2 4 4 6 9 (box_347) (box_348)

private theorem box_350 : Fills 5 9 10 8 4 16 11 :=
  @Fills.splitC 5 9 5 5 4 4 2 2 8 8 11 (box_349) (box_349)

private theorem box_351 : Fills 5 10 4 2 2 8 19 :=
  check_sound
    (Der.P 1 5 0 2 10 (Der.P 1 2 0 0 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 1 3 (Der.P 1 1 0 1 0 Der.U Der.W) (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 1 2 0 0 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_352 : Fills 5 5 6 0 4 14 10 :=
  check_sound
    (Der.P 2 3 0 2 7 (Der.P 2 1 0 0 3 Der.U (Der.P 1 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))) (Der.P 2 1 0 0 3 Der.U (Der.P 1 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 0 2 0 2 1 (Der.P 1 1 0 1 0 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_353 : Fills 5 10 6 3 5 11 18 :=
  @Fills.splitB 5 5 5 6 3 0 1 4 11 8 10 (box_130) (box_352)

private theorem box_354 : Fills 5 10 10 5 7 19 16 :=
  @Fills.splitC 5 10 4 6 2 3 2 5 8 11 16 (box_351) (box_353)

private theorem box_355 : Fills 5 19 10 13 11 11 27 :=
  @Fills.splitB 5 9 10 10 8 5 4 7 11 11 16 (box_350) (box_354)

private theorem box_356 : Fills 5 19 19 24 20 22 16 :=
  @Fills.splitC 5 19 9 10 11 13 9 11 11 11 16 (box_346) (box_355)

private theorem box_357 : Fills 5 37 19 46 39 0 32 :=
  @Fills.splitB 5 18 19 19 22 24 19 20 0 16 16 (box_340) (box_356)

private theorem box_358 : Fills 10 37 37 167 0 0 0 :=
  (@Fills.diag 5 5 37 18 19 50 17 25 46 7 22 (box_268) (box_303) (box_321) (box_357))

private theorem box_359 : Fills 4 4 4 0 1 7 8 :=
  check_sound
    (Der.P 2 2 0 0 4 (Der.P 1 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 5 (Der.P 0 1 0 0 2 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_360 : Fills 6 4 4 1 0 11 10 :=
  check_sound
    (Der.P 0 2 1 3 3 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 4 (Der.P 2 2 0 0 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_361 : Fills 10 4 4 1 0 18 18 :=
  @Fills.splitA 4 6 4 4 0 1 0 7 11 8 10 (box_359) (box_360)

private theorem box_362 : Fills 5 8 4 1 1 8 19 :=
  check_sound
    (Der.P 2 2 0 0 5 (Der.P 1 4 0 0 10 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 1 4 0 0 12 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 1 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W (Der.P 0 1 0 1 0 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_363 : Fills 5 8 4 1 1 9 17 :=
  check_sound
    (Der.P 1 4 0 0 10 (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 0 2 0 4 3 (Der.P 2 2 0 1 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_364 : Fills 10 8 4 2 0 17 36 :=
  @Fills.splitA 5 5 8 4 1 1 0 8 9 19 17 (box_362) (box_363)

private theorem box_365 : Fills 10 12 4 3 0 16 54 :=
  @Fills.splitB 10 4 8 4 1 2 0 0 16 18 36 (box_361) (box_364)

private theorem box_366 : Fills 10 24 4 6 0 13 108 :=
  @Fills.splitB 10 12 12 4 3 3 0 0 13 54 54 (box_365) (box_365)

private theorem box_367 : Fills 10 36 4 9 0 10 162 :=
  @Fills.splitB 10 12 24 4 3 6 0 0 10 54 108 (box_365) (box_366)

private theorem box_368 : Fills 10 72 4 18 0 1 324 :=
  @Fills.splitB 10 36 36 4 9 9 0 0 1 162 162 (box_367) (box_367)

private theorem box_369 : Fills 10 76 4 19 0 0 342 :=
  @Fills.splitB 10 4 72 4 1 18 0 0 0 18 324 (box_361) (box_368)

private theorem box_370 : Fills 5 8 2 0 2 4 19 :=
  check_sound
    (Der.P 1 4 0 0 12 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 2 2 (Der.P 1 2 0 1 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_371 : Fills 5 8 6 2 0 13 17 :=
  @Fills.splitB 5 4 4 6 0 2 0 0 13 10 7 (box_291.swap23) (box_216.swap23)

private theorem box_372 : Fills 5 8 8 2 2 17 17 :=
  @Fills.splitC 5 8 2 6 0 2 2 0 4 13 17 (box_370) (box_371)

private theorem box_373 : Fills 10 8 8 4 0 34 34 :=
  @Fills.splitA 5 5 8 8 2 2 0 17 17 17 17 (box_372) (box_372)

private theorem box_374 : Fills 10 12 8 6 0 32 51 :=
  @Fills.splitB 10 4 8 8 2 4 0 0 32 17 34 (box_364.swap23) (box_373)

private theorem box_375 : Fills 10 12 12 9 0 48 48 :=
  @Fills.splitC 10 12 4 8 3 6 0 0 16 32 48 (box_365) (box_374)

private theorem box_376 : Fills 10 24 12 18 0 39 96 :=
  @Fills.splitB 10 12 12 12 9 9 0 0 39 48 48 (box_375) (box_375)

private theorem box_377 : Fills 10 36 12 27 0 30 144 :=
  @Fills.splitB 10 12 24 12 9 18 0 0 30 48 96 (box_375) (box_376)

private theorem box_378 : Fills 10 24 24 36 0 78 78 :=
  @Fills.splitC 10 24 12 12 18 18 0 0 39 39 78 (box_376) (box_376)

private theorem box_379 : Fills 10 36 24 54 0 60 117 :=
  @Fills.splitB 10 12 24 24 18 36 0 0 60 39 78 (box_376.swap23) (box_378)

private theorem box_380 : Fills 10 36 36 81 0 90 90 :=
  @Fills.splitC 10 36 12 24 27 54 0 0 30 60 90 (box_377) (box_379)

private theorem box_381 : Fills 10 72 36 162 0 9 180 :=
  @Fills.splitB 10 36 36 36 81 81 0 0 9 90 90 (box_380) (box_380)

private theorem box_382 : Fills 10 72 72 324 0 18 18 :=
  @Fills.splitC 10 72 36 36 162 162 0 0 9 9 18 (box_381) (box_381)

private theorem box_383 : Fills 10 76 72 342 0 0 19 :=
  @Fills.splitB 10 4 72 72 18 324 0 0 0 1 18 (box_368.swap23) (box_382)

private theorem box_384 : Fills 10 76 76 361 0 0 0 :=
  @Fills.splitC 10 76 4 72 19 342 0 0 0 0 0 (box_369) (box_383)

private theorem box_385 : Fills 5 8 4 0 0 10 20 :=
  check_sound
    (Der.P 1 4 0 0 10 (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_386 : Fills 5 8 8 1 1 18 19 :=
  @Fills.splitC 5 8 4 4 0 1 0 1 10 8 19 (box_385) (box_362)

private theorem box_387 : Fills 5 10 8 2 4 17 21 :=
  @Fills.splitB 5 2 8 8 0 2 2 2 17 4 17 (box_370.swap23) (box_372)

private theorem box_388 : Fills 5 18 8 3 5 16 40 :=
  @Fills.splitB 5 8 10 8 1 2 1 4 16 19 21 (box_386) (box_387)

private theorem box_389 : Fills 5 8 2 0 0 5 20 :=
  check_sound
    (Der.P 1 4 0 0 10 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W)))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_390 : Fills 5 8 6 1 1 13 19 :=
  @Fills.splitC 5 8 2 4 0 1 0 1 5 8 19 (box_389) (box_362)

private theorem box_391 : Fills 5 8 10 1 1 23 19 :=
  @Fills.splitC 5 8 4 6 0 1 0 1 10 13 19 (box_385) (box_390)

private theorem box_392 : Fills 5 4 4 0 0 10 10 :=
  check_sound
    (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_393 : Fills 5 10 4 1 1 9 22 :=
  @Fills.splitB 5 4 6 4 0 1 0 1 9 10 12 (box_392) (box_229)

private theorem box_394 : Fills 5 6 6 2 0 12 13 :=
  check_sound
    (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 0 2 2 2 4 (Der.P 1 3 1 0 2 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 1 3 0 0 6 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_395 : Fills 5 10 6 4 2 10 19 :=
  @Fills.splitB 5 4 6 6 2 2 2 0 10 6 13 (box_118.swap23) (box_394)

private theorem box_396 : Fills 5 10 10 5 3 19 18 :=
  @Fills.splitC 5 10 4 6 1 4 1 2 9 10 18 (box_393) (box_395)

private theorem box_397 : Fills 5 18 10 6 4 18 37 :=
  @Fills.splitB 5 8 10 10 1 5 1 3 18 19 18 (box_391) (box_396)

private theorem box_398 : Fills 5 18 18 9 9 34 34 :=
  @Fills.splitC 5 18 8 10 3 6 5 4 16 18 34 (box_388) (box_397)

private theorem box_399 : Fills 5 3 8 0 3 19 6 :=
  check_sound
    (Der.P 2 4 0 3 7 (Der.P 0 2 0 2 3 (Der.P 2 2 0 3 0 Der.W (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 2 2 (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 1 0 Der.U (Der.P 0 1 0 0 1 Der.U Der.U))) (Der.P 1 1 0 1 0 Der.U Der.W))) (Der.P 0 2 0 4 3 (Der.P 2 2 0 0 2 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 4 (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_400 : Fills 5 9 8 2 3 17 19 :=
  @Fills.splitB 5 3 6 8 0 2 3 0 17 6 13 (box_399) (box_371.swap23)

private theorem box_401 : Fills 5 9 2 1 0 4 20 :=
  check_sound
    (Der.P 1 4 0 0 10 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 1 0 0 Der.U Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_402 : Fills 5 9 10 3 3 21 18 :=
  @Fills.splitC 5 9 2 8 1 2 0 3 4 17 18 (box_401) (box_400)

private theorem box_403 : Fills 5 9 18 5 6 38 16 :=
  @Fills.splitC 5 9 8 10 2 3 3 3 17 21 16 (box_400) (box_402)

private theorem box_404 : Fills 5 19 18 11 10 32 34 :=
  @Fills.splitB 5 9 10 18 5 6 6 4 32 16 18 (box_403) (box_397.swap23)

private theorem box_405 : Fills 5 37 18 20 19 23 68 :=
  @Fills.splitB 5 18 19 18 9 11 9 10 23 34 34 (box_398) (box_404)

private theorem box_406 : Fills 5 9 4 2 0 8 19 :=
  check_sound
    (Der.P 1 4 0 0 10 (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 1 2 0 0 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_407 : Fills 5 9 9 4 3 17 17 :=
  @Fills.splitC 5 9 4 5 2 2 0 3 8 9 17 (box_406) (box_278)

private theorem box_408 : Fills 5 19 9 7 6 14 38 :=
  @Fills.splitB 5 9 10 9 4 3 3 3 14 17 21 (box_407) (box_402.swap23)

private theorem box_409 : Fills 5 8 10 1 3 23 18 :=
  @Fills.splitC 5 8 2 8 0 1 2 1 4 19 18 (box_370) (box_386.swap23)

private theorem box_410 : Fills 5 3 10 1 3 23 5 :=
  check_sound
    (Der.P 2 5 0 3 10 (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)))))) (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_411 : Fills 5 11 10 2 4 22 24 :=
  @Fills.splitB 5 3 8 10 1 1 3 1 22 5 19 (box_410) (box_391)

private theorem box_412 : Fills 5 19 10 3 7 21 42 :=
  @Fills.splitB 5 8 11 10 1 2 3 4 21 18 24 (box_409) (box_411)

private theorem box_413 : Fills 5 19 19 10 13 35 35 :=
  @Fills.splitC 5 19 9 10 7 3 6 7 14 21 35 (box_408) (box_412)

private theorem box_414 : Fills 5 37 19 21 23 24 67 :=
  @Fills.splitB 5 18 19 19 11 10 10 13 24 32 35 (box_404.swap23) (box_413)

private theorem box_415 : Fills 5 37 37 41 42 47 47 :=
  @Fills.splitC 5 37 18 19 20 21 19 23 23 24 47 (box_405) (box_414)

private theorem box_416 : Fills 5 10 4 0 1 10 24 :=
  check_sound
    (Der.P 1 4 0 0 10 (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 1 2 0 0 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 1 0 0 4 Der.U (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 5 (Der.P 0 1 0 2 0 Der.U Der.W) (Der.P 0 1 0 2 0 Der.U Der.W)) (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 2 0 2 1 (Der.P 1 1 0 0 1 Der.U Der.U) (Der.P 1 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_417 : Fills 5 10 6 2 2 12 22 :=
  @Fills.splitB 5 4 6 6 0 2 2 0 12 9 13 (box_333) (box_394)

private theorem box_418 : Fills 5 10 10 2 3 22 22 :=
  @Fills.splitC 5 10 4 6 0 2 1 2 10 12 22 (box_416) (box_417)

private theorem box_419 : Fills 5 19 10 5 6 19 40 :=
  @Fills.splitB 5 9 10 10 3 2 3 3 19 18 22 (box_402) (box_418)

private theorem box_420 : Fills 5 19 19 12 12 33 33 :=
  @Fills.splitC 5 19 9 10 7 5 6 6 14 19 33 (box_408) (box_419)

private theorem box_421 : Fills 5 19 37 23 22 65 22 :=
  @Fills.splitC 5 19 18 19 11 12 10 12 32 33 22 (box_404) (box_420)

private theorem box_422 : Fills 5 5 8 4 0 16 7 :=
  check_sound
    (Der.P 2 4 2 0 8 (Der.P 1 2 0 0 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W)))) (Der.P 1 2 0 0 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_423 : Fills 5 6 8 0 0 20 15 :=
  @Fills.splitC 5 6 4 4 0 0 0 0 10 10 15 (box_291) (box_291)

private theorem box_424 : Fills 5 11 8 4 0 16 22 :=
  @Fills.splitB 5 5 6 8 4 0 0 0 16 7 15 (box_422) (box_423)

private theorem box_425 : Fills 5 7 10 3 4 20 13 :=
  @Fills.splitC 5 7 4 6 1 2 2 2 8 12 13 (box_192) (box_193)

private theorem box_426 : Fills 5 11 10 4 5 19 22 :=
  @Fills.splitB 5 4 7 10 1 3 1 4 19 9 13 (box_393.swap23) (box_425)

private theorem box_427 : Fills 5 11 18 8 5 35 18 :=
  @Fills.splitC 5 11 8 10 4 4 0 5 16 19 18 (box_424) (box_426)

private theorem box_428 : Fills 5 21 18 14 9 29 36 :=
  @Fills.splitB 5 10 11 18 6 8 4 5 29 18 18 (box_397.swap23) (box_427)

private theorem box_429 : Fills 5 6 5 3 0 8 12 :=
  check_sound
    (Der.P 1 2 1 0 4 (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 1 0 0 Der.U Der.W))) (Der.P 2 2 0 0 5 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 2 4 (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 1 0 2 (Der.P 2 1 1 0 0 Der.U Der.W) (Der.P 2 1 1 0 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_430 : Fills 5 6 9 3 0 18 12 :=
  @Fills.splitC 5 6 4 5 0 3 0 0 10 8 12 (box_291) (box_429)

private theorem box_431 : Fills 5 11 9 5 3 16 21 :=
  @Fills.splitB 5 5 6 9 2 3 3 0 16 9 12 (box_278.swap23) (box_430)

private theorem box_432 : Fills 5 11 19 7 7 38 19 :=
  @Fills.splitC 5 11 9 10 5 2 3 4 16 22 19 (box_431) (box_411)

private theorem box_433 : Fills 5 21 19 10 14 35 40 :=
  @Fills.splitB 5 10 11 19 3 7 7 7 35 21 19 (box_412.swap23) (box_432)

private theorem box_434 : Fills 5 21 37 24 23 64 26 :=
  @Fills.splitC 5 21 18 19 14 10 9 14 29 35 26 (box_428) (box_433)

private theorem box_435 : Fills 5 40 37 47 45 41 48 :=
  @Fills.splitB 5 19 21 37 23 24 22 23 41 22 26 (box_421) (box_434)

private theorem box_436 : Fills 5 77 37 88 87 0 95 :=
  @Fills.splitB 5 37 40 37 41 47 42 45 0 47 48 (box_415) (box_435)

private theorem box_437 : Fills 5 37 40 45 46 50 43 :=
  @Fills.splitC 5 37 19 21 21 24 23 23 24 26 43 (box_414) (box_434.swap23)

private theorem box_438 : Fills 5 4 4 1 1 8 8 :=
  check_sound
    (Der.P 0 2 0 3 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 1 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 1 2 0 0 3 (Der.P 2 2 0 0 3 Der.W Der.W) (Der.P 2 2 0 0 4 (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)) (Der.P 0 1 0 0 1 Der.U (Der.P 1 1 0 1 0 Der.U Der.U)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_439 : Fills 5 10 4 3 1 6 21 :=
  @Fills.splitB 5 4 6 4 1 2 1 0 6 8 13 (box_438) (box_216)

private theorem box_440 : Fills 5 10 6 2 0 13 22 :=
  @Fills.splitB 5 4 6 6 0 2 0 0 13 10 12 (box_291.swap23) (box_394.swap23)

private theorem box_441 : Fills 5 10 10 5 1 19 19 :=
  @Fills.splitC 5 10 4 6 3 2 1 0 6 13 19 (box_439) (box_440)

private theorem box_442 : Fills 5 10 19 8 4 37 16 :=
  @Fills.splitC 5 10 9 10 3 5 3 1 18 19 16 (box_402.swap23) (box_441)

private theorem box_443 : Fills 5 20 19 11 11 34 37 :=
  @Fills.splitB 5 10 10 19 8 3 4 7 34 16 21 (box_442) (box_412.swap23)

private theorem box_444 : Fills 5 10 19 6 9 39 17 :=
  @Fills.splitC 5 10 8 11 2 4 4 5 17 22 17 (box_387) (box_426.swap23)

private theorem box_445 : Fills 5 20 19 14 13 31 33 :=
  @Fills.splitB 5 10 10 19 8 6 4 9 31 16 17 (box_442) (box_444)

private theorem box_446 : Fills 5 40 19 25 24 20 70 :=
  @Fills.splitB 5 20 20 19 11 14 11 13 20 37 33 (box_443) (box_445)

private theorem box_447 : Fills 5 7 4 2 0 8 14 :=
  check_sound
    (Der.P 1 3 2 0 4 (Der.P 0 2 0 4 2 (Der.P 2 2 0 1 2 (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 2 2 1 0 2 (Der.P 1 1 1 0 0 Der.U Der.W) (Der.P 1 1 1 0 0 Der.U Der.W))) (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_448 : Fills 5 7 10 4 2 20 12 :=
  @Fills.splitC 5 7 4 6 2 2 0 2 8 12 12 (box_447) (box_193)

private theorem box_449 : Fills 5 13 10 6 2 18 25 :=
  @Fills.splitB 5 6 7 10 2 4 0 2 18 13 12 (box_440.swap23) (box_448)

private theorem box_450 : Fills 5 3 11 2 3 24 4 :=
  check_sound
    (Der.P 2 5 1 0 13 (Der.P 2 2 0 0 6 (Der.P 0 2 0 2 3 (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))) (Der.P 2 3 0 3 4 (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))))) (Der.P 0 2 1 2 2 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_451 : Fills 5 10 2 0 0 5 25 :=
  check_sound
    (Der.P 1 4 0 0 10 (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W)) (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_452 : Fills 5 10 3 0 3 6 25 :=
  check_sound
    (Der.P 1 5 0 3 10 (Der.P 1 2 0 0 6 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 2 2 (Der.P 2 1 0 2 0 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U Der.U))) (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 2 Der.U (Der.P 1 1 0 1 0 Der.U (Der.P 2 1 0 0 2 Der.U Der.U)))))) (Der.P 1 2 0 0 6 (Der.P 0 2 0 3 2 (Der.P 2 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 1 0 0 1 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))) (Der.P 0 2 0 3 3 (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 1 Der.U (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 1 0 0 1 Der.U (Der.P 1 1 0 0 2 Der.U (Der.P 0 1 0 0 2 Der.U (Der.P 2 1 0 0 1 Der.U Der.U)))))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_453 : Fills 5 10 5 0 3 11 25 :=
  @Fills.splitC 5 10 2 3 0 0 0 3 5 6 25 (box_451) (box_452)

private theorem box_454 : Fills 5 6 6 0 0 15 15 :=
  check_sound
    (Der.P 2 2 0 0 5 (Der.P 1 2 0 0 5 (Der.P 0 2 0 2 2 (Der.P 2 1 0 0 1 Der.U Der.U) Der.W) (Der.P 0 2 0 2 4 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 3 Der.W Der.W))) (Der.P 1 2 0 0 5 (Der.P 0 2 0 4 2 (Der.P 2 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 2 2 0 0 3 Der.W Der.W)) (Der.P 0 2 0 4 4 (Der.P 2 2 0 0 2 (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U)) (Der.P 1 2 0 0 2 (Der.P 2 1 0 0 1 Der.U Der.U) (Der.P 2 1 0 0 1 Der.U Der.U))) (Der.P 2 2 0 0 3 (Der.P 1 2 0 0 3 Der.W Der.W) (Der.P 1 2 0 0 3 Der.W Der.W)))))
    _ _ _ _ _ _ _ (by decide +kernel)

private theorem box_455 : Fills 5 10 6 0 0 15 25 :=
  @Fills.splitB 5 4 6 6 0 0 0 0 15 10 15 (box_291.swap23) (box_454)

private theorem box_456 : Fills 5 10 11 0 3 26 25 :=
  @Fills.splitC 5 10 5 6 0 0 3 0 11 15 25 (box_453) (box_455)

private theorem box_457 : Fills 5 13 11 2 6 24 29 :=
  @Fills.splitB 5 3 10 11 2 0 3 3 24 4 25 (box_450) (box_456)

private theorem box_458 : Fills 5 13 21 8 8 42 23 :=
  @Fills.splitC 5 13 10 11 6 2 2 6 18 24 23 (box_449) (box_457)

private theorem box_459 : Fills 5 14 10 3 5 21 30 :=
  @Fills.splitB 5 6 8 10 2 1 2 3 21 12 18 (box_417.swap23) (box_409)

private theorem box_460 : Fills 5 6 11 3 0 23 12 :=
  @Fills.splitC 5 6 5 6 3 0 0 0 8 15 12 (box_429) (box_454)

private theorem box_461 : Fills 5 8 7 2 4 14 16 :=
  @Fills.splitB 5 4 4 7 1 1 2 2 14 8 8 (box_192.swap23) (box_192.swap23)

private theorem box_462 : Fills 5 8 11 3 5 23 15 :=
  @Fills.splitC 5 8 4 7 1 2 1 4 9 14 15 (box_363) (box_461)

private theorem box_463 : Fills 5 14 11 6 5 20 27 :=
  @Fills.splitB 5 6 8 11 3 3 0 5 20 12 15 (box_460) (box_462)

private theorem box_464 : Fills 5 14 21 9 10 41 24 :=
  @Fills.splitC 5 14 10 11 3 6 5 5 21 20 24 (box_459) (box_463)

private theorem box_465 : Fills 5 27 21 17 18 33 47 :=
  @Fills.splitB 5 13 14 21 8 9 8 10 33 23 24 (box_458) (box_464)

private theorem box_466 : Fills 5 40 21 25 26 25 70 :=
  @Fills.splitB 5 13 27 21 8 17 8 18 25 23 47 (box_458) (box_465)

private theorem box_467 : Fills 5 40 40 50 50 45 45 :=
  @Fills.splitC 5 40 19 21 25 25 24 26 20 25 45 (box_446) (box_466)

private theorem box_468 : Fills 5 77 40 95 96 0 88 :=
  @Fills.splitB 5 37 40 40 45 50 46 50 0 43 45 (box_437) (box_467)

private theorem box_469 : Fills 5 77 77 183 183 0 0 :=
  @Fills.splitC 5 77 37 40 88 95 87 96 0 0 0 (box_436) (box_468)

private theorem box_470 : Fills 10 77 77 366 0 0 0 :=
  @Fills.splitA 5 5 77 77 183 183 0 0 0 0 0 (box_469) (box_469)


theorem finiteWitnesses : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro m hm
  change m ∈ ([11, 12, 13, 16, 17, 23, 24, 36, 37, 76, 77] : List ℕ) at hm
  simp at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fills_iff_spans.mp (box_11)
  · exact fills_iff_spans.mp (box_30)
  · exact fills_iff_spans.mp (box_60)
  · exact fills_iff_spans.mp (box_65)
  · exact fills_iff_spans.mp (box_112)
  · exact fills_iff_spans.mp (box_142)
  · exact fills_iff_spans.mp (box_215)
  · exact fills_iff_spans.mp (box_243)
  · exact fills_iff_spans.mp (box_358)
  · exact fills_iff_spans.mp (box_384)
  · exact fills_iff_spans.mp (box_470)

end OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1.finiteWitnesses
