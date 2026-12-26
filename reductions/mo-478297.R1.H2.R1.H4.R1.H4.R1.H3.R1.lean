import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1

open scoped InnerProductSpace ENNReal
open ContinuousLinearMap Filter

noncomputable section

/-- Hilbert ultrapower of a coordinate action. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ω : Ultrafilter ℕ),
  let O := E →L[ℂ] E
  let Q := lp (fun _ : ℕ => O) ∞
  ∀ (c : O → Q), (∀ a n, c a n = a) →
  ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U) (_ : CompleteSpace U)
    (ρ : Q →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U),
    (∀ a ξ, ρ (c a) (J ξ) = J (a ξ)) ∧
    (∀ a ξ η, Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ)) ∧
    ∀ a d, 0 ≤ d → (∀ᶠ n in (ω : Filter ℕ), ‖a n‖ ≤ d) → ‖ρ a‖ ≤ d

/-- Free position of a conjugated constant copy, expressed through the limits of moments. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (ω : Ultrafilter ℕ), (ω : Filter ℕ) ≤ cofinite →
  let O := E →L[ℂ] E
  ∀ (P R : StarSubalgebra ℂ O) (F : ℕ → StarSubalgebra ℂ O) (Ω : E),
    ‖Ω‖ = 1 → (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ | ∃ x ∈ P, ξ = x Ω} → Set.centralizer (Set.centralizer (P : Set O)) = P → R ≤ P →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set O))) = R →
    (∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ z : ℂ, x = z • (1 : O)) →
    ∃ u : lp (fun _ : ℕ => O) ∞, (∀ n, u n ∈ R ∧ star (u n) * u n = 1 ∧ u n * star (u n) = 1) ∧
    ∀ l : List (Bool × O), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ R) ∧ (a.1 = false → a.2 ∈ P) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      Tendsto (fun n => ⟪(l.map (fun a => if a.1 then u n * a.2 * star (u n) else a.2)).prod Ω, Ω⟫_ℂ)
        (ω : Filter ℕ) (nhds 0)

/-- Cyclic tracial realization of the constant and conjugated copies, with norm-controlled lifts. -/
def H3 : Prop :=
  ∀ (E U : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] (ω : Ultrafilter ℕ),
    (ω : Filter ℕ) ≤ cofinite →
  let O := E →L[ℂ] E
  let Q := lp (fun _ : ℕ => O) ∞
  ∀ (ρ : Q →⋆ₙₐ[ℂ] (U →L[ℂ] U)) (J : E →ₗᵢ[ℂ] U) (c : O → Q), (∀ a n, c a n = a) →
    (∀ a ξ η, Tendsto (fun n => ⟪a n ξ, η⟫_ℂ) (ω : Filter ℕ) (nhds ⟪ρ a (J ξ), J η⟫_ℂ)) →
    ∀ (P R : StarSubalgebra ℂ O) (Ω : E) (u : Q),
    ‖Ω‖ = 1 → (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ | ∃ x ∈ P, ξ = x Ω} → R ≤ P →
    Set.centralizer (Set.centralizer (P : Set O)) = P →
    Set.centralizer (Set.centralizer (R : Set O)) = R →
    (∀ n, u n ∈ R ∧ star (u n) * u n = 1 ∧ u n * star (u n) = 1) →
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B) (_ : CompleteSpace B),
    let T := B →L[ℂ] B
    ∃ (L D A : StarSubalgebra ℂ T) (V : E →ₗᵢ[ℂ] B) (W : B →ₗᵢ[ℂ] U)
      (π : P ≃⋆ₐ[ℂ] A) (σ : R ≃⋆ₐ[ℂ] D),
    let p := fun (a : Q) (b : T) => ∀ ξ, ρ a (W ξ) = W (b ξ)
    (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) (V Ω), V Ω⟫_ℂ = ⟪(y * x) (V Ω), V Ω⟫_ℂ) ∧
    Dense {ξ | ∃ x ∈ L, ξ = x (V Ω)} ∧ Set.centralizer (Set.centralizer ((D : Set T) ∪ A)) = L ∧
    Set.centralizer (Set.centralizer (A : Set T)) = A ∧ (∀ ξ, W (V ξ) = J ξ) ∧
    (∀ x : P, p (c x.1) (π x).1) ∧ (∀ x : R, p (u * c x.1 * star u) (σ x).1) ∧
    (∀ s : Set R, Set.centralizer (Set.centralizer (Subtype.val '' s : Set O)) = R →
      Set.centralizer (Set.centralizer ((fun x => (σ x).1) '' s : Set T)) = D) ∧
    ∀ x ∈ L, ∀ ε : ℝ, 0 < ε → ∃ a : Q, (∀ n, a n ∈ P ∧ ‖a n‖ ≤ ‖x‖ + ε) ∧
      p a x ∧ p (star a) (star x)

/-- A diffuse matrix tower supplies projections of prescribed normalized trace. -/
def H4 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
  let O := E →L[ℂ] E
  ∀ (R : StarSubalgebra ℂ O) (F : ℕ → StarSubalgebra ℂ O) (Ω : E),
    ‖Ω‖ = 1 → (∀ x ∈ R, ∀ y ∈ R, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set O))) = R →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ f ∈ R, IsStarProjection f ∧ ⟪f Ω, Ω⟫_ℂ = (t : ℂ)

section Helpers

variable {B U : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]

private theorem compression_bound (W : B →ₗᵢ[ℂ] U) (a T : U →L[ℂ] U) (b : B →L[ℂ] B)
    (h : ∀ ξ, a (W ξ) = W (b ξ)) (hs : ∀ ξ, star a (W ξ) = W (star b ξ)) :
    let C := W.toContinuousLinearMap.adjoint.comp (T.comp W.toContinuousLinearMap)
    ‖C * b - b * C‖ ≤ ‖T * a - a * T‖ := by
  let I := W.toContinuousLinearMap
  let C := I.adjoint.comp (T.comp I)
  change ‖C * b - b * C‖ ≤ ‖T * a - a * T‖
  have hs' : (star a).comp I = I.comp (star b) := by
    ext ξ
    exact hs ξ
  have ha : I.adjoint.comp a = b.comp I.adjoint := by
    simpa only [adjoint_comp, star_eq_adjoint, adjoint_adjoint] using congrArg adjoint hs'
  have he : C * b - b * C = I.adjoint.comp ((T * a - a * T).comp I) := by
    ext ξ
    have ha' (v : U) : I.adjoint (a v) = b (I.adjoint v) := DFunLike.congr_fun ha v
    change I.adjoint (T (W (b ξ))) - b (I.adjoint (T (W ξ))) =
      I.adjoint (T (a (W ξ)) - a (T (W ξ)))
    rw [map_sub, h ξ, ha']
  have hi : ‖I‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun ξ => by
    change ‖W ξ‖ ≤ 1 * ‖ξ‖
    rw [W.norm_map, one_mul]
  have hj : ‖I.adjoint‖ ≤ 1 := by rwa [adjoint.norm_map]
  rw [he]
  exact (opNorm_comp_le _ _).trans <| (mul_le_mul
    hj ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hi))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 E _ _ _ _ P R F Ω m δ S hΩ htr hcyc hP hRP hF hFm hR hirr hS hm hδ hcorner
  let O := E →L[ℂ] E
  let Q := lp (fun _ : ℕ => O) ∞
  let c : O → Q := fun x => ⟨fun _ => x, memℓp_infty ⟨‖x‖, by rintro _ ⟨_, rfl⟩; rfl⟩⟩
  have hc (x : O) (n : ℕ) : c x n = x := rfl
  let ω := hyperfilter ℕ
  have hω : (ω : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  obtain ⟨U, _, _, _, ρ, J, hcact, hlim, hnorm⟩ := h1 E ω c hc
  obtain ⟨u, hu, hfree⟩ := h2 E ω hω P R F Ω hΩ htr hcyc hP hRP hF hFm hR hirr
  have hRR : Set.centralizer (Set.centralizer (R : Set O)) = R := by
    rw [← hR, Set.centralizer_centralizer_centralizer]
  obtain ⟨B, _, _, _, L, D, A, V, W, π, σ, htr', hcyc', hL, hA, hWV, hπ, hσ, hnormal, hLP⟩ :=
    h3 E U ω hω ρ J c hc hlim P R Ω u hΩ htr hcyc hRP hP hRR hu
  let act := fun (a : Q) (b : B →L[ℂ] B) => ∀ ξ, ρ a (W ξ) = W (b ξ)
  let conj := fun x : O => u * c x * star u
  have hconj (x : O) (n : ℕ) : conj x n = u n * x * star (u n) := rfl
  have hconjstar (x : O) : star (conj x) = conj (star x) := by
    apply Subtype.ext
    funext n
    change star (u n * x * star (u n)) = u n * star x * star (u n)
    simp [star_mul, mul_assoc]
  have hmul {a a' : Q} {b b' : B →L[ℂ] B} (h : act a b) (h' : act a' b') :
      act (a * a') (b * b') := by
    intro ξ
    change ρ (a * a') (W ξ) = W (b (b' ξ))
    rw [map_mul]
    change ρ a (ρ a' (W ξ)) = W (b (b' ξ))
    rw [h', h]
  have hmoment {a : Q} {b : B →L[ℂ] B} (h : act a b) :
      Tendsto (fun n => ⟪a n Ω, Ω⟫_ℂ) (ω : Filter ℕ) (nhds ⟪b (V Ω), V Ω⟫_ℂ) := by
    have ht := hlim a Ω Ω
    rwa [← hWV Ω, h, W.inner_map_map] at ht
  have hconjtrace {x : O} (hx : x ∈ R) (n : ℕ) :
      ⟪conj x n Ω, Ω⟫_ℂ = ⟪x Ω, Ω⟫_ℂ := by
    rw [hconj, htr _ (P.mul_mem (hRP (hu n).1) (hRP hx)) _
      (star_mem (hRP (hu n).1)), ← mul_assoc, (hu n).2.1, one_mul]
  have htrσ (x : R) : ⟪(σ x).1 (V Ω), V Ω⟫_ℂ = ⟪x.1 Ω, Ω⟫_ℂ :=
    tendsto_nhds_unique (hmoment (hσ x)) (tendsto_const_nhds.congr fun n => (hconjtrace x.2 n).symm)
  have htrπ (x : P) : ⟪(π x).1 (V Ω), V Ω⟫_ℂ = ⟪x.1 Ω, Ω⟫_ℂ :=
    tendsto_nhds_unique (hmoment (hπ x)) tendsto_const_nhds
  have hFR (j : ℕ) : F j ≤ R := by
    intro x hx
    change x ∈ (R : Set O)
    rw [← hR]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨j, hx⟩)
  let τ := D.subtype.comp σ.toStarAlgHom
  let F' := fun j => ((F j).comap R.subtype).map τ
  have hF' : Monotone F' := fun i j hij =>
    StarSubalgebra.map_mono (StarSubalgebra.comap_mono (hF hij))
  have hF'm (j : ℕ) : ∃ k, j ≤ k ∧ Nonempty (F' j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ) := by
    obtain ⟨k, hjk, ⟨g⟩⟩ := hFm j
    let i : F j →⋆ₐ[ℂ] R := (F j).subtype.codRestrict R fun x => hFR j x.2
    let f : F j →⋆ₐ[ℂ] F' j := (τ.comp i).codRestrict _ fun x =>
      StarSubalgebra.mem_map.mpr ⟨i x, x.2, rfl⟩
    have hinj : Function.Injective f := by
      intro x y h
      have hxy : σ (i x) = σ (i y) := Subtype.ext (congrArg (fun v : F' j => (v : B →L[ℂ] B)) h)
      exact Subtype.ext (congrArg (fun v : R => (v : O)) (σ.injective hxy))
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨x, hx, hy⟩ := StarSubalgebra.mem_map.mp y.2
      exact ⟨⟨x.1, hx⟩, Subtype.ext hy⟩
    exact ⟨k, hjk, ⟨(StarAlgEquiv.ofBijective f ⟨hinj, hsurj⟩).symm.trans g⟩⟩
  have hD : Set.centralizer (Set.centralizer (⋃ j, (F' j : Set (B →L[ℂ] B)))) = D := by
    let X : Set R := ⋃ j, ((F j).comap R.subtype : Set R)
    have hX : Subtype.val '' X = ⋃ j, (F j : Set O) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨j, hj⟩
      · intro hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
        exact ⟨⟨x, hFR j hj⟩, Set.mem_iUnion.mpr ⟨j, hj⟩, rfl⟩
    have hY : (fun x => (σ x).1) '' X = ⋃ j, (F' j : Set (B →L[ℂ] B)) := by
      simp only [X, F', StarSubalgebra.coe_map, Set.image_iUnion]
      rfl
    rw [← hY]
    exact hnormal X (by rwa [hX])
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let r : ℝ := 1 / (2 * (m : ℝ))
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨f, hfR, hf, hftr⟩ := h4 E R F Ω hΩ
    (fun x hx y hy => htr x (hRP hx) y (hRP hy)) hF hFm hR r hrpos.le hrle
  let fR : R := ⟨f, hfR⟩
  let e : B →L[ℂ] B := (σ fR).1
  have hfRproj : IsStarProjection fR := ⟨Subtype.ext hf.isIdempotentElem, Subtype.ext hf.isSelfAdjoint.star_eq⟩
  have he : IsStarProjection e := hfRproj.map τ
  have hetr : ⟪e (V Ω), V Ω⟫_ℂ = 1 / ((2 * m : ℕ) : ℂ) := by
    rw [show e = (σ fR).1 from rfl, htrσ, show fR.1 = f from rfl, hftr]
    simp [r, Nat.cast_mul]
  have hfe : act (conj f) e := hσ fR
  have hfe' : act (star (conj f)) (star e) := by
    rw [hconjstar]
    have hs : (σ (star fR)).1 = star e := congrArg Subtype.val (map_star σ fR)
    rw [← hs]
    exact hσ (star fR)
  let T := ρ (c S)
  let G := W.toContinuousLinearMap.adjoint.comp (T.comp W.toContinuousLinearMap)
  refine ⟨B, ‹_›, ‹_›, ‹_›, L, D, A, F', G, e, V, π.toStarAlgHom,
    htr', hcyc', hL, hF', hF'm, hD, hA, ?_, ?_, (σ fR).2, he, hetr, ?_, ?_, ?_⟩
  · intro l hne hchain hcenter
    let letter : Bool × O → Q := fun a => if a.1 then conj a.2 else c a.2
    let Good := fun b : Bool × O =>
      (b.1 = true → b.2 ∈ R) ∧ (b.1 = false → b.2 ∈ P) ∧ ⟪b.2 Ω, Ω⟫_ℂ = 0
    let Related := fun (a : Bool × (B →L[ℂ] B)) (b : Bool × O) => a.1 = b.1 ∧ act (letter b) a.2
    have hLift : ∀ a ∈ l, ∃ b, Good b ∧ Related a b := by
      rintro ⟨a, x⟩ hx
      obtain ⟨hDx, hAx, hzero⟩ := hcenter (a, x) hx
      cases a with
      | false =>
        let p := π.symm ⟨x, hAx rfl⟩
        have hp : (π p).1 = x := congrArg Subtype.val (π.apply_symm_apply ⟨x, hAx rfl⟩)
        refine ⟨(false, p.1), ⟨by simp, fun _ => p.2, ?_⟩, rfl, ?_⟩
        · simpa only [← htrπ p, hp] using hzero
        · simpa only [letter, Bool.false_eq_true, if_false, hp] using hπ p
      | true =>
        let p := σ.symm ⟨x, hDx rfl⟩
        have hp : (σ p).1 = x := congrArg Subtype.val (σ.apply_symm_apply ⟨x, hDx rfl⟩)
        refine ⟨(true, p.1), ⟨fun _ => p.2, by simp, ?_⟩, rfl, ?_⟩
        · simpa only [← htrσ p, hp] using hzero
        · simpa only [letter, if_true, hp] using hσ p
    have hex : ∃ k : List (Bool × O), (∀ b ∈ k, Good b) ∧ List.Forall₂ Related l k := by
      clear hne hchain hcenter
      induction l with
      | nil => exact ⟨[], by simp, .nil⟩
      | cons a l ih =>
        obtain ⟨b, hb, hab⟩ := hLift a (by simp)
        obtain ⟨k, hk, hlk⟩ := ih (fun d hd => hLift d (List.mem_cons_of_mem a hd))
        exact ⟨b :: k, List.forall_mem_cons.mpr ⟨hb, hk⟩, .cons hab hlk⟩
    obtain ⟨k, hk, hlk⟩ := hex
    have htags : ∀ {l k}, List.Forall₂ Related l k → l.map Prod.fst = k.map Prod.fst := by
      intro l k hlk
      induction hlk with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons, List.map_cons, h.1, ih]
    have htags' := htags hlk
    have hkchain : k.IsChain (fun a b => a.1 ≠ b.1) :=
      (List.isChain_map Prod.fst).mp (htags' ▸ (List.isChain_map Prod.fst).mpr hchain)
    have hkne : k ≠ [] := by
      intro hz
      apply hne
      cases l with
      | nil => rfl
      | cons a l => simp [hz] at htags'
    let word := fun k : List (Bool × O) => k.foldr (fun b a => letter b * a) (c 1)
    have hword : ∀ {l k}, List.Forall₂ Related l k → act (word k) (l.map Prod.snd).prod := by
      intro l k hlk
      induction hlk with
      | nil =>
        have hπone := hπ (1 : P)
        rw [map_one] at hπone
        exact hπone
      | cons h _ ih =>
        exact hmul h.2 ih
    have heval (k : List (Bool × O)) (n : ℕ) :
        word k n = (k.map fun a => if a.1 then u n * a.2 * star (u n) else a.2).prod := by
      induction k with
      | nil => rfl
      | cons a k ih =>
        change letter a n * word k n = _
        rw [List.map_cons, List.prod_cons, ih]
        by_cases ha : a.1 = true
        · rw [if_pos ha]
          simp only [letter, if_pos ha, hconj]
        · rw [if_neg ha]
          simp only [letter, if_neg ha, hc]
    exact tendsto_nhds_unique ((hmoment (hword hlk)).congr fun n => by rw [heval])
      (hfree k hkne hkchain hk)
  · intro x hx
    let y : R := σ.symm ⟨x, hx⟩
    have hy : (σ y).1 = x := congrArg Subtype.val (σ.apply_symm_apply ⟨x, hx⟩)
    have hy' : (σ (star y)).1 = star x := by rw [map_star]; exact congrArg star hy
    have h₁ : act (conj y.1) x := hy ▸ hσ y
    have h₂ : act (star (conj y.1)) (star x) := by rw [hconjstar, ← hy']; exact hσ (star y)
    have hh : T * ρ (conj y.1) - ρ (conj y.1) * T = 0 := by
      have hz : c S * conj y.1 - conj y.1 * c S = 0 := by
        apply Subtype.ext
        funext n
        change S * conj y.1 n - conj y.1 n * S = 0
        apply sub_eq_zero.mpr (hS _ _)
        rw [hconj]
        exact R.mul_mem (R.mul_mem (hu n).1 y.2) (show star (u n) ∈ R from star_mem (hu n).1)
      simpa only [T, map_sub, map_mul, map_zero] using congrArg ρ hz
    have hle := compression_bound W (ρ (conj y.1)) T x h₁ (by simpa only [act, map_star] using h₂)
    rw [hh, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  · intro x hx hex hxe
    have htrace := hmoment hfe
    rw [hetr] at htrace
    have htvalue : (1 / ((2 * m : ℕ) : ℂ)).re = 1 / (2 * (m : ℝ)) := by
      push_cast
      rw [one_div, one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
    have htgap : (1 / ((2 * m : ℕ) : ℂ)).re < 1 / (m : ℝ) := by
      rw [htvalue]
      exact one_div_lt_one_div_of_lt hmpos (by linarith)
    have hsmall : ∀ᶠ n in (ω : Filter ℕ), (⟪conj f n Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) :=
      (((Complex.continuous_re.tendsto _).comp htrace).eventually (gt_mem_nhds htgap)).mono
        fun _ h => h.le
    apply le_of_forall_pos_le_add
    intro ε hε
    let ε' := ε / (δ + 1)
    have hε' : 0 < ε' := div_pos hε (by linarith)
    obtain ⟨a, ha, hax, hax'⟩ := hLP x hx ε' hε'
    let b := conj f * a * conj f
    have hb : act b x := by
      have hh := hmul (hmul hfe hax) hfe
      rw [hex, hxe] at hh
      exact hh
    have hb' : act (star b) (star x) := by
      have hh := hmul hfe' (hmul hax' hfe')
      have hh' := congrArg star (show e * x * e = x by rw [hex, hxe])
      rw [star_mul, star_mul] at hh'
      have hbs : star b = star (conj f) * (star a * star (conj f)) := by
        apply Subtype.ext
        funext n
        change star (conj f n * a n * conj f n) = star (conj f n) * (star (a n) * star (conj f n))
        rw [star_mul, star_mul]
      rw [hbs]
      rwa [hh'] at hh
    have hbound : ‖T * ρ b - ρ b * T‖ ≤ δ * (‖x‖ + ε') := by
      have hbnd : 0 ≤ δ * (‖x‖ + ε') := mul_nonneg hδ (by positivity)
      have hn := hnorm (c S * b - b * c S) _ hbnd
      have hcoord : ∀ᶠ n in (ω : Filter ℕ), ‖(c S * b - b * c S) n‖ ≤ δ * (‖x‖ + ε') := by
        filter_upwards [hsmall] with n hn
        let p := conj f n
        change ‖S * (p * a n * p) - (p * a n * p) * S‖ ≤ δ * (‖x‖ + ε')
        have hpR : p ∈ R := R.mul_mem (R.mul_mem (hu n).1 hfR) (show star (u n) ∈ R from star_mem (hu n).1)
        have hp : IsStarProjection p := by
          change IsStarProjection (u n * f * star (u n))
          refine ⟨?_, ?_⟩
          · change (u n * f * star (u n)) * (u n * f * star (u n)) = _
            have hh : f * f = f := hf.isIdempotentElem
            calc
              _ = u n * (f * ((star (u n) * u n) * f)) * star (u n) := by noncomm_ring
              _ = _ := by rw [(hu n).2.1, one_mul, hh]
          · change star (u n * f * star (u n)) = _
            simp [star_mul, hf.isSelfAdjoint.star_eq, mul_assoc]
        have hp2 : p * p = p := hp.isIdempotentElem
        have hpn : ‖p‖ ≤ 1 := by
          have hh := CStarRing.norm_star_mul_self (x := p)
          rw [hp.isSelfAdjoint.star_eq, hp2] at hh
          nlinarith [norm_nonneg p]
        have hmem : p * a n * p ∈ P := P.mul_mem (P.mul_mem (hRP hpR) (ha n).1) (hRP hpR)
        have hnorm' : ‖p * a n * p‖ ≤ ‖a n‖ := by
          calc
            _ ≤ ‖p * a n‖ * ‖p‖ := norm_mul_le _ _
            _ ≤ ‖p‖ * ‖a n‖ := (mul_le_of_le_one_right (norm_nonneg _) hpn).trans (norm_mul_le _ _)
            _ ≤ ‖a n‖ := mul_le_of_le_one_left (norm_nonneg _) hpn
        refine (hcorner p hpR hp hn _ hmem ?_ ?_).trans
          (mul_le_mul_of_nonneg_left (hnorm'.trans (ha n).2) hδ)
        · rw [← mul_assoc, ← mul_assoc, hp2]
        · rw [mul_assoc (p * a n), hp2]
      simpa only [T, map_mul, map_sub] using hn hcoord
    have hεbound : δ * ε' ≤ ε := by
      dsimp [ε']
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < δ + 1)]
      nlinarith
    exact (compression_bound W (ρ b) T x hb (by simpa only [act, map_star] using hb')).trans
      (hbound.trans (by linarith))
  · intro x ξ
    apply W.injective
    change W ((π x).1 (V ξ)) = W (V (x.1 ξ))
    rw [← hπ x, hWV, hcact, hWV]
  · intro ξ η
    change ⟪W.toContinuousLinearMap.adjoint (T (W (V ξ))), V η⟫_ℂ = _
    rw [adjoint_inner_left]
    change ⟪T (W (V ξ)), W (V η)⟫_ℂ = _
    rw [hWV, hWV, hcact, J.inner_map_map]

end

end OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1
