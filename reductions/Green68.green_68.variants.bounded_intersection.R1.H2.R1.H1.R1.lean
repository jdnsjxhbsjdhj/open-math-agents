import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1

-- Reduction Green68.green_68.variants.bounded_intersection.R1.H2.R1.H1.R1 of step Green68.green_68.variants.bounded_intersection.R1.H2.R1.H1
-- Credit: @PythonProgrammer77

/-!
# Rich components with distinct coordinates and tangent directions

Source: Ben Green, 100 open problems, comments on Problem 68, p. 33.
We treat the uniform component count from the preceding reductions.

H1 (proved separately) prepares one rich component by a finite argument
with Bezout and polar curves. H2 is the remaining problem. It concerns
exactly N components, all geometrically irreducible of one degree,
each with the same number of selected smooth points. Across all the
components the two coordinates and the tangent slopes are separately
injective. No secant is a tangent at either endpoint.

To pass to this configuration, select N curves of the same degree and
remove intersections and vertical tangencies. Each chosen point rules
out at most D = 3k + 2d² candidates per curve. A greedy transversal
chooses the same positive density on every curve. The density may
depend on N. The resulting bound on the number of curves is independent
of the original density since H2 quantifies over the new density last.
-/

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H1_R1

namespace Selection
noncomputable section
open Finset
open scoped Classical
variable {α ι : Type} [DecidableEq α] [Inhabited α] [DecidableEq ι]

lemma transversal (s : Finset ι) (B : ι → Finset α) (R : α → α → Prop)
    (hs : ∀ x y, R x y → R y x) (d : ℕ)
    (hd : ∀ i ∈ s, ∀ z, ((B i).filter fun x => R x z).card ≤ d)
    (hb : ∀ i ∈ s, s.card*d < (B i).card) :
    ∃ f : ι → α, (∀ i ∈ s, f i ∈ B i) ∧ (s:Set ι).Pairwise (fun i j => ¬R (f i) (f j)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => default,by simp,by simp⟩
  | @insert i s hi ih =>
    have hu (j) (hj : j ∈ s) := hb j (mem_insert_of_mem hj)
    obtain ⟨f,hf,hf'⟩ := ih (fun j hj => hd j (mem_insert_of_mem hj)) (fun j hj =>
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_card (subset_insert i s))) (hu j hj))
    let F := fun j => (B i).filter fun x => R x (f j)
    have hc : (s.biUnion F).card < (B i).card := by
      apply lt_of_le_of_lt _ (hb i (mem_insert_self _ _))
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j (_ : j ∈ s) => hd i (mem_insert_self _ _) (f j))).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (subset_insert i s))
    obtain ⟨x,hx,hn⟩ := not_subset.mp (mt card_le_card hc.not_ge)
    have he (j) (hj : j ∈ s) : ¬R x (f j) :=
      fun h => hn (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,h⟩⟩)
    let g := Function.update f i x
    have gi : g i = x := Function.update_self _ _ _
    have gj (j) (hj : j ∈ s) : g j = f j :=
      Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rwa [gi]
      rw [gj j hj]
      exact hf j hj
    intro j hj l hl hne
    rcases mem_insert.mp hj with rfl|hjs <;> rcases mem_insert.mp hl with rfl|hls
    · exact (hne rfl).elim
    · rw [gi,gj l hls]
      exact he l hls
    · rw [gj j hjs,gi]
      exact fun h => he j hjs (hs _ _ h)
    rw [gj j hjs,gj l hls]
    exact hf' hjs hls hne

lemma balanced (s : Finset ι) (B : ι → Finset α) (R : α → α → Prop)
    (hs : ∀ x y, R x y → R y x) (hr : ∀ x, R x x) (m d : ℕ)
    (hd : ∀ i ∈ s, ∀ z, ((B i).filter fun x => R x z).card ≤ d)
    (hb : ∀ i ∈ s, s.card*m*d < (B i).card) :
    ∃ T : ι → Finset α, (∀ i ∈ s, T i ⊆ B i ∧ (T i).card = m) ∧
      (s.biUnion T : Set α).Pairwise (fun x y => ¬R x y) := by
  let J := s ×ˢ range m
  obtain ⟨f,hf,he⟩ := transversal J (fun x => B x.1) R hs d
    (fun i hi => hd _ (mem_product.mp hi).1)
    (fun i hi => by unfold J;rw [card_product,card_range]
                    exact hb _ (mem_product.mp hi).1)
  let T := fun i => (range m).image fun n => f (i,n)
  refine ⟨T,?_,?_⟩
  · intro i hi
    constructor
    · intro x hx
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
      exact hf _ (mem_product.mpr ⟨hi,hn⟩)
    unfold T
    rw [card_image_of_injOn _,card_range]
    intro a ha b hb h
    by_contra hn
    have he' := he (show (i,a) ∈ J from mem_product.mpr ⟨hi,ha⟩)
      (show (i,b) ∈ J from mem_product.mpr ⟨hi,hb⟩)
      (fun e => hn (congrArg Prod.snd e))
    exact he' (by change f (i,a) = f (i,b) at h; rw [h];exact hr _)
  intro x hx y hy hne
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact he (show (i,a) ∈ J from mem_product.mpr ⟨hi,ha⟩)
    (show (j,b) ∈ J from mem_product.mpr ⟨hj,hb⟩)
    (fun e => hne (congrArg f e))

end
end Selection

open Green68 MvPolynomial Finset
open scoped Classical

/-- Preparation of one component. The loss and all conflict degrees are independent of p. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k d : ℕ) (F : (MvPolynomial (Fin 2) (ZMod p))),
    Irreducible F → F.totalDegree ≤ d →
    d < p → ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A →
    k+d^2+1 < A.card → (∀ x ∈ A, eval x F = 0) →
    ∀ S : Finset (MvPolynomial (Fin 2) (ZMod p)), (∀ G ∈ S, G ≠ F →
      Irreducible G ∧ G.totalDegree ≤ d ∧ ¬Associated F G) →
    Irreducible (MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) F) ∧
    ∃ B : Finset ((Fin 2 → ZMod p) × ZMod p), A.card ≤ B.card+(S.card+1)*d^2 ∧
      (∀ w ∈ B, w.1 ∈ A ∧ eval w.1 F = 0 ∧ eval w.1 (pderiv 1 F) ≠ 0 ∧
        eval w.1 (pderiv 0 F) + w.2*eval w.1 (pderiv 1 F) = 0 ∧
        ∀ G ∈ S, G ≠ F → eval w.1 G ≠ 0) ∧
      ∀ z : (Fin 2 → ZMod p) × ZMod p,
      (B.filter fun w => w.1 0 = z.1 0 ∨ w.1 1 = z.1 1 ∨ w.2 = z.2 ∨
        w.1 1-z.1 1 = z.2*(w.1 0-z.1 0) ∨ w.1 1-z.1 1 = w.2*(w.1 0-z.1 0)).card ≤
        3*k+2*d^2

/-- Exclusion of a balanced configuration on N smooth affine charts of a single degree.
The chosen points have distinct coordinates and slopes and no tangent secants. -/
def H2 : Prop :=
  ∀ k d : ℕ, k ≤ 300 → ∃ N : ℕ, ∀ η : ℝ, 0 < η →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ (S : Finset (MvPolynomial (Fin 2) (ZMod p))) (T : (MvPolynomial (Fin 2) (ZMod p)) → Finset ((Fin 2 → ZMod p) × ZMod p)) (m : ℕ),
      S.card = N → η*p ≤ (m:ℝ) →
      (∀ F ∈ S, F.totalDegree = d ∧
        Irreducible (MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) F) ∧
        (T F).card = m ∧ ∀ w ∈ T F, eval w.1 F = 0 ∧ eval w.1 (pderiv 1 F) ≠ 0 ∧
        eval w.1 (pderiv 0 F) + w.2*eval w.1 (pderiv 1 F) = 0 ∧
        ∀ G ∈ S, G ≠ F → eval w.1 G ≠ 0) →
      (S.biUnion T : Set ((Fin 2 → ZMod p) × ZMod p)).Pairwise (fun w z => ¬(w.1 0 = z.1 0 ∨ w.1 1 = z.1 1 ∨ w.2 = z.2 ∨
        w.1 1-z.1 1 = z.2*(w.1 0-z.1 0) ∨ w.1 1-z.1 1 = w.2*(w.1 0-z.1 0))) →
      ¬MeetsLinesInAtMost k ((S.biUnion T).image Prod.fst)

lemma scales (δ : ℝ) (hδ : 0 < δ) (N D L : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ P : ℕ, ∀ p : ℕ, P ≤ p →
      ∃ m : ℕ, η*p ≤ (m:ℝ) ∧ ((↑(N*m*D+L)):ℝ) < δ*p := by
  let η := δ / (2*((N:ℝ)*D+1))
  have he : 0 < η := by unfold η; positivity
  obtain ⟨P,hP⟩ := exists_nat_gt (2*((N:ℝ)*D+L)/δ)
  refine ⟨η,he,P,fun p hp => ⟨⌈η*p⌉₊,Nat.le_ceil _,?_⟩⟩
  have h := (div_lt_iff₀ hδ).mp (hP.trans_le (Nat.cast_le.mpr hp))
  have h' : η * (2*((N:ℝ)*D+1)) = δ := div_mul_cancel₀ _ (by positivity)
  have hm := Nat.ceil_lt_add_one (show 0 ≤ η*p by positivity)
  have hn := mul_le_mul_of_nonneg_left hm.le (show (0:ℝ) ≤ N*D by positivity)
  push_cast
  nlinarith only [hn, h, congrArg (fun x : ℝ => x*p) h', show 0 ≤ η*p by positivity]

lemma uniform (h₁ : H1) (h₂ : H2) (k d : ℕ) (hk : k ≤ 300) :
    ∃ M : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A →
        ∀ S : Finset (MvPolynomial (Fin 2) (ZMod p)),
          (S : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G ↦ ¬ Associated F G) →
          (∀ F ∈ S, Irreducible F ∧ F.totalDegree = d ∧
            ∃ B ⊆ A, δ * p ≤ (B.card : ℝ) ∧ ∀ a ∈ B, eval a F = 0) →
          S.card ≤ M := by
  obtain ⟨N,hN⟩ := h₂ k d hk
  refine ⟨N,fun δ hδ => ?_⟩
  let D := 3*k+2*d^2
  obtain ⟨η,hη,P,hP⟩ := scales δ hδ N D (k+d^2+1+(N+1)*d^2)
  obtain ⟨Q,hQ⟩ := hN η hη
  refine ⟨P+Q+d+1,?_⟩
  intro p hp hp' A hA U hU hF
  by_contra! h
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq h.le
  obtain ⟨m,hm,hl⟩ := hP p (by omega)
  choose! V hV hv hz using fun F h => (hF F h).2.2
  have hl' (F) (h : F ∈ S) :
      N*m*D+(k+d^2+1+(N+1)*d^2) < (V F).card := by
    exact_mod_cast (hl.trans_le (hv F (hS h)))
  have ha (F) (h : F ∈ S) := h₁ p k d F (hF F (hS h)).1 (hF F (hS h)).2.1.le
    (by omega) (V F) (fun C hC => hA C (hC.trans (hV F (hS h))))
    (by have := hl' F h; omega) (hz F (hS h)) S (fun G hG hn =>
      ⟨(hF G (hS hG)).1,(hF G (hS hG)).2.1.le,hU (hS h) (hS hG) (Ne.symm hn)⟩)
  choose! B hb hb' hb'' using fun F h => (ha F h).2
  let R := fun w z : (Fin 2 → ZMod p) × ZMod p =>
      w.1 0 = z.1 0 ∨ w.1 1 = z.1 1 ∨ w.2 = z.2 ∨
      w.1 1-z.1 1 = z.2*(w.1 0-z.1 0) ∨ w.1 1-z.1 1 = w.2*(w.1 0-z.1 0)
  have hr (w z) (h : R w z) : R z w := by
    rcases h with e|e|e|e|e
    · exact .inl e.symm
    · exact .inr (.inl e.symm)
    · exact .inr (.inr (.inl e.symm))
    · exact .inr (.inr (.inr (.inr (by linear_combination -e))))
    exact .inr (.inr (.inr (.inl (by linear_combination -e))))
  obtain ⟨T,hT,hT'⟩ := Selection.balanced S B R hr (fun w => .inl rfl) m D
    (fun F h z => by convert hb'' F h z using 2; exact Finset.filter_congr_decidable _ _ _)
    (fun F h => by have hh := hb F h; have := hl' F h; rw [hc] at hh ⊢;omega)
  apply hQ p (by omega) S T m hc hm _ hT'
  · intro C hC
    apply hA C
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (hC hx)
    obtain ⟨F,hF',hw⟩ := mem_biUnion.mp hw
    exact hV F (hS hF') (hb' F hF' w ((hT F hF').1 hw)).1
  intro F hh
  exact ⟨(hF F (hS hh)).2.1,(ha F hh).1,(hT F hh).2,fun w hw =>
    (hb' F hh w ((hT F hh).1 hw)).2⟩

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1.H1 := by
  intro h₁ h₂ k d hk
  choose M hM using fun e => uniform h₁ h₂ k e hk
  let I := range (d+1)
  refine ⟨I.card * I.sup M, ?_⟩
  intro δ hδ
  choose P hP using fun e => hM e δ hδ
  refine ⟨I.sup P,?_⟩
  intro p hp hp' A hA S hS hF
  by_contra! hc
  obtain ⟨e,he,hc'⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun F => F.totalDegree) (s := S) (t := I)
    (fun F h => mem_range.mpr (Nat.lt_succ_of_le (hF F h).2.1)) hc
  apply hc'.not_ge
  apply le_trans _ (Finset.le_sup (f := M) he)
  apply hP e p ((Finset.le_sup (f := P) he).trans hp') A hA
  · exact fun _ hx _ hy => hS (mem_filter.mp hx).1 (mem_filter.mp hy).1
  intro F h
  obtain ⟨hh,hd⟩ := mem_filter.mp h
  exact ⟨(hF F hh).1,hd,(hF F hh).2.2⟩

end OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H1_R1
