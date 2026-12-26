import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1

-- Reduction Green68.green_68.variants.bounded_intersection.R1.H1.R1 of step Green68.green_68.variants.bounded_intersection.R1.H1
-- Credit: @PythonProgrammer77

/-!
# Separate concentration from uniformity in the density

Source: Ben Green, 100 open problems, Problem 68, comments on p. 33.
Parent reduction by @UCHAkerman.

H1 asks for a gap below one for the probability of drawing an
independent square array of evaluation rows. Here the size of the
array can depend arbitrarily on the density. The greedy extension
argument below translates this into a positive fraction of the set
on some nonzero equation of degree D, also depending on density.

H2 is a separate single-curve problem, in each fixed degree above
a threshold depending only on the cap. Only geometrically irreducible
curves are tested, and only one smooth chart at a time.

H3, proved separately, passes to one such chart retaining at least
1/D of the points on the equation. A finite maximum over degrees up
to D suffices for H2 to force the extracted equation into the desired
uniform degree range.
-/

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R1

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma monomials {n : ℕ} (c : Fin n × Fin n → ZMod p) (hc : c ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 2*n ∧
      ∀ a : Fin 2 → ZMod p, eval a F =
        c ⬝ᵥ (fun j : Fin n × Fin n => a 0 ^ j.1.val * a 1 ^ j.2.val) := by
  let e : Fin n × Fin n → Fin 2 →₀ ℕ := fun j =>
    Finsupp.single 0 j.1.val + Finsupp.single 1 j.2.val
  have e₀ (j) : e j 0 = j.1.val := by simp [e]
  have e₁ (j) : e j 1 = j.2.val := by simp [e]
  have hi : Function.Injective e := by
    intro i j he
    exact Prod.ext (Fin.ext (by rw [← e₀,he,e₀])) (Fin.ext (by rw [← e₁,he,e₁]))
  refine ⟨∑ j, monomial (e j) (c j),?_,?_,?_⟩
  · intro hz
    apply hc
    ext i
    have hh := congrArg (coeff (e i)) hz
    simpa only [Pi.zero_apply,coeff_sum,coeff_zero,coeff_monomial,hi.eq_iff,Finset.sum_ite_eq',
      mem_univ,ite_true] using hh
  · apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_monomial_le _ _).trans
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two,e₀,e₁]
    simp only [id_eq]
    omega
  · intro a
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,e₀,e₁]

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma cut_coeff {I K : Type} [Fintype I] [Field K] {l : ℕ} (hl : l < Fintype.card I)
    (v : Fin l → I → K) :
    ∃ c : I → K, c ≠ 0 ∧ ∀ y ∈ Submodule.span K (Set.range v), c ⬝ᵥ y = 0 := by
  let f : (I → K) →ₗ[K] (Fin l → K) :=
    { toFun := fun c i => c ⬝ᵥ v i
      map_add' := fun a b => funext fun i => add_dotProduct _ _ _
      map_smul' := fun a b => funext fun i => smul_dotProduct _ _ _ }
  have hx : ∃ c, f c = 0 ∧ c ≠ 0 := by
    by_contra! h
    have hi := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at hh
    exact hl.not_ge hh
  obtain ⟨c,hc,h₀⟩ := hx
  let g : (I → K) →ₗ[K] K :=
    { toFun := fun y => c ⬝ᵥ y
      map_add' := fun a b => dotProduct_add _ _ _
      map_smul' := fun a b => dotProduct_smul _ _ _ }
  have hs : Submodule.span K (Set.range v) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun hc i
  exact ⟨c,h₀,fun _ hy => hs hy⟩

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma many_bases {I A K : Type} [Fintype I] [Fintype A] [Field K] (v : A → I → K)
    (b : ℕ) (h : ∀ c : I → K, c ≠ 0 → b ≤ (univ.filter fun a => c ⬝ᵥ v a ≠ 0).card)
    (l : ℕ) (hl : l ≤ Fintype.card I) :
    b^l ≤ (univ.filter fun r : Fin l → A => LinearIndependent K (fun i => v (r i))).card := by
  induction l with
  | zero =>
    rw [pow_zero]
    apply card_pos.mpr
    exact ⟨Fin.elim0,mem_filter.mpr ⟨mem_univ _,linearIndependent_empty_type⟩⟩
  | succ l ih =>
    let S := univ.filter fun r : Fin l → A => LinearIndependent K (fun i => v (r i))
    have extn (r : S) : ∃ e : Fin b ↪ A, ∀ j, LinearIndependent K
        (Fin.cons (v (e j)) (fun i => v (r.val i))) := by
      obtain ⟨c,hc,hy⟩ := cut_coeff hl (fun i => v (r.val i))
      let T := univ.filter fun a => c ⬝ᵥ v a ≠ 0
      have hb : Fintype.card (Fin b) ≤ Fintype.card T := by
        rw [Fintype.card_fin,Fintype.card_coe]
        exact h c hc
      obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hb
      refine ⟨g.trans (Function.Embedding.subtype _),fun j => ?_⟩
      apply ((mem_filter.mp r.property).2).finCons
      intro hw
      exact (mem_filter.mp (g j).property).2 (hy _ hw)
    choose e he using extn
    let f : S × Fin b → Fin (l+1) → A := fun z => Fin.cons (e z.1 z.2) z.1.val
    have hf : Function.Injective f := by
      rintro ⟨r,i⟩ ⟨s,j⟩ hij
      have eq : r = s := Subtype.ext (funext fun t => by
        simpa only [f,Fin.cons_succ] using congrFun hij t.succ)
      subst s
      have eq' : i = j := (e r).injective (by simpa only [f,Fin.cons_zero] using congrFun hij 0)
      rw [eq']
    have ht : ∀ z, LinearIndependent K (fun i => v (f z i)) := by
      intro z
      have eq : (fun i => v (f z i)) = Fin.cons (v (e z.1 z.2)) (fun i => v (z.1.val i)) := by
        funext i
        cases i using Fin.cases <;> simp only [f,Fin.cons_zero,Fin.cons_succ]
      rw [eq]
      exact he z.1 z.2
    rw [pow_succ]
    apply le_trans (Nat.mul_le_mul_right _ (ih (by omega)))
    have hh := card_le_card_of_injOn (s := univ)
      (t := univ.filter fun r : Fin (l+1) → A => LinearIndependent K (fun i => v (r i)))
      f (fun z _ => mem_filter.mpr ⟨mem_univ _,ht z⟩) hf.injOn
    rwa [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hh

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma point_sampling (n : ℕ) (S : Finset (Fin 2 → ZMod p)) :
    ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 2*n ∧
      (S.filter fun x => eval x F ≠ 0).card^(n*n) ≤
        (univ.filter fun r : Fin (n*n) → S =>
          LinearIndependent (ZMod p) (fun i (j : Fin n × Fin n) =>
            (r i).val 0 ^ j.1.val * (r i).val 1 ^ j.2.val)).card := by
  let P (b : ℕ) := ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 2*n ∧
      (S.filter fun x => eval x F ≠ 0).card = b
  have hex : ∃ b, P b := ⟨_,1,one_ne_zero,by simp,rfl⟩
  obtain ⟨F,hF,hd,hb⟩ := Nat.find_spec hex
  refine ⟨F,hF,hd,?_⟩
  rw [hb]
  let v : S → Fin n × Fin n → ZMod p := fun x j => x.val 0 ^ j.1.val * x.val 1 ^ j.2.val
  apply many_bases v _ _ _ (by rw [Fintype.card_prod,Fintype.card_fin])
  intro c hc
  obtain ⟨G,hG,hdG,he⟩ := monomials c hc
  apply Nat.find_min' hex
  refine ⟨G,hG,hdG,?_⟩
  have hv (x : S) : c ⬝ᵥ v x = eval x.val G := (he x.val).symm
  simp_rw [hv]
  rw [univ_eq_attach,filter_attach (fun x => eval x G ≠ 0),card_map,card_attach]

end
end CapSets


open Green68 MvPolynomial Finset
open scoped Classical

/-- At some scale depending on density, a positive proportion of the
ordered samples (with replacement) have dependent evaluation rows. -/
def H1 : Prop :=
  ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ n : ℕ, 0 < n ∧
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A → ε * p ≤ (A.card : ℝ) →
      (((univ.filter fun r : Fin (n*n) → A =>
        LinearIndependent (ZMod p) (fun i (j : Fin n × Fin n) =>
          (r i).val 0 ^ j.1.val * (r i).val 1 ^ j.2.val)).card) : ℝ)
          ≤ (γ * A.card)^(n*n)

/-- On a fixed sufficiently high degree, smooth charts of geometrically
irreducible plane curves support only sublinear caps. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ m : ℕ, d < m → ∀ δ : ℝ, 0 < δ →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ (G : MvPolynomial (Fin 2) (ZMod p)) (i : Fin 2) (B : Finset (Fin 2 → ZMod p)),
        G.totalDegree = m →
        Irreducible (MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) G) →
        (∀ x ∈ B, eval x G = 0 ∧ eval x (pderiv i G) ≠ 0) →
        MeetsLinesInAtMost k B → (B.card : ℝ) < δ*p

/-- Finite descent to a single smooth chart. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 2 → ZMod p))
    (F : MvPolynomial (Fin 2) (ZMod p)), F ≠ 0 → F.totalDegree < p →
    A.Nonempty → (∀ x ∈ A, eval x F = 0) →
    ∃ (G : MvPolynomial (Fin 2) (ZMod p)) (i : Fin 2) (B : Finset (Fin 2 → ZMod p)),
      Irreducible G ∧ Irreducible (MvPolynomial.map
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) G) ∧
      G.totalDegree ≤ F.totalDegree ∧ B ⊆ A ∧ A.card ≤ F.totalDegree*B.card ∧
      ∀ x ∈ B, eval x G = 0 ∧ eval x (pderiv i G) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_Green68_green_68_variants_bounded_intersection_R1.H1 := by
  intro gap avoid extract k
  obtain ⟨d,hd⟩ := avoid k
  refine ⟨d, fun ε hε => ?_⟩
  obtain ⟨n,hn,γ,hγ,hγ1,p₁,hp₁⟩ := gap k ε hε
  let D := 2*n
  have hD : (0 : ℝ) < D := by unfold D; positivity
  let δ := (1-γ)*ε / D
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hγ1) hε) hD
  choose! N hN using (fun m (hm : d < m) => hd m hm δ hδ)
  refine ⟨δ,hδ,max (max p₁ (D+1)) ((range (D+1)).sup N),?_⟩
  intro p hp hbound A hA hsize
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨hlo,hu⟩ := max_le_iff.mp hbound
  obtain ⟨hl,hD'⟩ := max_le_iff.mp hlo
  obtain ⟨F,hF,hdeg,hs⟩ := CapSets.point_sampling n A
  have hoff : ((A.filter fun x => eval x F ≠ 0).card : ℝ) ≤ γ * A.card := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (mul_nonneg hγ.le (Nat.cast_nonneg _))
      (Nat.mul_ne_zero hn.ne' hn.ne')).mp
    rw [← Nat.cast_pow]
    exact (Nat.cast_le.mpr hs).trans (hp₁ p hl A hA hsize)
  let T := A.filter fun x => eval x F = 0
  have ht : T.card + (A.filter fun x => eval x F ≠ 0).card = A.card :=
    card_filter_add_card_filter_not (s := A) (fun x => eval x F = 0)
  have ht' : (T.card : ℝ) + (A.filter fun x => eval x F ≠ 0).card = A.card := by
    exact_mod_cast ht
  have hm : δ*p*D ≤ (T.card : ℝ) := by
    calc
      δ*p*D = (1-γ)*(ε*p) := by unfold δ; field_simp
      _ ≤ (1-γ)*A.card := mul_le_mul_of_nonneg_left hsize (sub_nonneg.mpr hγ1.le)
      _ ≤ _ := by linarith
  have hne : T.Nonempty := by
    apply card_pos.mp
    exact_mod_cast lt_of_lt_of_le (mul_pos (mul_pos hδ hp') hD) hm
  obtain ⟨G,i,B,hG,habs,hg,hb,hc,hz⟩ := extract p T F hF (lt_of_le_of_lt hdeg hD')
    hne (fun _ hx => (mem_filter.mp hx).2)
  have hsub : B ⊆ A := hb.trans (filter_subset _ _)
  have hmass : δ*p ≤ (B.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hD
    rw [mul_comm (B.card : ℝ)]
    exact hm.trans (by exact_mod_cast hc.trans (Nat.mul_le_mul_right B.card hdeg))
  refine ⟨G,hG,?_,B,hsub,hmass,fun x hx => (hz x hx).1⟩
  by_contra! h
  have hlim : N G.totalDegree ≤ p :=
    (Finset.le_sup (f := N) (mem_range.mpr (Nat.lt_succ_of_le (hg.trans hdeg)))).trans hu
  exact hmass.not_gt (hN _ h p hlim G i B rfl habs hz (fun S hS => hA S (hS.trans hsub)))

end OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R1
