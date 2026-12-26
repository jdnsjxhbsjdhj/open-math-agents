import FormalConjectures.GreensOpenProblems.«68»

/-!
# Counting interpolation bases on a partial permutation

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source: Ben Green, 100 open problems, comments on Problem 68,
https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=33

A cap has bounded fibers for each coordinate. Give each point two
labels by numbering these fibers. Within a label pair the points are
a partial permutation, which extends to a permutation f of the field.
For any slope u the multiplicity of b in f(x)-ux is the number of
points on a line. Equivalently the product over x of X-(f(x)-ux)
divides (X^p-X)^k. The vertical direction is automatic on each graph.

Test a sample of n² abscissas by the evaluation matrix of the
monomials x^i y^j with 0 ≤ i,j < n. The open counting problem H2
asks for a uniform little-oh estimate on independent samples for some
n depending on k. Its inputs are a subset of a prime field and a
permutation satisfying univariate divisibilities.

H1 is a quantitative interpolation lemma without any cap assumption.
If the minimum number of exceptions at degree 2n is b, every proper
span of evaluation rows misses at least b rows. A greedy construction
therefore gives at least b^(n²) independent samples. I have proved
this lemma separately.

The number of factors in the final product depends only on k. In
particular its degree bound is uniform in the requested error.
-/

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R3

namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma card_fiber {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (f : (Fin 2 → ZMod p) → ZMod p) (b : ZMod p)
    (hc : Collinear (ZMod p) {a | f a = b}) :
    (A.filter fun a => f a = b).card ≤ k := by
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := exists_subset_card_eq (show k+1 ≤ _ from h)
  apply ha s (hs.trans (filter_subset _ _)) hcard
  exact hc.subset (fun _ hx => (mem_filter.mp (hs hx)).2)

lemma vertical_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (b : ZMod p) : (A.filter fun a => a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![b,0],![0,1],fun a h => ⟨a 1,?_⟩⟩
  change a 0 = b at h
  change a = a 1 • ![(0:ZMod p),1] + ![b,0]
  ext i
  fin_cases i <;> simp [h]

lemma slope_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (u b : ZMod p) : (A.filter fun a => a 1 - u*a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 1 - u*a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![0,b],![1,u],fun a h => ⟨a 0,?_⟩⟩
  change a 1 - u*a 0 = b at h
  change a = a 0 • ![1,u] + ![0,b]
  ext i
  fin_cases i <;> simp
  linear_combination h

lemma of_fibers {A : Finset (Fin 2 → ZMod p)}
    (hv : ∀ b, (A.filter fun a => a 0 = b).card ≤ k)
    (hs : ∀ u b, (A.filter fun a => a 1 - u*a 0 = b).card ≤ k) :
    MeetsLinesInAtMost k A := by
  intro S hS hcard h
  obtain ⟨a,v,hv'⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  suffices S.card ≤ k by omega
  by_cases hz : v 0 = 0
  · apply le_trans _ (hv (a 0))
    apply card_le_card
    intro y hy
    refine mem_filter.mpr ⟨hS hy,?_⟩
    obtain ⟨t,rfl⟩ := hv' y hy
    simp [vadd_eq_add,hz]
  let u := v 1/v 0
  apply le_trans _ (hs u (a 1-u*a 0))
  apply card_le_card
  intro y hy
  refine mem_filter.mpr ⟨hS hy,?_⟩
  obtain ⟨t,rfl⟩ := hv' y hy
  simp only [vadd_eq_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u]
  field_simp
  ring

end
end CapSets

namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma split_product {ι : Type} (s : Finset ι) (g : ι → ZMod p) :
    (∏ a ∈ s, (X - C (g a))) =
    ∏ b : ZMod p, (X - C b)^((s.filter fun a => g a = b).card) := by
  rw [← prod_fiberwise s g (fun a => X - C (g a))]
  apply prod_congr rfl
  intro b _
  rw [← prod_const]
  exact prod_congr rfl (fun a h => by rw [(mem_filter.mp h).2])

lemma cap_factorization {ι : Type} (s : Finset ι) (g : ι → ZMod p) :
    (∀ b, (s.filter fun a => g a = b).card ≤ k) ↔
    (∏ a ∈ s, (X - C (g a))) ∣ (X^p-X)^k := by
  have he : (X^p-X : (ZMod p)[X]).roots = univ.val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  constructor
  · intro h
    have hd := prod_multiset_X_sub_C_dvd (X^p-X : (ZMod p)[X])
    rw [he] at hd
    change (∏ b : ZMod p, (X-C b)) ∣ X^p-X at hd
    apply dvd_trans _ (pow_dvd_pow_of_dvd hd k)
    rw [split_product,← prod_pow]
    apply prod_dvd_prod_of_dvd
    exact fun b _ => pow_dvd_pow _ (h b)
  · intro h b
    let f : (ZMod p)[X] := (X^p-X)^k
    have h0 : f ≠ 0 := pow_ne_zero _ (FiniteField.X_pow_card_sub_X_ne_zero _ hp.out.one_lt)
    have hb : rootMultiplicity b f = k := by
      rw [← count_roots]
      simp only [f,roots_pow,he,Multiset.count_nsmul,Multiset.count_univ,mul_one]
    rw [← hb,le_rootMultiplicity_iff h0]
    apply dvd_trans _ h
    have hf := prod_dvd_prod_of_subset _ _ (fun a => X - C (g a))
      (filter_subset (fun a => g a = b) s)
    apply dvd_trans _ hf
    rw [← prod_const]
    exact dvd_of_eq (prod_congr rfl (fun a h => by rw [(mem_filter.mp h).2]))

lemma redei_iff (A : Finset (Fin 2 → ZMod p)) :
    MeetsLinesInAtMost k A ↔
    ((∏ a ∈ A, (X-C (a 0))) ∣ (X^p-X)^k ∧
    ∀ u, (∏ a ∈ A, (X-C (a 1-u*a 0))) ∣ (X^p-X)^k) := by
  simp_rw [← cap_factorization]
  exact ⟨fun h => ⟨vertical_bound h,slope_bound h⟩,fun h => of_fibers h.1 h.2⟩

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

omit hp in
lemma separate {A : Finset (Fin 2 → ZMod p)} (f : (Fin 2 → ZMod p) → ZMod p)
    (h : ∀ b, (A.filter fun a => f a = b).card ≤ k) :
    ∃ c : (Fin 2 → ZMod p) → Fin (k+1), ∀ i,
      Set.InjOn f ↑(A.filter fun a => c a = i) := by
  let S (b : ZMod p) := A.filter fun a => f a = b
  have h' (b : ZMod p) : Nonempty (S b ↪ Fin (k+1)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe,Fintype.card_fin];exact (h b).trans (by omega))
  let g := fun b => (h' b).some
  let tag (b : ZMod p) (a : Fin 2 → ZMod p) : Fin (k+1) :=
    if ha : a ∈ S b then g b ⟨a,ha⟩ else 0
  refine ⟨fun a => tag (f a) a,?_⟩
  intro i x hx y hy e
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have he : tag (f x) x = tag (f y) y := hx'.trans hy'.symm
  rw [e] at he
  have hxS : x ∈ S (f y) := mem_filter.mpr ⟨hx,e⟩
  have hyS : y ∈ S (f y) := mem_filter.mpr ⟨hy,rfl⟩
  simp only [tag,dif_pos hxS,dif_pos hyS] at he
  exact congrArg Subtype.val ((g _).injective he)

lemma pieces {A : Finset (Fin 2 → ZMod p)} (h : MeetsLinesInAtMost k A) :
    ∃ B : Fin (k+1) × Fin (k+1) → Finset (Fin 2 → ZMod p),
      (∀ i, B i ⊆ A ∧ Set.InjOn (fun a => a 0) (B i : Set (Fin 2 → ZMod p)) ∧
        Set.InjOn (fun a => a 1) (B i : Set (Fin 2 → ZMod p))) ∧
      ∀ a ∈ A, ∃ i, a ∈ B i := by
  obtain ⟨x,hx⟩ := separate (fun a => a 0) (A := A) (vertical_bound h)
  obtain ⟨y,hy⟩ := separate (fun a => a 1) (A := A) (k := k)
    (fun b => by simpa using slope_bound h 0 b)
  refine ⟨fun i => A.filter fun a => x a = i.1 ∧ y a = i.2,fun i => ?_,?_⟩
  · refine ⟨filter_subset _ _, (hx i.1).mono ?_, (hy i.2).mono ?_⟩
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.2⟩
  · exact fun a ha => ⟨(x a,y a),mem_filter.mpr ⟨ha,rfl,rfl⟩⟩

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma partial_perm {B : Finset (Fin 2 → ZMod p)}
    (hx : Set.InjOn (fun a => a 0) (B : Set (Fin 2 → ZMod p)))
    (hy : Set.InjOn (fun a => a 1) (B : Set (Fin 2 → ZMod p))) :
    ∃ f : Equiv.Perm (ZMod p), ∀ a ∈ B, f (a 0) = a 1 := by
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair (fun a : B => a.val 0)
    (fun a : B => a.val 1) (fun a b he => Subtype.ext (hx a.property b.property he))
      (fun a b he => Subtype.ext (hy a.property b.property he))
  exact ⟨f,fun a ha => hf ⟨a,ha⟩⟩

open Polynomial in
lemma specialize {B : Finset (Fin 2 → ZMod p)}
    (hx : Set.InjOn (fun a => a 0) (B : Set (Fin 2 → ZMod p)))
    (f : Equiv.Perm (ZMod p)) (hf : ∀ a ∈ B, f (a 0) = a 1)
    (hb : MeetsLinesInAtMost k B) :
    ∀ u : ZMod p, (∏ x ∈ B.image (fun a => a 0), (Polynomial.X-Polynomial.C (f x-u*x))) ∣
      (Polynomial.X^p-Polynomial.X)^k := by
  intro u
  rw [prod_image hx]
  have h := ((redei_iff B).mp hb).2 u
  apply dvd_trans _ h
  apply dvd_of_eq
  exact prod_congr rfl (fun a ha => by rw [hf a ha])

lemma graph_count {B : Finset (Fin 2 → ZMod p)}
    (hx : Set.InjOn (fun a => a 0) (B : Set (Fin 2 → ZMod p)))
    (f : Equiv.Perm (ZMod p)) (hf : ∀ a ∈ B, f (a 0) = a 1)
    (F : MvPolynomial (Fin 2) (ZMod p)) :
    numOffCurve F B =
      ((B.image (fun a => a 0)).filter fun x => eval ![x,f x] F ≠ 0).card := by
  have he (a : Fin 2 → ZMod p) (ha : a ∈ B) : ![a 0,f (a 0)] = a := by
    rw [hf a ha]
    funext i
    fin_cases i <;> rfl
  unfold numOffCurve
  rw [filter_image,card_image_of_injOn (hx.mono (filter_subset _ _))]
  congr 1
  apply filter_congr
  intro a ha
  rw [he a ha]

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma combine {I : Type} [Fintype I] {A : Finset (Fin 2 → ZMod p)}
    (B : I → Finset (Fin 2 → ZMod p)) (hu : ∀ a ∈ A, ∃ i, a ∈ B i)
    (d : ℕ) (δ : ℝ) (F : I → MvPolynomial (Fin 2) (ZMod p))
    (hF : ∀ i, F i ≠ 0 ∧ (F i).totalDegree ≤ d ∧ (numOffCurve (F i) (B i) : ℝ) ≤ δ) :
    ∃ G : MvPolynomial (Fin 2) (ZMod p), G ≠ 0 ∧ G.totalDegree ≤ Fintype.card I * d ∧
      (numOffCurve G A : ℝ) ≤ Fintype.card I * δ := by
  refine ⟨∏ i, F i,prod_ne_zero_iff.mpr (fun i _ => (hF i).1),?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    simpa only [sum_const,card_univ,smul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => (hF i).2.1))
  let S (i : I) := (B i).filter fun a => eval a (F i) ≠ 0
  have ht : (A.filter fun a => eval a (∏ i, F i) ≠ 0) ⊆ univ.biUnion S := by
    intro a ha
    obtain ⟨ha,hne⟩ := mem_filter.mp ha
    obtain ⟨i,hi⟩ := hu a ha
    rw [map_prod,prod_ne_zero_iff] at hne
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hi,hne i (mem_univ _)⟩⟩
  have hle := (card_le_card ht).trans card_biUnion_le
  apply le_trans (Nat.cast_le.mpr hle)
  rw [Nat.cast_sum]
  simpa only [S,numOffCurve,sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => (hF i).2.2))

end
end CapSets


open Green68 MvPolynomial Finset
open scoped Classical

/-- Finite interpolation with an error estimate from the number of independent samples. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (ZMod p)) (f : Equiv.Perm (ZMod p)),
    ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 2*n ∧
      (S.filter fun x => eval ![x,f x] F ≠ 0).card^(n*n) ≤
        (univ.filter fun r : Fin (n*n) → S =>
          LinearIndependent (ZMod p) (fun i (j : Fin n × Fin n) =>
            (r i).val ^ j.1.val * (f (r i).val) ^ j.2.val)).card

/-- Uniform sparsity of independent samples subject to divisibility
of the Rédei products. Here n depends only on k. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, 0 < n ∧ ∀ η : ℝ, 0 < η → ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ (S : Finset (ZMod p)) (f : Equiv.Perm (ZMod p)),
      (∀ u : ZMod p,
        (∏ x ∈ S, (Polynomial.X - Polynomial.C (f x - u*x))) ∣
          (Polynomial.X^p - Polynomial.X)^k) →
      (((univ.filter fun r : Fin (n*n) → S =>
          LinearIndependent (ZMod p) (fun i (j : Fin n × Fin n) =>
            (r i).val ^ j.1.val * (f (r i).val) ^ j.2.val)).card) : ℝ)
         ≤ η * (p:ℝ)^(n*n)

theorem main : H1 → H2 → type_of% @Green68.green_68.variants.bounded_intersection := by
  intro sample sparse k
  obtain ⟨n,hn,h⟩ := sparse k
  let I := Fin (k+1) × Fin (k+1)
  let M := Fintype.card I
  have hM : (0:ℝ) < M := by
    change (0:ℝ) < (Fintype.card (Fin (k+1) × Fin (k+1)) : ℝ)
    positivity
  refine ⟨M * (2*n),fun ε hε => ?_⟩
  let δ := ε / M
  have hδ : 0 < δ := div_pos hε hM
  obtain ⟨p₀,hp₀⟩ := h (δ^(n*n)) (pow_pos hδ _)
  refine ⟨p₀,fun p hp hle A hA => ?_⟩
  obtain ⟨B,hB,hcov⟩ := CapSets.pieces hA
  have part (i : I) :
      ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 2*n ∧
        (numOffCurve F (B i) : ℝ) ≤ δ*p := by
    obtain ⟨hsub,hx,hy⟩ := hB i
    have hcap : MeetsLinesInAtMost k (B i) :=
      fun T hT => hA T (hT.trans hsub)
    obtain ⟨f,hf⟩ := CapSets.partial_perm hx hy
    let S := (B i).image (fun a => a 0)
    have hcount := hp₀ p hle S f (CapSets.specialize hx f hf hcap)
    obtain ⟨F,hF,hd,hc⟩ := sample p n S f
    refine ⟨F,hF,hd,?_⟩
    rw [CapSets.graph_count hx f hf]
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (mul_nonneg hδ.le (Nat.cast_nonneg _))
      (Nat.mul_ne_zero hn.ne' hn.ne')).mp
    rw [mul_pow,← Nat.cast_pow]
    exact (Nat.cast_le.mpr hc).trans hcount
  choose F hF using part
  obtain ⟨G,hG,hd,hc⟩ := CapSets.combine B hcov _ _ F hF
  refine ⟨G,hG,hd,?_⟩
  change (numOffCurve G A : ℝ) ≤ (M:ℝ) * (ε/M*p) at hc
  rwa [← mul_assoc,mul_div_cancel₀ _ hM.ne'] at hc

end OMA.R_Green68_green_68_variants_bounded_intersection_R3
