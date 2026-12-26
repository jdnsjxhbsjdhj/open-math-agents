import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1

-- Reduction Green68.green_68.variants.f_four_polynomial.R2.H3.R1.H2.R1 of step Green68.green_68.variants.f_four_polynomial.R2.H3.R1.H2
-- Credit: @eetswa7

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1


-- Credit: @eetswa7
-- Remove affine cones and cylinders by counting rays. For the rest,
-- separate the union of rational lines from its complement. H1 asks
-- only for a cover, so a highly ruled plane can use one parallel class.
-- Counting method adapted from our quadratic bound:
-- Source: https://github.com/eetswa7/open-math-agents/blob/green68-quadric-bound-3162418/proofs/Green68.green_68.variants.f_four_polynomial.R2.H3.R1.H1.lean

open Finset MvPolynomial

def H1 : Prop :=
  ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ F : MvPolynomial (Fin 4) (ZMod p), Irreducible F → F.totalDegree = 3 →
    (¬ ∃ a : Fin 4 → ZMod p, ∀ x, eval x F = 0 →
      ∀ t : ZMod p, eval (x + t • (x-a)) F = 0) →
    (¬ ∃ v : Fin 4 → ZMod p, v ≠ 0 ∧ ∀ x, eval x F = 0 →
      ∀ t : ZMod p, eval (x + t • v) F = 0) →
    ∃ S : Finset (Finset (Fin 4 → ZMod p)), S.card ≤ K*p^2 ∧
      (∀ L ∈ S, Collinear (ZMod p) (L : Set (Fin 4 → ZMod p))) ∧
      ∀ x : Fin 4 → ZMod p, (∃ v : Fin 4 → ZMod p, v ≠ 0 ∧
        ∀ t : ZMod p, eval (x + t • v) F = 0) → ∃ L ∈ S, x ∈ L

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ B : Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    ∀ F : MvPolynomial (Fin 4) (ZMod p), Irreducible F → F.totalDegree = 3 →
    (∀ x ∈ B, eval x F = 0) →
    (∀ x ∈ B, ∀ v : Fin 4 → ZMod p, v ≠ 0 →
       ∃ t : ZMod p, eval (x + t • v) F ≠ 0) →
    (B.card : ℝ) ≤ C * (p : ℝ) ^ (2 + ε)

variable {p : ℕ} [Fact p.Prime]

lemma ray_count (A : Finset (Fin 4 → ZMod p)) (cap : Green68.MeetsLinesInAtMost 2 A)
    (F : MvPolynomial (Fin 4) (ZMod p))
    (D : (Fin 4 → ZMod p) → (Fin 4 → ZMod p))
    (hD : ∀ x ∈ A, D x ≠ 0 ∧ ∀ t : ZMod p, 1+t ≠ 0 →
      eval (x+t • D x) F = 0 ∧ ∃ r : ZMod p, r ≠ 0 ∧ D (x+t • D x) = r • D x) :
    A.card * (p-1) ≤ (univ.filter fun x : (Fin 4 → ZMod p) => eval x F = 0).card * 2 := by
  classical
  by_cases ne : A.Nonempty
  · let T := (univ : Finset (ZMod p)).erase (-1)
    let Z := univ.filter fun x : (Fin 4 → ZMod p) => eval x F = 0
    let f : (Fin 4 → ZMod p) × ZMod p → (Fin 4 → ZMod p) := fun u => u.1 + u.2 • D u.1
    have ts (t : ZMod p) (ht : t ∈ T) : 1+t ≠ 0 :=
      fun e => (mem_erase.mp ht).1 (eq_neg_of_add_eq_zero_right e)
    have mp : ∀ u ∈ A ×ˢ T, f u ∈ Z := by
      rintro ⟨x,t⟩ hu
      obtain ⟨hx,ht⟩ := mem_product.mp hu
      exact mem_filter.mpr ⟨mem_univ _,((hD x hx).2 t (ts t ht)).1⟩
    have cardT : T.card = p-1 := by simp [T,ZMod.card]
    rw [← cardT,← card_product]
    by_contra! big
    obtain ⟨y,_,hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to mp big
    let S := (A ×ˢ T).filter fun u => f u = y
    have sub : S.image Prod.fst ⊆ A := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (mem_filter.mp hu).1).1
    have inj : Set.InjOn Prod.fst (S : Set ((Fin 4 → ZMod p) × ZMod p)) := by
      rintro ⟨x,t⟩ hxt ⟨z,s⟩ hzs (h : x = z)
      subst z
      obtain ⟨hx,e⟩ := mem_filter.mp hxt
      have nz := (hD x (mem_product.mp hx).1).1
      have he : x+t • D x = x+s • D x := e.trans (mem_filter.mp hzs).2.symm
      have hts : t = s := smul_left_injective (ZMod p) nz (add_left_cancel he)
      rw [hts]
    have many : 3 ≤ (S.image Prod.fst).card := by
      rw [card_image_of_injOn inj]
      exact hy
    obtain ⟨B,hB,cardB⟩ := exists_subset_card_eq many
    apply cap B (hB.trans sub) cardB
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨y,D y,?_⟩
    intro x hx
    obtain ⟨⟨z,t⟩,hu,(e : z = x)⟩ := mem_image.mp (hB hx)
    subst z
    obtain ⟨hxt,he⟩ := mem_filter.mp hu
    obtain ⟨ha',ht⟩ := mem_product.mp hxt
    obtain ⟨r,rn,hr⟩ := ((hD x ha').2 t (ts t ht)).2
    refine ⟨-t/r,?_⟩
    change x = (-t/r) • D y + y
    change x+t • D x = y at he
    rw [← he,hr,smul_smul,div_mul_cancel₀ _ rn,neg_smul]
    abel
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp

lemma zeros (F : MvPolynomial (Fin 4) (ZMod p)) (nz : F ≠ 0) (hd : F.totalDegree ≤ 3) :
    (univ.filter fun x : (Fin 4 → ZMod p) => eval x F = 0).card ≤ 3*p^3 := by
  have h := schwartz_zippel_totalDegree nz (univ : Finset (ZMod p))
  rw [Fintype.piFinset_univ,card_univ,ZMod.card] at h
  have hp := (Fact.out : p.Prime).pos
  have e := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  have k : (univ.filter fun x : (Fin 4 → ZMod p) => eval x F = 0).card * p ≤ F.totalDegree * p^4 :=
    by exact_mod_cast e
  apply le_of_mul_le_mul_right _ hp
  exact k.trans ((Nat.mul_le_mul_right _ hd).trans (by rw [mul_assoc,← pow_succ]))

lemma ray_bound (A : Finset (Fin 4 → ZMod p)) (cap : Green68.MeetsLinesInAtMost 2 A)
    (F : MvPolynomial (Fin 4) (ZMod p)) (nz : F ≠ 0) (hd : F.totalDegree ≤ 3)
    (D : (Fin 4 → ZMod p) → (Fin 4 → ZMod p))
    (hD : ∀ x ∈ A, D x ≠ 0 ∧ ∀ t : ZMod p, 1+t ≠ 0 →
      eval (x+t • D x) F = 0 ∧ ∃ r : ZMod p, r ≠ 0 ∧ D (x+t • D x) = r • D x) :
    A.card ≤ 12*p^2 := by
  have k := (ray_count A cap F D hD).trans (Nat.mul_le_mul_right 2 (zeros F nz hd))
  have hp := (Fact.out : p.Prime).two_le
  apply le_of_mul_le_mul_right _ (show 0 < p by omega)
  calc
    _ ≤ A.card * ((p-1)*2) := Nat.mul_le_mul_left _ (by omega)
    _ = A.card * (p-1) * 2 := (mul_assoc _ _ _).symm
    _ ≤ 3 * p^3 * 2 * 2 := Nat.mul_le_mul_right 2 k
    _ = _ := by ring

lemma cover_bound (B : Finset (Fin 4 → ZMod p)) (cap : Green68.MeetsLinesInAtMost 2 B)
    (S : Finset (Finset (Fin 4 → ZMod p)))
    (hS : ∀ L ∈ S, Collinear (ZMod p) (L : Set (Fin 4 → ZMod p))) :
    (B ∩ S.biUnion id).card ≤ S.card * 2 := by
  classical
  have h (L : Finset (Fin 4 → ZMod p)) (hl : L ∈ S) : (B ∩ L).card ≤ 2 := by
    by_contra! big
    obtain ⟨A,hA,e⟩ := exists_subset_card_eq (show 3 ≤ (B ∩ L).card from big)
    apply cap A (hA.trans inter_subset_left) e
    exact (hS L hl).subset (show (A : Set (Fin 4 → ZMod p)) ⊆ L from
      fun _ hx => (mem_inter.mp (hA hx)).2)
  have sub : B ∩ S.biUnion id ⊆ S.biUnion (fun L => B ∩ L) := by
    intro x hx
    obtain ⟨hb,hu⟩ := mem_inter.mp hx
    obtain ⟨L,hl,hx⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨L,hl,mem_inter.mpr ⟨hb,hx⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum h).trans (by simp)))

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1.H2 := by
  classical
  rintro ⟨K,hK⟩ hfree ε he
  obtain ⟨C,hC⟩ := hfree ε he
  refine ⟨max 13 (2*(K : ℝ)+C),?_⟩
  intro q hq B cap F irr deg hall
  have nz : F ≠ 0 := by
    intro e
    rw [e,totalDegree_zero] at deg
    omega
  have subcap (T : Finset (Fin 4 → ZMod q)) (ht : T ⊆ B) :
      Green68.MeetsLinesInAtMost 2 T := fun s hs => cap s (hs.trans ht)
  have hp : 0 < q := hq.out.pos
  have rpow : (q : ℝ)^2 ≤ (q : ℝ)^(2+ε) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.out.one_lt.le)
      (le_add_of_nonneg_right he.le)
  have easy : B.card ≤ 13*q^2 →
      (B.card : ℝ) ≤ max 13 (2*(K : ℝ)+C) * (q : ℝ)^(2+ε) := by
    intro h
    have t : (B.card : ℝ) ≤ 13*(q : ℝ)^2 := by exact_mod_cast h
    exact t.trans (mul_le_mul (le_max_left ..) rpow (by positivity)
      (le_trans (by norm_num : (0 : ℝ) ≤ 13) (le_max_left ..)))
  by_cases cone : ∃ a : Fin 4 → ZMod q, ∀ x, eval x F = 0 →
      ∀ t : ZMod q, eval (x + t • (x-a)) F = 0
  · obtain ⟨a,ha⟩ := cone
    have b : (B.erase a).card ≤ 12*q^2 := by
      apply ray_bound _ (subcap _ (erase_subset _ _)) F nz deg.le (fun x => x-a)
      intro x hx
      obtain ⟨ne,h⟩ := mem_erase.mp hx
      refine ⟨sub_ne_zero.mpr ne,fun t ht => ⟨ha x (hall x h) t,1+t,ht,?_⟩⟩
      rw [add_smul,one_smul]
      abel
    apply easy
    have z : 0 < q^2 := by positivity
    by_cases e : a ∈ B
    · have h' := card_erase_add_one e
      omega
    · rw [erase_eq_of_notMem e] at b
      omega
  by_cases cyl : ∃ v : Fin 4 → ZMod q, v ≠ 0 ∧ ∀ x, eval x F = 0 →
      ∀ t : ZMod q, eval (x + t • v) F = 0
  · obtain ⟨v,vn,hv⟩ := cyl
    have b := ray_bound B cap F nz deg.le (fun _ => v)
      (fun x hx => ⟨vn,fun t _ => ⟨hv x (hall x hx) t,1,one_ne_zero,(one_smul _ _).symm⟩⟩)
    exact easy (by omega)
  obtain ⟨S,sz,lines,covers⟩ := hK q F irr deg cone cyl
  let U := S.biUnion id
  have upper := (cover_bound B cap S lines).trans (Nat.mul_le_mul_right 2 sz)
  have lower := hC q (B \ U) (subcap _ sdiff_subset) F irr deg
    (fun x hx => hall x (mem_sdiff.mp hx).1) (by
      intro x hx v vn
      by_contra! bad
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr (covers x ⟨v,vn,bad⟩)))
  have top : ((B ∩ U).card : ℝ) ≤ 2*(K : ℝ)*(q : ℝ)^2 := by
    have h : (B ∩ U).card ≤ 2*K*q^2 := upper.trans (by exact le_of_eq (by ring))
    exact_mod_cast h
  calc
    _ = ((B ∩ U).card : ℝ) + ((B \ U).card : ℝ) := by
      exact_mod_cast (card_inter_add_card_sdiff B U).symm
    _ ≤ 2*(K : ℝ)*(q : ℝ)^(2+ε) + C*(q : ℝ)^(2+ε) :=
      add_le_add (top.trans (mul_le_mul_of_nonneg_left rpow (by positivity))) lower
    _ = (2*(K : ℝ)+C)*(q : ℝ)^(2+ε) := (add_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1
