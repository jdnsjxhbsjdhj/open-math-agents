import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3_H1_R1

/-! A generic shear identifies four-point lines with fourfold dual crossings. -/

open EuclideanGeometry
open scoped Classical

private lemma coord_ext {p q : ℝ²} (h : p 0 = q 0) (k : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h
  · exact k

private lemma plane_incidence (t x y : ℝ) (p q : ℝ²)
    (hp : (p 0 + t * p 1) * x + p 1 = y)
    (hq : (q 0 + t * q 1) * x + q 1 = y)
    (hn : (q 0 + t * q 1) - (p 0 + t * p 1) ≠ 0) (r : ℝ²) :
    r ∈ line[ℝ, p, q] ↔ (r 0 + t * r 1) * x + r 1 = y := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    simp [AffineMap.lineMap_apply_module]
    linear_combination (1-s)*hp + s*hq
  · intro hr
    let s := ((r 0 + t * r 1) - (p 0 + t * p 1)) /
      ((q 0 + t * q 1) - (p 0 + t * p 1))
    have hs : s * ((q 0 + t * q 1) - (p 0 + t * p 1)) =
        (r 0 + t * r 1) - (p 0 + t * p 1) := div_mul_cancel₀ _ hn
    have hy : (1-s)*p 1 + s*q 1 = r 1 := by
      linear_combination (1-s)*hp + s*hq - hr - x*hs
    refine ⟨s, coord_ext ?_ ?_⟩ <;> simp [AffineMap.lineMap_apply_module]
    · linear_combination hs - t*hy
    · linear_combination hy

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R3_H1_R1.H1 := by
  intro S cap
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  let u (p : ℝ²) := p 0 + t * p 1
  have hu : Set.InjOn u ↑S := by
    intro p hp q hq h
    unfold u at h
    by_cases e : p 1 = q 1
    · rw [e] at h
      exact coord_ext (add_right_cancel h) e
    · apply False.elim (ht ?_)
      refine Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, ?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr e)).2
      linarith
  let f (p : ℝ²) := (u p, p 1)
  have hf : Set.InjOn f ↑S := fun _ a _ b h => hu a b (congrArg Prod.fst h)
  let B (v : ℝ × ℝ) := S.filter (fun p => u p * v.1 + p 1 = v.2)
  have count (v : ℝ × ℝ) :
      ((S.image f).filter (fun p => p.1 * v.1 + p.2 = v.2)).card = (B v).card := by
    rw [Finset.filter_image]
    exact Finset.card_image_of_injOn (hf.mono (Finset.filter_subset ..))
  let D := linesWithPointsFor 4 ↑S
  have fin : D.Finite := by
    apply (S.finite_toSet.image2 (fun p q => line[ℝ,p,q]) S.finite_toSet).subset
    rintro L ⟨⟨p,a,q,b,_,e⟩,_⟩
    exact ⟨p,a,q,b,e⟩
  have rep (L : D) : ∃ v : ℝ × ℝ, ∀ r : ℝ², r ∈ L.val ↔ u r * v.1 + r 1 = v.2 := by
    obtain ⟨⟨p,a,q,b,n,e⟩,_⟩ := L.property
    have h : u q - u p ≠ 0 := sub_ne_zero.mpr (fun h => n (hu b a h).symm)
    let x := (p 1 - q 1) / (u q - u p)
    have hx : x * (u q - u p) = p 1 - q 1 := div_mul_cancel₀ _ h
    refine ⟨(x,u p*x+p 1), fun r => ?_⟩
    rw [← e]
    exact plane_incidence t x _ p q rfl (by change u q*x+q 1 = u p*x+p 1; linarith) h r
  choose v hv using rep
  have vi : Function.Injective v := by
    intro L M h
    apply Subtype.ext
    ext r
    rw [hv L, hv M, h]
  let := fin.fintype
  refine ⟨S.image f,Finset.univ.image v,Finset.card_image_of_injOn hf, ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨p,a,rfl⟩ _ ⟨q,b,rfl⟩ h
    exact congrArg f (hu a b h)
  · intro x y
    rw [count (x,y)]
    by_contra! bad
    obtain ⟨T,h,hc⟩ := Finset.exists_subset_card_eq bad
    obtain ⟨p,a,q,b,n⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
    simp only [B,Finset.subset_iff,Finset.mem_filter] at h
    apply cap T (fun r hr => (h hr).1) T.finite_toSet (by simpa using hc)
    apply (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).2
    refine ⟨p, q -ᵥ p, fun r hr => ?_⟩
    obtain ⟨s,hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      ((plane_incidence t x y p q (h a).2 (h b).2
        (sub_ne_zero.mpr fun e => n (hu (h b).1 (h a).1 e).symm) r).2 (h hr).2)
    exact ⟨s,hs.symm⟩
  · intro z hz
    obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hz
    rw [count, ← Set.ncard_coe_finset]
    convert L.property.2 using 2
    ext r
    simp [B,hv L,and_comm]
  · simp [Finset.card_image_of_injective _ vi,Set.ncard,D]
