import OMAStatements.S_mo_287168

open OMA.S_mo_287168

open OMA.S_mo_287168 in
theorem OMA.solution : type_of% @OMA.S_mo_287168.main := by
  intro A _ n δ x hcomm hx h2 a ha
  have swap : ∀ (F : Fin n → Fin n → A), (∑ i, ∑ j, a i j * F i j) = ∑ i, ∑ j, a i j * F j i := by
    intro F
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [ha]))
  have leib2 : ∀ (i j : Fin n) (u f : A), δ i (δ j (u * f)) =
      u * δ i (δ j f) + δ i u * δ j f + δ j u * δ i f + δ i (δ j u) * f := by
    intro i j u f
    simp only [Derivation.leibniz, map_add, smul_eq_mul]
    ring
  have adjeq : ∀ (b : Fin n → A) (c f : A),
      adj δ a b c f = op δ a (fun i => 2 * (∑ j, δ j (a i j)) - b i)
        ((∑ i, ∑ j, δ i (δ j (a i j))) - (∑ i, δ i (b i)) + c) f := by
    intro b c f
    have s1 : (∑ i, ∑ j, δ i (a i j) * δ j f) = ∑ i, ∑ j, δ j (a i j) * δ i f := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [ha]))
    have s2 : (∑ i, (2 * (∑ j, δ j (a i j)) - b i) * δ i f) =
        2 * (∑ i, ∑ j, δ j (a i j) * δ i f) - ∑ i, b i * δ i f := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    have s3 : (∑ i, δ i (b i * f)) = (∑ i, b i * δ i f) + (∑ i, δ i (b i)) * f := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    unfold adj op
    simp only [leib2, Finset.sum_add_distrib]
    rw [s1, s2, s3]
    simp only [← Finset.sum_mul]
    ring
  have selfiff : ∀ (b : Fin n → A) (c : A), (∀ f, adj δ a b c f = op δ a b c f) ↔
      ∀ i, b i = ∑ j, δ j (a i j) := by
    intro b c
    constructor
    · intro H k
      set β : Fin n → A := fun i => 2 * (∑ j, δ j (a i j)) - b i with hβ
      set c1 := (∑ i, ∑ j, δ i (δ j (a i j))) - (∑ i, δ i (b i)) + c with hc1
      have H' : ∀ f, op δ a β c1 f = op δ a b c f := fun f => (adjeq b c f).symm.trans (H f)
      have d1 : ∀ i, δ i (1 : A) = 0 := fun i => (δ i).map_one_eq_zero
      have hc : c1 = c := by
        have := H' 1
        simpa [op, d1] using this
      have hk := H' (x k)
      have d2 : ∀ i j, δ i (δ j (x k)) = 0 := by
        intro i j
        rw [hx]
        split_ifs
        · exact d1 i
        · exact map_zero _
      have first : ∀ e : Fin n → A, (∑ i, e i * δ i (x k)) = e k := by
        intro e
        simp [hx]
      simp only [op, d2, mul_zero, Finset.sum_const_zero, zero_add, first, hc] at hk
      have hk' : β k = b k := add_right_cancel hk
      simp only [hβ] at hk'
      refine h2.mul_left_cancel ?_
      linear_combination -hk'
    · intro hb f
      rw [adjeq]
      have e1 : (fun i => 2 * (∑ j, δ j (a i j)) - b i) = b := by
        funext i
        rw [hb i]
        ring
      have e2 : (∑ i, ∑ j, δ i (δ j (a i j))) = ∑ i, δ i (b i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hb i, map_sum]
      rw [e1, e2, sub_self, zero_add]
  refine ⟨?_, adjeq, selfiff, ?_⟩
  · intro g b c
    refine ⟨(↑g⁻¹ : A) * op δ a b c g, fun f => ?_⟩
    have inv : (↑g⁻¹ : A) * (g : A) = 1 := g.inv_mul
    have t1 : (↑g⁻¹ : A) * (∑ i, ∑ j, a i j * δ i (δ j (g * f))) =
        (∑ i, ∑ j, a i j * δ i (δ j f))
        + (∑ i, ∑ j, a i j * (((↑g⁻¹ : A) * δ i g) * δ j f))
        + (∑ i, ∑ j, a i j * (((↑g⁻¹ : A) * δ j g) * δ i f))
        + ((↑g⁻¹ : A) * (∑ i, ∑ j, a i j * δ i (δ j (g : A)))) * f := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [leib2]
      linear_combination (a i j * δ i (δ j f)) * inv
    have t2 : (↑g⁻¹ : A) * (∑ i, b i * δ i (g * f)) =
        (∑ i, b i * δ i f) + ((↑g⁻¹ : A) * (∑ i, b i * δ i (g : A))) * f := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      linear_combination (b i * δ i f) * inv
    have s := swap (fun i j => ((↑g⁻¹ : A) * δ i g) * δ j f)
    have t3 : (∑ i, (b i + 2 * ∑ j, a i j * ((↑g⁻¹ : A) * δ j g)) * δ i f) =
        (∑ i, b i * δ i f) + 2 * ∑ i, ∑ j, a i j * (((↑g⁻¹ : A) * δ j g) * δ i f) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [add_mul, mul_assoc, Finset.sum_mul]
      simp only [mul_assoc]
    unfold op
    rw [mul_add, mul_add, t1, t2, t3, s]
    ring
  · intro b b' c c' H H'
    have e : b = b' := by
      funext i
      rw [(selfiff b c).1 H i, (selfiff b' c').1 H' i]
    refine ⟨e, fun f => ?_⟩
    subst e
    unfold op
    ring
