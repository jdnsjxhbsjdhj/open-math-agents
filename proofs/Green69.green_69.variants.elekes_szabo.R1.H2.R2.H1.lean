import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H2_R2

-- Credit: @qwe75983

/-!
Reflect in the midpoint of the common sum. In centered coordinates the two
linear and four cubic monomials are odd. Five vanishing conditions suffice
even if the center itself contributes one of the nine ordered pairs.
-/

section

open Finset MvPolynomial

private noncomputable def pairs (A : Finset (ℝ × ℝ)) (z : ℝ × ℝ) :=
  (A ×ˢ A).filter fun p => p.1 + p.2 = z

/-- Remove a reflected pair at a time. If only a diagonal pair remains,
the center is an automatic zero and the last condition can go anywhere.
Every function that is odd about the center and vanishes on `T` vanishes on `S`. -/
private lemma select_points (z : ℝ × ℝ) (k : ℕ) (A : Finset (ℝ × ℝ))
    (ha : 2 * k ≤ #A) (hp : 2 * k - 1 ≤ #(pairs A z)) :
    ∃ S ⊆ A, #S = 2 * k ∧ ∃ T, #T ≤ k ∧ ∀ F : ℝ × ℝ → ℝ,
      (∀ p q, p + q = z → F p = -F q) → (∀ t ∈ T, F t = 0) → ∀ x ∈ S, F x = 0 := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    by_cases h : ∃ p ∈ pairs A z, p.1 ≠ p.2
    · obtain ⟨⟨x,y⟩, hm, hne⟩ := h
      have hs : pairs A z ⊆ insert (x,y) (insert (y,x) (pairs ((A.erase x).erase y) z)) := by
        rintro ⟨a,b⟩ hab
        clear ih hne
        simp [pairs, Prod.ext_iff] at hab hm ⊢
        grind
      have := mem_product.1 (mem_filter.1 hm).1
      obtain ⟨S,hS,hc,T,ht,hT⟩ := ih ((A.erase x).erase y)
        (by clear ih; grind)
        (by have := card_le_card hs; clear ih; grind [card_insert_le])
      clear ih
      refine ⟨insert x (insert y S), by grind, by grind, insert x T,
        by grind [card_insert_le], fun F ho hz => ?_⟩
      simp only [forall_mem_insert] at hz ⊢
      exact ⟨hz.1, by linarith [ho x y (mem_filter.1 hm).2, hz.1], hT F ho hz.2⟩
    · clear ih
      push Not at h
      have : #(pairs A z) ≤ 1 := card_le_one.2 (by
        rintro ⟨a,b⟩ hp ⟨c,d⟩ hq
        simp [pairs, Prod.ext_iff] at *
        grind)
      obtain ⟨⟨x,y⟩, hxy⟩ := card_pos.1 (by omega : 0 < #(pairs A z))
      obtain rfl : x = y := h _ hxy
      obtain ⟨b,hb,hbx⟩ := exists_mem_ne (by omega : 1 < #A) x
      obtain rfl : k = 0 := by omega
      simp only [pairs, mem_filter, mem_product] at hxy
      refine ⟨{b,x}, insert_subset hb (singleton_subset_iff.2 hxy.1.1),
        card_pair_eq_two_iff.2 hbx, {b}, by simp,
        fun F ho hz => ?_⟩
      simp at hz ⊢
      exact ⟨hz, by linarith [ho x x hxy.2]⟩

/-- In centered coordinates the monomials `x, y, x³, x²y, xy², y³` are odd;
six coefficients against at most five conditions leave a nonzero solution. -/
private lemma odd_cubic (T : Finset (ℝ × ℝ)) (ht : #T ≤ 5) (z : ℝ × ℝ) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
      (∀ p ∈ T, eval ![p.1, p.2] F = 0) ∧
      ∀ p q : ℝ × ℝ, p + q = z → eval ![p.1,p.2] F = -eval ![q.1,q.2] F := by
  let x : MvPolynomial (Fin 2) ℝ := X 0 - C (z.1 / 2)
  let y : MvPolynomial (Fin 2) ℝ := X 1 - C (z.2 / 2)
  let F (v : Fin 6 → ℝ) := C (v 0) * x + C (v 1) * y + C (v 2) * x ^ 3 + C (v 3) * (x ^ 2 * y) +
    C (v 4) * (x * y ^ 2) + C (v 5) * y ^ 3
  let L : (Fin 6 → ℝ) →ₗ[ℝ] T → ℝ :=
    { toFun v p := eval ![p.1.1, p.1.2] (F v)
      map_add' _ _ := by ext; simp [F]; ring
      map_smul' _ _ := by ext; simp [F]; ring }
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp; omega))
  refine ⟨F v, fun hf => hne ?_, ?_, fun p hp => congrFun (LinearMap.mem_ker.1 hv) ⟨p,hp⟩, ?_⟩
  · have h (a b : ℝ) := congrArg (eval ![a + z.1 / 2, b + z.2 / 2]) hf
    simp [F, x, y] at h
    ext i
    fin_cases i <;> simp <;> linarith [h 1 0, h 2 0, h 0 1, h 0 2, h 1 1, h 1 (-1)]
  · have hx : x.totalDegree ≤ 1 := (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
    have hy : y.totalDegree ≤ 1 := (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
    have := totalDegree_pow x 2
    have := totalDegree_pow x 3
    have := totalDegree_pow y 2
    have := totalDegree_pow y 3
    have := totalDegree_mul (x ^ 2) y
    have := totalDegree_mul x (y ^ 2)
    simp only [F]
    repeat' apply (totalDegree_add _ _).trans <;> apply max_le
    all_goals exact (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
  · rintro p q rfl
    simp [F, x, y]
    ring

end

theorem OMA.solution : OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R2.H1 := by
  intro A ha z hp
  obtain ⟨S,hs,hc,T,ht,hT⟩ := select_points z 5 A ha hp
  obtain ⟨F,hf,hd,htz,ho⟩ := odd_cubic T ht z
  exact ⟨S,hs,hc,F,hf,hd,hT _ ho htz⟩
