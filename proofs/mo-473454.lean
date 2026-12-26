import OMAStatements.S_mo_473454

/-!
The degree-one generators suffice. Compare the two sums giving 9 in
Jaume Gotanegra's answer https://mathoverflow.net/a/514872 and then use
Bertrand's postulate to express each odd prime as a sum of distinct
smaller entries. No higher-degree homogenization is needed.
-/

open Finset MvPolynomial OMA.S_mo_473454

private lemma ternary (S : Finset ℕ) (m : ℕ →₀ ℕ) :
    coeff m (∑ i ∈ S, X i : MvPolynomial ℕ ℂ) = 0 ∨
    coeff m (∑ i ∈ S, X i : MvPolynomial ℕ ℂ) = 1 := by
  rw [coeff_sum]
  by_cases h : ∃ i, Finsupp.single i 1 = m
  · obtain ⟨i,rfl⟩ := h
    have inj := Finsupp.single_left_injective (α := ℕ) (one_ne_zero : (1:ℕ) ≠ 0)
    simp only [coeff_X, inj.eq_iff, sum_ite_eq']
    split <;> simp
  · push Not at h
    simp [coeff_X,h]

private lemma transfer {y : ℕ → ℂ} (hy : ∀ f ∈ Ideal.span K, eval y f = 0)
    (S T : Finset ℕ) (h : ∑ i ∈ S, primePoint i = ∑ i ∈ T, primePoint i) :
    ∑ i ∈ S, y i = ∑ i ∈ T, y i := by
  have hom (U : Finset ℕ) : IsHomogeneous (∑ i ∈ U, X i : MvPolynomial ℕ ℂ) 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X _ _
  have he : (∑ i ∈ S, X i) - (∑ i ∈ T, X i) ∈ K := by
    refine ⟨⟨1, le_rfl, (hom S).sub (hom T)⟩, ?_, by simp [h]⟩
    intro m
    rw [coeff_sub]
    rcases ternary S m with a|a <;> rcases ternary T m with b|b <;> simp [a,b]
  simpa [sub_eq_zero] using hy _ (Ideal.subset_span he)

private lemma represent (w : ℕ → ℕ) (hw : w 0 = 1)
    (hp : ∀ p : ℕ, p.Prime → ∃ i, w i = p) (n : ℕ) :
    ∃ S : Finset ℕ, ∑ i ∈ S, w i = n ∧
      ∀ i ∈ S, w i ≤ n ∧ (2 < n → Odd n → w i < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 1
    · interval_cases n
      · exact ⟨∅,by simp⟩
      · exact ⟨{0},by simp [hw]⟩
    obtain ⟨p,prime,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
    obtain ⟨j,hj⟩ := hp p prime
    obtain ⟨S,hs,hm⟩ := ih (n-p) (by omega)
    have hn : j ∉ S := by
      intro he
      have := (hm j he).1
      omega
    refine ⟨insert j S,by rw [sum_insert hn,hj,hs]; omega,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | h'
    · exact ⟨by omega,fun _ ⟨m, hm'⟩ => by omega⟩
    · have := (hm i h').1
      exact ⟨by omega,fun _ _ => by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_473454.main := by
  ext y
  change (y 0 = 1 ∧ ∀ f ∈ Ideal.span K, eval y f = 0) ↔ y = primePoint
  constructor
  · rintro ⟨h0,hy⟩
    have h3 := transfer hy {0,1} {2} (by norm_num [primePoint])
    have h7 := transfer hy {1,3} {4} (by norm_num [primePoint])
    have h9 := transfer hy {0,2,3} {1,4} (by norm_num [primePoint])
    norm_num [h0] at h3 h7 h9
    have h2 : y 1 = 2 := by linear_combination h7 - h9 - h3
    let w (i : ℕ) := if i = 0 then 1 else Nat.nth Nat.Prime (i-1)
    have hw (i : ℕ) : primePoint i = (w i : ℂ) := by simp [primePoint,w, apply_ite Nat.cast]
    have cover (p : ℕ) (hp : p.Prime) : ∃ i, w i = p :=
      ⟨Nat.count Nat.Prime p + 1,by simp [w,Nat.nth_count hp]⟩
    funext i
    induction i using (measure w).wf.induction with
    | h i ih =>
      by_cases hi : i = 0
      · simp [hi,primePoint,h0]
      have hp : (w i).Prime := by simp [w,hi]
      by_cases hx : w i = 2
      · have he := transfer hy {i} {1} (by rw [sum_singleton,sum_singleton,hw,hx]; norm_num [primePoint])
        simpa [hw,hx,h2] using he
      obtain ⟨S,hs,hb⟩ := represent w rfl cover (w i)
      have he := transfer hy {i} S (by simp [hw,← Nat.cast_sum,hs])
      rw [sum_singleton] at he
      rw [he]
      calc
        _ = ∑ j ∈ S, primePoint j := by
          refine sum_congr rfl fun j hj => ih j ?_
          exact (hb j hj).2 (lt_of_le_of_ne hp.two_le (Ne.symm hx)) (hp.odd_of_ne_two hx)
        _ = _ := by simp [hw,← Nat.cast_sum,hs]
  · rintro rfl
    refine ⟨by simp [primePoint], fun f hf => ?_⟩
    have h : Ideal.span K ≤ RingHom.ker (eval primePoint) :=
      Ideal.span_le.mpr fun _ hg => hg.2.2
    exact h hf
