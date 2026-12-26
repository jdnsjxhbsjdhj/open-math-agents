import OMAStatements.S_mo_422449

/-!
Source: https://mathoverflow.net/questions/422449
Credit: @Kay0k1

A phantom map out of a sequential colimit is measured by lim^1 of a tower of groups of maps (Milnor sequence). First clause: for every tower of compact Hausdorff abelian groups with continuous transition maps, the map x to (x_n - f_n x_(n+1)) is surjective, so lim^1 vanishes. This covers towers of finite or profinite groups, the situation met for targets whose mapping groups are finite or profinite, as for many K(n)-local targets. Second clause: for the tower of integers with multiplication by p >= 2 this map is not surjective, so without compactness lim^1 is nonzero.

Caveats: the Milnor sequence and the topology of the relevant mapping groups are not formalized. This is a criterion for absence of phantom maps and does not decide whether the T(n)-local or K(n)-local category has any.
-/

theorem OMA.solution : type_of% @OMA.S_mo_422449.main := by
  constructor
  · intro A _ _ _ _ _ f hf y
    let S : ℕ → Set (∀ n, A n) := fun N => {x | ∀ n < N, x n - f n (x (n+1)) = y n}
    have closed : ∀ N, IsClosed (S N) := by
      intro N
      have : S N = ⋂ n, ⋂ (_ : n < N), {x : ∀ n, A n | x n - f n (x (n+1)) = y n} := by
        ext x; simp [S]
      rw [this]
      refine isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
      exact (continuous_apply n).sub ((hf n).comp (continuous_apply (n+1)))
    have ne : ∀ N, (S N).Nonempty := by
      intro N
      have step : ∀ N (z : ∀ n, A n), ∃ x : ∀ n, A n, (∀ n < N, x n - f n (x (n+1)) = y n) ∧ ∀ n, N ≤ n → x n = z n := by
        intro N
        induction N with
        | zero => exact fun z => ⟨z, by simp, fun _ _ => rfl⟩
        | succ N ih =>
          intro z
          obtain ⟨x, hx, hz⟩ := ih (Function.update z N (y N + f N (z (N+1))))
          refine ⟨x, ?_, ?_⟩
          · intro n hn
            rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | rfl
            · exact hx n h
            · rw [hz n le_rfl, hz (n+1) (by omega), Function.update_self,
                Function.update_of_ne (by omega)]
              abel
          · intro n hn
            rw [hz n (by omega), Function.update_of_ne (by omega)]
      obtain ⟨x, hx, _⟩ := step N 0
      exact ⟨x, hx⟩
    have mono : ∀ N, S (N+1) ⊆ S N := fun N x hx n hn => hx n (by omega)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S mono ne
      (closed 0).isCompact closed
    refine ⟨x, funext fun n => ?_⟩
    exact Set.mem_iInter.mp hx (n+1) n (by omega)
  · intro p hp hsurj
    classical
    let d : Set ℕ → ℕ → ℤ := fun s n => if n ∈ s then 1 else 0
    choose x hx using fun s => hsurj (d s)
    have rec_eq : ∀ s n, x s n = d s n + p * x s (n+1) := by
      intro s n
      have := congrFun (hx s) n
      dsimp only at this
      omega
    have inj : Function.Injective (fun s => x s 0) := by
      intro s t h
      have all : ∀ n, x s n = x t n ∧ (n ∈ s ↔ n ∈ t) := by
        have step : ∀ n, x s n = x t n → x s (n+1) = x t (n+1) ∧ (n ∈ s ↔ n ∈ t) := by
          intro n hn
          rw [rec_eq s n, rec_eq t n] at hn
          have e : d s n - d t n = p * (x t (n+1) - x s (n+1)) := by rw [mul_sub]; omega
          have small : |d s n - d t n| < p := by
            have : |d s n - d t n| ≤ 1 := by
              simp only [d]; split <;> split <;> simp
            omega
          have z : d s n - d t n = 0 :=
            Int.eq_zero_of_abs_lt_dvd ⟨_, e⟩ small
          constructor
          · rw [z] at e
            have := (mul_eq_zero.mp e.symm).resolve_left (by omega)
            omega
          · simp only [d] at z
            by_cases a : n ∈ s <;> by_cases b : n ∈ t <;> simp [a, b] at z ⊢
        have eqx : ∀ n, x s n = x t n := by
          intro n
          induction n with
          | zero => exact h
          | succ n ih => exact (step n ih).1
        exact fun n => ⟨eqx n, (step n (eqx n)).2⟩
      exact Set.ext fun n => (all n).2
    obtain ⟨e, he⟩ := Countable.exists_injective_nat ℤ
    exact Function.cantor_injective (fun s => e (x s 0)) (he.comp inj)
