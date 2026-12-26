import OMAStatements.S_mo_339565

/-!
Source: https://mathoverflow.net/questions/339565
Credit: @Kay0k1

Rank one, Borel parabolic, arbitrary complex highest weight. Classify
all weight submodules of the sl2 Verma module by their weight supports.
Each weight space is a line spanned by F^n v; F raises the index,
and E on index n+1 has coefficient (n+1)(lambda-n). The only possible
proper nonzero support is the tail starting at m+1 for lambda=m a
nonnegative integer. Its highest weight is -m-2. Thus the weight
submodule lattice gives length two with each factor once there, and
length one otherwise. No higher rank KL formula is asserted.
-/

open OMA.S_mo_339565


theorem OMA.solution : type_of% @OMA.S_mo_339565.main := by
  intro l S
  classical
  constructor
  · rintro ⟨up,down⟩
    by_cases h : ∃ n, n ∈ S
    · have tail : ∀ n, n ∈ S ↔ Nat.find h ≤ n := by
        intro n
        refine ⟨fun hn => Nat.find_min' h hn, ?_⟩
        intro hn
        induction n, hn using Nat.le_induction with
        | base => exact Nat.find_spec h
        | succ n _ ih => exact up n ih
      cases e : Nat.find h with
      | zero =>
        right; left
        ext n
        simp [tail, e]
      | succ m =>
        right; right
        refine ⟨m, ?_, ?_⟩
        · by_contra ne
          have hm : m+1 ∈ S := (tail _).2 (by omega)
          have hpos : (m : ℂ)+1 ≠ 0 := by
            exact_mod_cast (Nat.succ_ne_zero m)
          have := (tail m).1 (down m hm (mul_ne_zero hpos (sub_ne_zero.mpr ne)))
          omega
        · ext n
          rw [tail, e]
          exact Iff.rfl
    · left
      ext n
      exact iff_of_false (fun hn => h ⟨n,hn⟩) (by simp)
  · rintro (rfl|rfl|⟨m,rfl,rfl⟩)
    · simp [Stable]
    · simp [Stable]
    · constructor
      · intro n hn
        exact Nat.lt_succ_of_lt hn
      · intro n hn nz
        change m < n+1 at hn
        change m < n
        have hne : m ≠ n := by
          intro e
          subst n
          simp at nz
        omega
