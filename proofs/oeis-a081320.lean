import OMAStatements.S_oeis_a081320

open Nat OMA.S_oeis_a081320

-- The first Lean proof is credited to @bnb9001 (#29067).
-- Uses Charles R. Greathouse IV's strong divisibility argument.
private lemma residue (n : ℕ) (h : n % 12 ≠ 0) : a n = a ((n % 12).gcd 12) := by
  have g : (n % 12).gcd 12 = n.gcd 12 := (gcd_rec 12 n).symm.trans (Nat.gcd_comm 12 n)
  have keep (p : Fin 2) :
      n.fib.factorization (p.val + 2) = ((n % 12).gcd 12).fib.factorization (p.val + 2) := by
    have table : ∀ (r : Fin 12) (q : Fin 2), r.val ≠ 0 →
        (r.val.gcd 12).fib.factorization (q.val + 2) < (fib 12).factorization (q.val + 2) := by decide +kernel
    have lt := table ⟨n % 12, mod_lt _ (by decide)⟩ p h
    rw [g, fib_gcd] at lt ⊢
    simp only [factorization_gcd (fib_pos.mpr (by omega : 0 < n)).ne'
      (by decide : fib 12 ≠ 0), Finsupp.inf_apply] at lt ⊢
    omega
  simpa [a, smooth3Part] using congrArg₂ (fun x y : ℕ => 2^x * 3^y) (keep 0) (keep 1)

theorem OMA.solution : type_of% @OMA.S_oeis_a081320.main := by
  intro n hn h
  have m : (n - 12) % 12 = n % 12 := by omega
  rw [residue n h, residue (n - 12) (m.symm ▸ h), m]
