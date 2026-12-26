import OMAStatements.S_mo_492055

/-!
Source: https://mathoverflow.net/questions/492055
Credit: @Kay0k1

Structural and closure properties of the class of Pi^0_2 singleton sets of natural
numbers, defined via computable predicates R : (N x N) x N -> Bool evaluated on
finite characteristic-function bitmask prefixes sum_{i < m+n+1} [X i] * 2^i:
(1) Every computable set is a Pi^0_2 singleton;
(2) Every computably enumerable (1-REA) set (given by a computable stage predicate
    g : N x N -> Bool with k in A <-> exists s, g (k, s) = true) is a Pi^0_2 singleton;
(3) Closure under complement (so every co-c.e. / Pi^0_1 set is also a Pi^0_2 singleton);
(4) Uniqueness of the represented set (each predicate defines at most one set).
Establishes core structural properties of Pi^0_2 singletons containing 1-REA sets;
does not classify intermediate classes between alpha-REA sets and Pi^0_2 singletons.
-/

section

open OMA.S_mo_492055

lemma mo_pb (X : ℕ → Bool) : ∀ n, prefixBits X n + prefixBits (fun k => !X k) n + 1 = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    have := mo_pb X n
    cases h : X n <;> simp [prefixBits, h, pow_succ] <;> omega

lemma mo_tb (X : ℕ → Bool) : ∀ n k, k < n → (prefixBits X n).testBit k = X k
  | 0, _, h => by omega
  | n + 1, k, h => by
    have := mo_pb X n
    have := Nat.testBit_lt_two_pow (show prefixBits X n < 2 ^ n by omega)
    rw [prefixBits, Nat.add_comm]
    cases e : X n <;> rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h <;>
      simp_all [Nat.testBit_two_pow_add_gt, Nat.testBit_two_pow_add_eq, mo_tb X n]

lemma mo_tbP : Primrec fun p : ℕ × ℕ => p.1.testBit p.2 :=
  (Primrec.nat_bodd.comp (Primrec.nat_div.comp .fst
    ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) .snd))).of_eq
    fun _ => by simp [Nat.bodd, Nat.testBit_eq_decide_div_mod_eq]

theorem OMA.solution : type_of% @OMA.S_mo_492055.main := by
  intro P hd
  have h2 (A) (g : ℕ × ℕ → Bool) (hg : Computable g) (H : ∀ k, k ∈ A ↔ ∃ s, g (k, s)) : P A := by
    rw [hd]
    have u : Computable fun p : (ℕ × ℕ) × ℕ => p.1.1.unpair := .comp .unpair (.comp .fst .fst)
    refine ⟨_, .cond (mo_tbP.to_comp.comp (.pair .snd (.comp .fst u)))
      (hg.comp (.pair (.comp .fst u) (.comp .snd .fst))) (Primrec.not.to_comp.comp (hg.comp u)),
      fun X => ?_⟩
    have key : ∀ m n, (prefixBits X (m + n + 1)).testBit m.unpair.1 = X m.unpair.1 :=
      fun m n => mo_tb X _ _ (by have := m.unpair_left_le; omega)
    simp only [key]
    refine ⟨fun h k => ?_, fun h m => ?_⟩
    · cases e : X k <;> simpa [e, H] using fun s => h (k.pair s)
    · have := (h _).trans (H m.unpair.1)
      cases e : X m.unpair.1 <;> simp [e] at this ⊢
      exacts [this _, this]
  refine ⟨fun A f hf hA => h2 A _ (hf.comp .fst) fun k => by simp [hA], h2, ?_, ?_⟩
  · intro A hA
    rw [hd] at hA ⊢
    obtain ⟨R, hR, h⟩ := hA
    refine ⟨fun p => R (p.1, 2 ^ (p.1.1 + p.1.2 + 1) - (p.2 + 1)), hR.comp (.pair .fst
      (Primrec.nat_sub.comp ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2)
        (Primrec.succ.comp (.comp Primrec.nat_add .fst))) (Primrec.succ.comp .snd)).to_comp),
      fun X => ?_⟩
    have e : ∀ n, 2 ^ n - (prefixBits X n + 1) = prefixBits (fun k => !X k) n :=
      fun n => by have := mo_pb X n; omega
    simp only [e, h]
    exact forall_congr' fun k => by cases X k <;> simp
  · intro A B R hA hB
    classical
    ext k
    simpa using (hB _).1 ((hA (· ∈ A)).2 (by simp)) k

end
