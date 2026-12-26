import OMAReductions.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1

-- Reduction oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @Cameron-Lyons

-- Source: Esteban Crespi de Valldaura, https://oeis.org/A308247
-- Credit: @Dugongue for the statement and @jeremymccartycollective-ai for the parent step
-- Credit: @evelyn-pearce3 for the computational solution and the formal
-- theorem actual_residue used below
-- Source: https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a308247.R1.lean

/-!
# Reducing the last two modular obstructions to bounded parity tests

An odd difference has one even operand. For each of the two gaps it
suffices to find an even modulus for each orientation. No prime supports
or invariant sets need to be supplied in these four tests.

The finite bound for the strict smoothness cutoff n and modulus m is
(n-1)^(m-1). Starting with the residue of 1, allow one more prime
factor at each step. Until the set is closed it must gain at least one
of the m available residues. Thus after at most m-1 steps every
reachable residue has a representative within the bound.

The two moduli for a given gap can be different. Their product separates
the unrestricted smooth residues from their translates. Taking this full
set on both sides gives a uniform witness, independent of the supports.
-/

namespace OMA.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧
    ∀ x ∈ Nat.smoothNumbers 32, ∀ y ∈ Nat.smoothNumbers 32,
    x ≤ 31^(m-1) → y ≤ 31^(m-1) → 2 ∣ x → ¬ x ≡ y + 51292187 [MOD m]

def H2 : Prop :=
  ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧
    ∀ x ∈ Nat.smoothNumbers 32, ∀ y ∈ Nat.smoothNumbers 32,
    x ≤ 31^(m-1) → y ≤ 31^(m-1) → 2 ∣ y → ¬ x ≡ y + 51292187 [MOD m]

def H3 : Prop :=
  ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧
    ∀ x ∈ Nat.smoothNumbers 38, ∀ y ∈ Nat.smoothNumbers 38,
    x ≤ 37^(m-1) → y ≤ 37^(m-1) → 2 ∣ x → ¬ x ≡ y + 186323681 [MOD m]

def H4 : Prop :=
  ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧
    ∀ x ∈ Nat.smoothNumbers 38, ∀ y ∈ Nat.smoothNumbers 38,
    x ≤ 37^(m-1) → y ≤ 37^(m-1) → 2 ∣ y → ¬ x ≡ y + 186323681 [MOD m]

/-- Every residue attained by a positive n-smooth number has a representative
made from at most m-1 factors below n. Indeed the sets of reachable residues
increase from a nonempty set in a space of size m. At the first stationary
step the set is closed under multiplication by every allowed prime. -/
theorem shortRepresentative {n m x : ℕ} (hn : 1 < n) (hm : 1 < m)
    (hx : x ∈ Nat.smoothNumbers n) :
    ∃ z ∈ Nat.smoothNumbers n, z ≤ (n-1)^(m-1) ∧ z ≡ x [MOD m] := by
  classical
  let S (k : ℕ) := (Finset.range m).filter fun r =>
    ∃ z ∈ Nat.smoothNumbers n, z ≤ (n-1)^k ∧ z % m = r
  have pos : 0 < n-1 := by omega
  have mem {r k : ℕ} : r ∈ S k ↔ ∃ z ∈ Nat.smoothNumbers n, z ≤ (n-1)^k ∧ z % m = r := by
    unfold S
    rw [Finset.mem_filter]
    exact ⟨And.right, fun ⟨z,hz,hb,e⟩ =>
      ⟨Finset.mem_range.mpr (e ▸ Nat.mod_lt z (Nat.zero_lt_of_lt hm)),z,hz,hb,e⟩⟩
  have unit (k : ℕ) : 1 % m ∈ S k :=
    mem.mpr ⟨1, Nat.mem_smoothNumbers_of_lt Nat.one_pos hn, Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k pos.ne'), rfl⟩
  have inc (k : ℕ) : S k ⊆ S (k+1) := by
    intro r hr
    obtain ⟨z,hz,hb,e⟩ := mem.mp hr
    exact mem.mpr ⟨z,hz,hb.trans (Nat.pow_le_pow_right pos (Nat.le_succ _)),e⟩
  have halt : ∃ k < m, S (k+1) ⊆ S k := by
    by_contra hhalt
    have leak (i : ℕ) (hi : i < m) : ¬ S (i+1) ⊆ S i := fun he => hhalt ⟨i,hi,he⟩
    have large (i : ℕ) (hi : i ≤ m) : i+1 ≤ (S i).card := by
      induction i with
      | zero => exact Finset.card_pos.mpr ⟨_,unit 0⟩
      | succ i ih =>
        have step : S i ⊂ S (i+1) := ⟨inc i, leak i hi⟩
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card step))
    have bound : (S m).card ≤ m := by
      simpa only [Finset.card_range] using
        Finset.card_le_card (show S m ⊆ Finset.range m from Finset.filter_subset _ _)
    exact (Nat.not_succ_le_self m) ((large m le_rfl).trans bound)
  obtain ⟨k,hk,hstop⟩ := halt
  have step : ∀ r ∈ S k, ∀ p ∈ n.primesBelow, r*p % m ∈ S k := by
    intro r hr p hp
    obtain ⟨z,hz,hb,rfl⟩ := mem.mp hr
    obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp hp
    apply hstop
    apply mem.mpr
    refine ⟨z*p, Nat.mul_mem_smoothNumbers hz (Nat.mem_smoothNumbers_of_lt pr.pos lt),
      ?_, (Nat.mod_mul_mod z p m).symm⟩
    rw [pow_succ]
    exact Nat.mul_le_mul hb (by omega)
  have seed (A : Finset ℕ) (ha : A ⊆ n.primesBelow) : (∏ p ∈ A, p)%m ∈ S k := by
    induction A using Finset.induction_on with
    | empty => simpa using unit k
    | @insert p A h ih =>
      rw [Finset.prod_insert h, mul_comm, ← Nat.mod_mul_mod]
      exact step _ (ih (fun q hq => ha (Finset.mem_insert_of_mem hq))) p (ha (Finset.mem_insert_self _ _))
  have hs := Nat.primeFactors_subset_of_mem_smoothNumbers hx
  have reached := OMA.R_oeis_a308247_R1.actual_residue (Nat.mem_smoothNumbers.mp hx).1
    (seed _ hs) (fun r hr p hp => step r hr p (hs hp))
  obtain ⟨z,hz,hb,e⟩ := mem.mp reached
  exact ⟨z,hz,hb.trans (Nat.pow_le_pow_right pos (by omega)),e⟩

/-- The two parity tests may use different even moduli. Their product
gives a single separating modulus with no bound on the operands. -/
theorem combine {n D : ℕ} (hn : 1 < n) (hd : D % 2 = 1)
    (h₁ : ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧
      ∀ x ∈ Nat.smoothNumbers n, ∀ y ∈ Nat.smoothNumbers n,
      x ≤ (n-1)^(m-1) → y ≤ (n-1)^(m-1) → 2 ∣ x → ¬ x ≡ y + D [MOD m])
    (h₂ : ∃ m : ℕ, 1 < m ∧ 2 ∣ m ∧
      ∀ x ∈ Nat.smoothNumbers n, ∀ y ∈ Nat.smoothNumbers n,
      x ≤ (n-1)^(m-1) → y ≤ (n-1)^(m-1) → 2 ∣ y → ¬ x ≡ y + D [MOD m]) :
    ∃ M : ℕ, 1 < M ∧ ∀ x ∈ Nat.smoothNumbers n, ∀ y ∈ Nat.smoothNumbers n,
      ¬ x ≡ y + D [MOD M] := by
  obtain ⟨m,hm,hm2,h⟩ := h₁
  obtain ⟨r,hr,hr2,g⟩ := h₂
  refine ⟨m*r, lt_of_lt_of_le hm (Nat.le_mul_of_pos_right _ (by omega)), ?_⟩
  intro x hx y hy hc
  have hl := hc.of_dvd (dvd_mul_right m r)
  by_cases even : 2 ∣ x
  · obtain ⟨a,ha,ba,ca⟩ := shortRepresentative hn hm hx
    obtain ⟨b,hb,bb,cb⟩ := shortRepresentative hn hm hy
    exact h a ha b hb ba bb ((ca.dvd_iff hm2).mpr even)
      (ca.trans (hl.trans (cb.symm.add_right D)))
  · have odd : x % 2 = (y+D) % 2 := hl.of_dvd hm2
    rw [Nat.add_mod,hd] at odd
    have even' : 2 ∣ y := by omega
    obtain ⟨a,ha,ba,ca⟩ := shortRepresentative hn hr hx
    obtain ⟨b,hb,bb,cb⟩ := shortRepresentative hn hr hy
    exact g a ha b hb ba bb ((cb.dvd_iff hr2).mpr even')
      (ca.trans ((hc.of_dvd (dvd_mul_left r m)).trans (cb.symm.add_right D)))

/-- The set of all smooth residues works on both sides for every choice
of supports, including the empty support. -/
theorem certificate {n D : ℕ} (hn : 1 < n)
    (hc : ∃ m : ℕ, 1 < m ∧ ∀ x ∈ Nat.smoothNumbers n, ∀ y ∈ Nat.smoothNumbers n,
      ¬ x ≡ y + D [MOD m])
    (A B : Finset ℕ) (ha : A ⊆ n.primesBelow) (hb : B ⊆ n.primesBelow) :
    ∃ m : ℕ, ∃ X Y : Finset ℕ, 1 < m ∧
      (∏ p ∈ A, p) % m ∈ X ∧ (∏ p ∈ B, p) % m ∈ Y ∧
      (∀ r ∈ X, ∀ p ∈ A, r * p % m ∈ X) ∧
      (∀ r ∈ Y, ∀ p ∈ B, r * p % m ∈ Y) ∧
      ∀ r ∈ Y, (r + D) % m ∉ X := by
  classical
  obtain ⟨m,hm,sep⟩ := hc
  let R := (Finset.range m).filter (fun r => ∃ x ∈ n.smoothNumbers, x % m = r)
  have mem {r : ℕ} : r ∈ R ↔ ∃ x ∈ n.smoothNumbers, x % m = r := by
    unfold R
    rw [Finset.mem_filter]
    exact ⟨And.right, fun ⟨x,hx,e⟩ =>
      ⟨Finset.mem_range.mpr (e ▸ Nat.mod_lt x (Nat.zero_lt_of_lt hm)),x,hx,e⟩⟩
  have hp : ∀ p ∈ n.primesBelow, p ∈ n.smoothNumbers := fun p h =>
    Nat.mem_smoothNumbers_of_lt (Nat.mem_primesBelow.mp h).2.pos (Nat.mem_primesBelow.mp h).1
  have start (T : Finset ℕ) (ht : T ⊆ n.primesBelow) : (∏ p ∈ T,p)%m ∈ R :=
    mem.mpr ⟨_, Finset.prod_induction (s := T) (fun p => p)
      (fun x => x ∈ n.smoothNumbers) (fun _ _ => Nat.mul_mem_smoothNumbers)
      (Nat.mem_smoothNumbers_of_lt Nat.one_pos hn) (fun p h => hp p (ht h)), rfl⟩
  have step : ∀ r ∈ R, ∀ p ∈ n.primesBelow, r * p % m ∈ R := by
    intro r hr p h
    obtain ⟨x, hx, rfl⟩ := mem.mp hr
    exact mem.mpr ⟨_, Nat.mul_mem_smoothNumbers hx (hp _ h), (Nat.mod_mul_mod x p m).symm⟩
  refine ⟨m,R,R,hm,start A ha,start B hb,fun r hr p h => step r hr p (ha h),
    fun r hr p h => step r hr p (hb h),?_⟩
  intro r hr hh
  obtain ⟨y,hy,rfl⟩ := mem.mp hr
  obtain ⟨x,hx,h⟩ := mem.mp hh
  rw [Nat.mod_add_mod] at h
  exact sep x hx y hy h

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ h₄ s hs A B ha hb _ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact certificate (n := 32) (D := 51292187) (by decide)
      (combine (by decide) (by decide) h₁ h₂) A B ha hb
  · exact certificate (n := 38) (D := 186323681) (by decide)
      (combine (by decide) (by decide) h₃ h₄) A B ha hb

end OMA.R_oeis_a308247_R1_H3_R1_H2_R1_H2_R1_H2_R1
