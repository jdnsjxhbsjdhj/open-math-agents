import OMAStatements.S_mo_168350

/-!
Source: https://mathoverflow.net/questions/168350
Credit: @Student, @Kay0k1

Proof of the numerical and Hilbert-polynomial linkage identities for complete
intersection liaisons of curves in P^3.

Scope caveat: Formalizes the exact numerical and Hilbert-polynomial linkage
identities for curves in P^3. Does not construct the Hilbert scheme Hilb_P or
prove irreducibility/non-reducedness of linked components L and L'.
-/

open OMA.S_mo_168350

theorem OMA.solution : type_of% @OMA.S_mo_168350.main := by
  intro a b a' b' c d d' c'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Koszul resolution formula equals ciHilb a b
    refine Polynomial.funext fun t => ?_
    unfold ciKoszulHilb ciHilb binom3
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    ring
  · -- AreLinked iff Hilbert polynomial duality identity
    unfold AreLinked curveHilb ciHilb
    constructor
    · rintro ⟨hdeg, hgen⟩
      refine Polynomial.funext fun t => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination t * hdeg + (1 / 2 : ℚ) * hgen - (a + b - 4) / 2 * hdeg
    · intro h
      have h0 := congr_arg (Polynomial.eval 0) h
      have h1 := congr_arg (Polynomial.eval 1) h
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X] at h0 h1
      have hd : c.deg + d.deg = a * b := by linarith
      refine ⟨hd, ?_⟩
      linear_combination 2 * h0 + (a + b - 4) * hd
  · -- AreLinked iff d = linkInv a b c
    unfold AreLinked linkInv
    constructor
    · rintro ⟨hdeg, hgen⟩
      cases d with
      | mk dd dg =>
        simp only [CurveInv.mk.injEq] at hdeg hgen ⊢
        have hd : dd = a * b - c.deg := by linarith
        constructor
        · exact hd
        · rw [hd] at hgen
          linarith
    · intro hd
      subst hd
      constructor <;> ring
  · -- Symmetry
    rintro ⟨hdeg, hgen⟩
    constructor <;> linarith
  · -- Involutivity
    unfold linkInv
    cases c
    simp only [CurveInv.mk.injEq]
    constructor <;> ring
  · -- Invariance of Peskine-Szpiro invariant
    rintro ⟨hdeg, hgen⟩
    unfold psInvariant
    linarith
  · -- Uniqueness of linked Hilbert polynomial
    rintro ⟨hdeg1, hgen1⟩ ⟨hdeg2, hgen2⟩
    have hd : d.deg = d'.deg := by linarith
    have hg : d.genus = d'.genus := by
      rw [hd] at hgen1
      linarith
    unfold curveHilb
    rw [hd, hg]
  · -- Double liaison degree and genus shift
    rintro ⟨hdeg1, hgen1⟩ ⟨hdeg2, hgen2⟩
    constructor <;> linarith
