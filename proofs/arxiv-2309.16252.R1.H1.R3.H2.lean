import OMAReductions.R_arxiv_2309_16252_R1_H1_R3
import Mathlib

-- Credit: @para1lel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9811475aebb6c9fd5feca5ca3515844e1ac8ab0/proofs/arxiv-2309.16252.R1.H1.R3.H2.lean (via LTS Wiki)
-- The prime character argument below is due to the original author.
-- The finite dictionary argument uses an ultrafilter on finite sets of words.

namespace MarkedCharacters

variable {G : Type*} [Group G]

/-- A prime character is a surjection to a cyclic group of prime order. -/
def HasPrimeCharacter (G : Type*) [Group G] : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ

private theorem hasPrimeCharacter_of_commGroup (A : Type*) [CommGroup A] [Group.FG A]
    [Nontrivial A] : HasPrimeCharacter A := by
  classical
  obtain ⟨ι, j, _, _, p, hp, e, ⟨equiv⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  let FreePart := j → Multiplicative ℤ
  let TorsionPart := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  rcases isEmpty_or_nonempty j with hj | hj
  · by_cases h : ∃ i, e i ≠ 0
    · obtain ⟨i, hi⟩ := h
      let reduce : Multiplicative (ZMod (p i ^ e i)) →* Multiplicative (ZMod (p i)) :=
        AddMonoidHom.toMultiplicative ((ZMod.castHom (dvd_pow_self (p i) hi) _).toAddMonoidHom)
      have hreduce : Function.Surjective reduce := ZMod.castHom_surjective (dvd_pow_self (p i) hi)
      let project := (Pi.evalMonoidHom (fun k => Multiplicative (ZMod (p k ^ e k))) i).comp
        (MonoidHom.snd FreePart TorsionPart)
      have hproject : Function.Surjective project :=
        (Function.surjective_eval i).comp Prod.snd_surjective
      exact ⟨p i, hp i, reduce.comp (project.comp equiv.toMonoidHom),
        hreduce.comp (hproject.comp equiv.surjective)⟩
    · have he (i : ι) : e i = 0 := not_ne_iff.mp (fun hi => h ⟨i, hi⟩)
      have hsub : Subsingleton A := ⟨fun a b => equiv.injective (Prod.ext
        (funext fun k => (hj.false k).elim)
        (funext fun i => by
          have : Subsingleton (Multiplicative (ZMod (p i ^ e i))) := by
            rw [he i, pow_zero]
            infer_instance
          exact Subsingleton.elim _ _))⟩
      exact (not_subsingleton_iff_nontrivial.mpr ‹Nontrivial A› hsub).elim
  · obtain ⟨j₀⟩ := hj
    let reduce : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
      AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))
    have hreduce : Function.Surjective reduce := ZMod.intCast_surjective
    let project := (Pi.evalMonoidHom (fun _ : j => Multiplicative ℤ) j₀).comp
      (MonoidHom.fst FreePart TorsionPart)
    have hproject : Function.Surjective project :=
      (Function.surjective_eval j₀).comp Prod.fst_surjective
    exact ⟨2, Nat.prime_two, reduce.comp (project.comp equiv.toMonoidHom),
      hreduce.comp (hproject.comp equiv.surjective)⟩

/-- A finitely generated nonperfect group has a cyclic quotient of prime order. -/
theorem exists_prime_character_of_not_isPerfect [Group.FG G] (h : ¬ Group.IsPerfect G) :
    HasPrimeCharacter G := by
  have hsurj : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk'_surjective (commutator G)
  have : Group.FG (Abelianization G) := Group.fg_of_surjective hsurj
  have : Nontrivial (Abelianization G) := not_subsingleton_iff_nontrivial.mp fun hs =>
    h (Group.isPerfect_def.mpr (QuotientGroup.subsingleton_iff.mp hs))
  obtain ⟨p, hp, χ, hχ⟩ := hasPrimeCharacter_of_commGroup (Abelianization G)
  exact ⟨p, hp, χ.comp Abelianization.of, hχ.comp hsurj⟩

end MarkedCharacters

open Filter

theorem OMA.solution : OMA.R_arxiv_2309_16252_R1_H1_R3.H2 := by
  classical
  intro m S normal tests
  by_contra h
  push Not at h
  choose N hN i bad using h
  -- For each proposed dictionary W, N W fails at the generator i W.
  -- Every prescribed finite collection of words eventually lies in W.
  let G := FreeGroup (Fin m)
  let U := Ultrafilter.of (atTop : Filter (Finset (commutator G)))
  let K : Subgroup G := {
    carrier := {x | ∀ᶠ W in U, x ∈ N W}
    one_mem' := Eventually.of_forall fun W => (N W).one_mem
    mul_mem' := by
      intro x y hx hy
      exact Eventually.mono (Eventually.and hx hy) fun W hw => (N W).mul_mem hw.1 hw.2
    inv_mem' := by
      intro x hx
      exact Eventually.mono hx fun W hw => (N W).inv_mem hw }
  have mem (x : G) : x ∈ K ↔ ∀ᶠ W in U, x ∈ N W := Iff.rfl
  have : K.Normal := by
    constructor
    intro x hx g
    exact (mem _).mpr (((mem x).mp hx).mono fun W hw => (normal _ (hN W)).conj_mem x hw g)
  let f := QuotientGroup.mk' K
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective K
  -- A prime character of the limit would miss all finitely many test
  -- relators simultaneously at some W, contrary to the test for N W.
  have perfect : commutator (G ⧸ K) = ⊤ := by
    by_contra hn
    obtain ⟨p, hp, χ, hχ⟩ :=
      MarkedCharacters.exists_prime_character_of_not_isPerfect
        (G := G ⧸ K) (fun h => hn (Group.isPerfect_def.mp h))
    obtain ⟨B, nonzero, hit⟩ := tests p hp (χ.comp f) (hχ.comp hf)
    have avoid : ∀ᶠ W in U, ∀ r ∈ B, r ∉ N W := by
      apply (eventually_all_finset B).mpr
      intro r hr
      apply Ultrafilter.eventually_not.mpr
      intro e
      apply nonzero r hr
      change χ (QuotientGroup.mk' K r) = 1
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff r).mpr ((mem r).mpr e), map_one]
    obtain ⟨W, hw⟩ := avoid.exists
    obtain ⟨r, hr, hmem⟩ := hit _ (hN W)
    exact hw r hr hmem
  -- Lift the generators from the image of the commutator subgroup.
  have words (j : Fin m) : ∃ w : commutator G, FreeGroup.of j * w.val⁻¹ ∈ K := by
    have hj : f (FreeGroup.of j) ∈ (commutator G).map f := by
      rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, ← commutator_def, perfect]
      exact Subgroup.mem_top _
    obtain ⟨v, hv, he⟩ := hj
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.mp he.symm
  choose w hw using words
  have all : ∀ᶠ W in U, ∀ j, FreeGroup.of j * (w j).val⁻¹ ∈ N W :=
    eventually_all.mpr fun j => (mem _).mp (hw j)
  have large : ∀ᶠ W in U, Finset.univ.image w ≤ W :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨W, hlarge, hall⟩ := (large.and all).exists
  exact bad W (w (i W)) (hlarge (Finset.mem_image_of_mem w (Finset.mem_univ _))) (hall (i W))
