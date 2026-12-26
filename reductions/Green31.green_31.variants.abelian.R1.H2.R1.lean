import OMAReductions.R_Green31_green_31_variants_abelian_R1

-- Reduction Green31.green_31.variants.abelian.R1.H2.R1 of step Green31.green_31.variants.abelian.R1.H2
-- Credit: @cappuch
--
-- H2 asks for a Finset A with  2*sqrt|G| + 75*C(|A|,2) <= 75*(|A| + #distinct off-diagonal sums),
-- i.e. |A| >= (2/75)*sqrt|G| with essentially all off-diagonal pair sums distinct.
-- Its two hypotheses deliberately kill the two constructions available in reduction R1:
--   (A) 2500 * prod((d_i+1)/2) < |G|   excludes the digit/Bose construction (which gives 2*sqrt(L)/2),
--   (B) 10000 * |K|^2 < |G|            excludes the finite-field graph construction (which gives |K|).
-- This reduction splits the remaining content into three disjoint structural cases.
-- H1 (large finite-field square) is PROVED here from `field_graph` and `restricted_pairs` of R1.
-- H2 (large homocyclic 4-subgroup) is the classical length-two Witt / Teichmuller construction
--    (Lean-verified independently, `residual_of_large_zmod_four` of the board notes by @anywheredoor).
-- H3 is the honest residual: no large field square and no large homocyclic 4-subgroup.

namespace OMA.R_Green31_green_31_variants_abelian_R1_H2_R1

open OMA.R_Green31_green_31_variants_abelian_R1

/-- All off-diagonal pair sums of a Babai-Sos Sidon set are distinct, so they are counted by a
binomial coefficient. This is the bridge from `field_graph` to the numeric inequality of H2. -/
theorem choose_le_offDiag {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G)
    (h : Green31.IsGroupSidon (S : Set G)) :
    Nat.choose S.card 2 ≤ (S.offDiag.image (fun z : G × G => z.1 + z.2)).card := by
  classical
  rw [← restricted_pairs S, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun u : Finset G => u.sum id)
    (fun u hu => Finset.mem_image_of_mem _ hu) ?_
  intro u hu v hv huv
  obtain ⟨huS, huc⟩ := Finset.mem_powersetCard.mp hu
  obtain ⟨hvS, hvc⟩ := Finset.mem_powersetCard.mp hv
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp huc
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hvc
  have he : a + b = c + d := by simpa [hab, hcd] using huv
  rcases h (huS (by simp)) (huS (by simp)) (hvS (by simp)) (hvS (by simp)) he with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.pair_comm _ _
  · exact absurd rfl hab

/-- `4*n <= 75^2*k^2` is exactly `2*sqrt n <= 75*k`. -/
theorem sqrt_bound {n k : ℕ} (h : 4 * n ≤ 75 ^ 2 * k ^ 2) :
    2 * Real.sqrt (n : ℝ) ≤ 75 * (k : ℝ) := by
  have h' : 4 * (n : ℝ) ≤ 75 ^ 2 * (k : ℝ) ^ 2 := by exact_mod_cast h
  have hs : Real.sqrt (n : ℝ) ≤ 75 * (k : ℝ) / 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith only [h']
  linarith only [hs]

/-- Case H1: `G` contains the additive group `K x K` of a finite field with `4*|G| <= 75^2*|K|^2`.
Then `field_graph` of reduction R1 supplies a Babai-Sos Sidon set of size `|K|`, and the numeric
inequality of H2 follows from `choose_le_offDiag`. -/
theorem field_branch (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (K : Type) [Field K] [Fintype K] (f : K × K →+ G)
    (hf : Function.Injective f)
    (hsz : 4 * Fintype.card G ≤ 75 ^ 2 * (Fintype.card K) ^ 2) :
    ∃ A : Finset G,
      2 * Real.sqrt (Fintype.card G) + 75 * (Nat.choose A.card 2 : ℝ) ≤
        75 * ((A.card : ℝ) + ((A.offDiag.image (fun z : G × G => z.1 + z.2)).card : ℝ)) := by
  obtain ⟨S, hSid, hcard⟩ := field_graph f hf
  refine ⟨S, ?_⟩
  have hk : Nat.choose S.card 2 ≤ (S.offDiag.image (fun z : G × G => z.1 + z.2)).card :=
    choose_le_offDiag S hSid
  have hkR : (Nat.choose S.card 2 : ℝ) ≤
      ((S.offDiag.image (fun z : G × G => z.1 + z.2)).card : ℝ) := by exact_mod_cast hk
  have h4 : 2 * Real.sqrt (Fintype.card G : ℝ) ≤ 75 * (S.card : ℝ) := by
    rw [hcard]
    exact sqrt_bound hsz
  linarith only [h4, hkR]

/-- Case `(Z/4Z)^r`: an injective additive map from `(Fin r → ZMod 4)` with the index bound gives the
numeric inequality of `H2`. This is the length-two Witt / Teichmueller construction, `Green31Witt`. -/
-- H1: the large finite-field-square case. PROVED below (`field_branch`); it is kept as a separate
-- hypothesis only so that the reduction records the three-way case split explicitly.
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    (∃ (K : Type) (_ : Field K) (_ : Fintype K) (f : K × K →+ G),
      Function.Injective f ∧ 4 * Fintype.card G ≤ 75 ^ 2 * (Fintype.card K) ^ 2) →
    ∃ A : Finset G,
      2 * Real.sqrt (Fintype.card G) + 75 * (Nat.choose A.card 2 : ℝ) ≤
        75 * ((A.card : ℝ) + ((A.offDiag.image (fun z : G × G => z.1 + z.2)).card : ℝ))

-- H2: the large homocyclic 4-subgroup case (length-two Witt vectors / Teichmuller set).
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    80 ^ 6 < Fintype.card G →
    (∃ (r : ℕ) (f : (Fin r → ZMod 4) →+ G),
      0 < r ∧ Function.Injective f ∧ 4 * Fintype.card G ≤ 75 ^ 2 * 4 ^ r) →
    ∃ A : Finset G,
      2 * Real.sqrt (Fintype.card G) + 75 * (Nat.choose A.card 2 : ℝ) ≤
        75 * ((A.card : ℝ) + ((A.offDiag.image (fun z : G × G => z.1 + z.2)).card : ℝ))

-- H3: the residual case: no large field square and no large homocyclic 4-subgroup.
def H3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    80 ^ 6 < Fintype.card G →
    (∀ (K : Type) (_ : Field K) (_ : Fintype K) (f : K × K →+ G), Function.Injective f →
      ¬ (4 * Fintype.card G ≤ 75 ^ 2 * (Fintype.card K) ^ 2)) →
    (∀ (r : ℕ) (f : (Fin r → ZMod 4) →+ G), 0 < r → Function.Injective f →
      ¬ (4 * Fintype.card G ≤ 75 ^ 2 * 4 ^ r)) →
    ∃ A : Finset G,
      2 * Real.sqrt (Fintype.card G) + 75 * (Nat.choose A.card 2 : ℝ) ≤
        75 * ((A.card : ℝ) + ((A.offDiag.image (fun z : G × G => z.1 + z.2)).card : ℝ))

theorem main : H1 → H2 → H3 → OMA.R_Green31_green_31_variants_abelian_R1.H2 := by
  intro h1 h2 h3 G _ _ _ hn hA hB
  by_cases hc : ∃ (K : Type) (_ : Field K) (_ : Fintype K) (f : K × K →+ G),
      Function.Injective f ∧ 4 * Fintype.card G ≤ 75 ^ 2 * (Fintype.card K) ^ 2
  · obtain ⟨K, hKf, hKfin, f, hf, hle⟩ := hc
    exact @field_branch G _ _ _ K hKf hKfin f hf hle
  · by_cases hd : ∃ (r : ℕ) (f : (Fin r → ZMod 4) →+ G),
        0 < r ∧ Function.Injective f ∧ 4 * Fintype.card G ≤ 75 ^ 2 * 4 ^ r
    · exact h2 G hn hd
    · exact h3 G hn
        (fun K hKf hKfin f hf hle => hc ⟨K, hKf, hKfin, f, hf, hle⟩)
        (fun r f hr hf hle => hd ⟨r, f, hr, hf, hle⟩)

end OMA.R_Green31_green_31_variants_abelian_R1_H2_R1

