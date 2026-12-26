import OMAReductions.R_mo_359491_R1
import Mathlib

/-!
Local-embedding and restricted-direct-product reduction for `mo-359491.R1.H1`.

We reduce the existence of an amenable group satisfying a nontrivial law that is not uniformly
amenable to three components:
- `H1`: existence of a non-amenable group `Γ` locally embeddable into amenable groups satisfying
  a common nontrivial group law `w = 1` (mathematically equivalent to `mo-359491.R1.H1` via
  ultrapowers).
- `H2`: connected-component lifting along local homomorphisms from any non-amenable group `Γ`,
  giving arbitrarily large lower bounds on minimal Følner set sizes in the target groups.
- `H3`: amenability of restricted direct products of countable families of amenable groups.

In `main`, we build the restricted direct product `L = RestrictedProd G` of the amenable target
groups witnessing local embeddings of `Γ` on larger and larger finite balls, verify that `L`
inherits the common law `w = 1` coordinatewise, apply `H3` for `Folner L`, and prove
`¬ UniformlyAmenable L` by right-coset fiber averaging against `H2`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_359491_R1_H1_R1
open OMA.S_mo_359491
open Classical

/-- Restricted direct product of a countable family of groups: dependent functions equal to `1`
at all but finitely many coordinates. -/
private def RestrictedProd (G : ℕ → Type) [∀ n, Group (G n)] : Subgroup (∀ n, G n) where
  carrier := { f : ∀ n, G n | { n : ℕ | f n ≠ 1 }.Finite }
  mul_mem' {a b} ha hb := by
    refine (ha.union hb).subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, ne_eq] at hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq]
    by_contra h
    push Not at h
    exact hn (by rw [h.1, h.2, mul_one])
  one_mem' := by
    simp
  inv_mem' {a} ha := by
    refine ha.subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, Pi.inv_apply, ne_eq] at hn ⊢
    intro h
    exact hn (by rw [h, inv_one])

/-- Existence of a non-amenable group locally embeddable into amenable groups satisfying a
fixed nontrivial group law. -/
def H1 : Prop :=
  ∃ (Γ : Type) (_ : Group Γ) (m : ℕ) (w : FreeGroup (Fin m)),
    w ≠ 1 ∧ ¬ Folner Γ ∧
    ∀ B : Finset Γ, ∃ (Q : Type) (_ : Group Q),
      Folner Q ∧ (∀ f : Fin m → Q, FreeGroup.lift f w = 1) ∧
      ∃ φ : Γ → Q, Set.InjOn φ B ∧ ∀ x ∈ B, ∀ y ∈ B, φ (x * y) = φ x * φ y

/-- Connected-component lifting along local homomorphisms: for any non-amenable group `Γ`,
there are a nonempty finite set `S` and threshold `k₀ ∈ (0, 1)` such that for every `M`,
some finite `B ⊇ S` forces every target of a local homomorphism on `B` to have no nonempty
`(φ(S), k₀)`-Følner set of size `< M`. -/
def H2 : Prop :=
  ∀ (Γ : Type) [Group Γ], ¬ Folner Γ →
    ∃ (S : Finset Γ) (k₀ : ℝ), S.Nonempty ∧ 0 < k₀ ∧ k₀ < 1 ∧
      ∀ (M : ℕ), ∃ B : Finset Γ, S ⊆ B ∧
        ∀ (Q : Type) [Group Q] (φ : Γ → Q),
          Set.InjOn φ B → (∀ x ∈ B, ∀ y ∈ B, φ (x * y) = φ x * φ y) →
          ∀ V : Finset Q, V.Nonempty →
            (∀ s ∈ S, k₀ * V.card < ((V ∩ V.image (φ s * ·)).card : ℝ)) →
            M ≤ V.card

/-- Restricted direct products of countable families of amenable groups are amenable. -/
def H3 : Prop :=
  ∀ (G : ℕ → Type) [∀ n, Group (G n)],
    (∀ n, Folner (G n)) →
    ∀ (H : Subgroup (∀ n, G n)),
      (∀ f, f ∈ H ↔ { n : ℕ | f n ≠ 1 }.Finite) → Folner ↥H

section Helpers

private def evalHom {G : ℕ → Type} [∀ n, Group (G n)] (n : ℕ) :
    ↥(RestrictedProd G) →* G n where
  toFun x := x.1 n
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def singleHom {G : ℕ → Type} [∀ n, Group (G n)] (n : ℕ) :
    G n →* ↥(RestrictedProd G) := by
  classical
  exact
    { toFun := fun g => ⟨Pi.mulSingle n g, by
        refine (Set.finite_singleton n).subset fun m hm => ?_
        simp only [Set.mem_ofPred_eq, ne_eq] at hm
        by_contra hmn
        exact hm (Pi.mulSingle_eq_of_ne hmn g)⟩
      map_one' := by
        apply Subtype.ext
        funext m
        simp
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        funext m
        by_cases h : m = n
        · subst h
          simp
        · simp [Pi.mulSingle_eq_of_ne h] }

private lemma singleHom_apply_same {G : ℕ → Type} [∀ n, Group (G n)] (n : ℕ) (g : G n) :
    (singleHom n g).1 n = g := by
  classical
  simp [singleHom]

private lemma singleHom_apply_ne {G : ℕ → Type} [∀ n, Group (G n)] {n m : ℕ}
    (h : m ≠ n) (g : G n) : (singleHom n g).1 m = 1 := by
  classical
  simp [singleHom, Pi.mulSingle_eq_of_ne h]

private lemma singleHom_injective {G : ℕ → Type} [∀ n, Group (G n)] (n : ℕ) :
    Function.Injective (singleHom (G := G) n) := by
  intro g₁ g₂ h
  have := congrArg (fun x : ↥(RestrictedProd G) => x.1 n) h
  simpa [singleHom_apply_same] using this

private noncomputable def eraseCoord {G : ℕ → Type} [∀ n, Group (G n)] (n : ℕ) :
    ↥(RestrictedProd G) → ↥(RestrictedProd G) := by
  classical
  exact fun x => ⟨fun m => if m = n then 1 else x.1 m, by
    refine x.2.subset fun m hm => ?_
    simp only [Set.mem_ofPred_eq, ne_eq] at hm ⊢
    by_cases h : m = n
    · subst h
      simp at hm
    · simpa [h] using hm⟩

private lemma eraseCoord_single_mul {G : ℕ → Type} [∀ n, Group (G n)] (n : ℕ) (g : G n)
    (u : ↥(RestrictedProd G)) :
    eraseCoord n (singleHom n g * u) = eraseCoord n u := by
  classical
  apply Subtype.ext
  funext m
  by_cases h : m = n
  · simp [eraseCoord, h]
  · simp [eraseCoord, h, singleHom_apply_ne h]

private lemma ext_of_eraseCoord_and_eval {G : ℕ → Type} [∀ n, Group (G n)] (n : ℕ)
    {u v : ↥(RestrictedProd G)}
    (he : eraseCoord n u = eraseCoord n v) (hn : u.1 n = v.1 n) : u = v := by
  classical
  apply Subtype.ext
  funext m
  by_cases h : m = n
  · subst h
    exact hn
  · have := congrArg (fun x : ↥(RestrictedProd G) => x.1 m) he
    simpa [eraseCoord, h] using this

private lemma card_sdiff_image_mul_eq_filter {H : Type} [Group H] [DecidableEq H]
    (U : Finset H) (y : H) :
    ((U.image (y * ·)) \ U).card = (U.filter (fun u => y * u ∉ U)).card := by
  refine Finset.card_bij (fun v _ => y⁻¹ * v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_image] at hv
    rcases hv with ⟨⟨u, hu, rfl⟩, hnot⟩
    simp only [Finset.mem_filter, inv_mul_cancel_left]
    exact ⟨hu, hnot⟩
  · intro v₁ _ v₂ _ h
    exact mul_left_cancel h
  · intro u hu
    simp only [Finset.mem_filter] at hu
    refine ⟨y * u, ?_, inv_mul_cancel_left y u⟩
    simp only [Finset.mem_sdiff, Finset.mem_image]
    exact ⟨⟨u, hu.1, rfl⟩, hu.2⟩

private lemma card_sdiff_add_inter_image_mul {H : Type} [Group H] [DecidableEq H]
    (U : Finset H) (y : H) :
    ((U.image (y * ·)) \ U).card + (U ∩ U.image (y * ·)).card = U.card := by
  have h1 := Finset.card_sdiff_add_card_inter (U.image (y * ·)) U
  rw [Finset.inter_comm] at h1
  rw [Finset.card_image_of_injective U (mul_right_injective y)] at h1
  exact h1

private lemma satisfiesLaw_restrictedProd {G : ℕ → Type} [∀ n, Group (G n)]
    {m : ℕ} {w : FreeGroup (Fin m)} (hw : w ≠ 1)
    (hlaw : ∀ n (f : Fin m → G n), FreeGroup.lift f w = 1) :
    SatisfiesLaw ↥(RestrictedProd G) := by
  refine ⟨m, w, hw, fun f => ?_⟩
  apply Subtype.ext
  funext n
  have hcomp : (evalHom (G := G) n).comp (FreeGroup.lift f) =
      FreeGroup.lift (fun i => evalHom (G := G) n (f i)) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  have heval := congrArg (fun φ => φ w) hcomp
  simp only [MonoidHom.coe_comp, Function.comp_apply] at heval
  change evalHom (G := G) n (FreeGroup.lift f w) = 1
  rw [heval]
  exact hlaw n (fun i => evalHom (G := G) n (f i))

private lemma fiber_boundary_sum {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, DecidableEq (G n)]
    [DecidableEq ↥(RestrictedProd G)] (M : ℕ) (U : Finset ↥(RestrictedProd G)) (g : G M) :
    ((U.image (singleHom M g * ·)) \ U).card =
      ∑ b ∈ U.image (eraseCoord M),
        (((U.filter (fun u => eraseCoord M u = b)).image (fun u => u.1 M)).image (g * ·) \
          ((U.filter (fun u => eraseCoord M u = b)).image (fun u => u.1 M))).card := by
  rw [card_sdiff_image_mul_eq_filter]
  set D := U.filter (fun u => singleHom M g * u ∉ U)
  set B := U.image (eraseCoord M)
  have hpart : D.card = ∑ b ∈ B, (D.filter (fun u => eraseCoord M u = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_filter, B, D, Finset.mem_image]
      constructor
      · intro hu
        exact ⟨eraseCoord M u, ⟨u, hu.1, rfl⟩, hu, rfl⟩
      · rintro ⟨_, _, hu, _⟩
        exact hu
    · intro b₁ _ b₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_filter] at hu₁ hu₂
      exact hne (hu₁.2.symm.trans hu₂.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun b _ => ?_
  set Ub := U.filter (fun u => eraseCoord M u = b)
  set Vb := Ub.image (fun u => u.1 M)
  rw [card_sdiff_image_mul_eq_filter]
  refine Finset.card_bij (fun u _ => u.1 M) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, D] at hu
    simp only [Finset.mem_filter, Vb, Ub, Finset.mem_image]
    refine ⟨⟨u, ⟨hu.1.1, hu.2⟩, rfl⟩, ?_⟩
    rintro ⟨v, ⟨hvU, hvb⟩, hvM⟩
    apply hu.1.2
    have hEq : singleHom M g * u = v := by
      apply ext_of_eraseCoord_and_eval M
      · rw [eraseCoord_single_mul, hu.2, hvb]
      · simp only [Subgroup.coe_mul, Pi.mul_apply, singleHom_apply_same]
        exact hvM.symm
    rw [hEq]
    exact hvU
  · intro u₁ hu₁ u₂ hu₂ hM
    simp only [Finset.mem_filter, D] at hu₁ hu₂
    exact ext_of_eraseCoord_and_eval M (hu₁.2.trans hu₂.2.symm) hM
  · intro x hx
    simp only [Finset.mem_filter, Vb, Ub, Finset.mem_image] at hx
    rcases hx with ⟨⟨u, ⟨huU, hub⟩, rfl⟩, hnot⟩
    refine ⟨u, ?_, rfl⟩
    simp only [Finset.mem_filter, D]
    refine ⟨⟨huU, ?_⟩, hub⟩
    intro hmul
    apply hnot
    refine ⟨singleHom M g * u, ⟨hmul, ?_⟩, ?_⟩
    · rw [eraseCoord_single_mul, hub]
    · simp [singleHom_apply_same]

private lemma fiber_card_sum {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, DecidableEq (G n)]
    [DecidableEq ↥(RestrictedProd G)] (M : ℕ) (U : Finset ↥(RestrictedProd G)) :
    U.card = ∑ b ∈ U.image (eraseCoord M),
      ((U.filter (fun u => eraseCoord M u = b)).image (fun u => u.1 M)).card := by
  set B := U.image (eraseCoord M)
  have hpart : U.card = ∑ b ∈ B, (U.filter (fun u => eraseCoord M u = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_filter, B, Finset.mem_image]
      constructor
      · intro hu
        exact ⟨eraseCoord M u, ⟨u, hu, rfl⟩, hu, rfl⟩
      · rintro ⟨_, _, hu, _⟩
        exact hu
    · intro b₁ _ b₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_filter] at hu₁ hu₂
      exact hne (hu₁.2.symm.trans hu₂.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun b _ => ?_
  symm
  refine Finset.card_image_of_injOn ?_
  intro u₁ hu₁ u₂ hu₂ hM
  simp only [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
  exact ext_of_eraseCoord_and_eval M (hu₁.2.trans hu₂.2.symm) hM

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_359491_R1.H1 := by
  rintro ⟨Γ, hGΓ, m, w, hw, hNFΓ, hLE⟩ h2 h3
  obtain ⟨S, k₀, hSne, hk₀0, hk₀1, hLift⟩ := @h2 Γ hGΓ hNFΓ
  choose B hSB hB using hLift
  choose G hGG hFG hLawG hφex using fun M => hLE (B M)
  choose φ hφinj hφmul using hφex
  refine ⟨↥(RestrictedProd G), inferInstance, h3 G hFG (RestrictedProd G) (fun _ => Iff.rfl), ?_, ?_⟩
  · intro hUA
    obtain ⟨a, ha⟩ := hUA
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    have hSge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSne.card_pos
    set k : ℝ := 1 - (1 - k₀) / (S.card : ℝ)
    have hk0 : 0 < k := by
      have h1 : (1 - k₀) / (S.card : ℝ) ≤ 1 - k₀ :=
        div_le_self (by linarith) hSge1
      linarith
    have hk1 : k < 1 := by
      have h1 : 0 < (1 - k₀) / (S.card : ℝ) := div_pos (by linarith) hSpos
      linarith
    set M : ℕ := a k S.card
    set A : Finset ↥(RestrictedProd G) := S.image (fun s => singleHom M (φ M s))
    have hAcard : A.card = S.card := by
      refine Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ heq => ?_
      exact hφinj M (hSB M hs₁) (hSB M hs₂) (singleHom_injective M heq)
    obtain ⟨U, hUcard, hUinter⟩ := ha A k hk0 hk1
    rw [hAcard] at hUcard
    have hUne : U.Nonempty := by
      obtain ⟨s₀, hs₀⟩ := hSne
      have hy : singleHom M (φ M s₀) ∈ A := Finset.mem_image_of_mem _ hs₀
      have hlt : k * (U.card : ℝ) <
          ((U ∩ U.image (singleHom M (φ M s₀) * ·)).card : ℝ) := by
        convert hUinter _ hy
      have hpos : 0 < (U ∩ U.image (singleHom M (φ M s₀) * ·)).card := by
        by_contra h0
        have h0' : (U ∩ U.image (singleHom M (φ M s₀) * ·)).card = 0 := Nat.eq_zero_of_not_pos h0
        rw [h0', Nat.cast_zero] at hlt
        have hnn : 0 ≤ k * (U.card : ℝ) := mul_nonneg hk0.le (Nat.cast_nonneg _)
        linarith
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (Finset.mem_inter.mp hu).1⟩
    have hUbound : ∀ s ∈ S,
        (((U.image (singleHom M (φ M s) * ·)) \ U).card : ℝ) < (1 - k) * (U.card : ℝ) := by
      intro s hs
      have hlt : k * (U.card : ℝ) <
          ((U ∩ U.image (singleHom M (φ M s) * ·)).card : ℝ) := by
        convert hUinter _ (Finset.mem_image_of_mem _ hs)
      have hadd := card_sdiff_add_inter_image_mul U (singleHom M (φ M s))
      have haddR : (((U.image (singleHom M (φ M s) * ·)) \ U).card : ℝ) +
          ((U ∩ U.image (singleHom M (φ M s) * ·)).card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast hadd
      linarith
    have hsum_lt :
        ∑ s ∈ S, (((U.image (singleHom M (φ M s) * ·)) \ U).card : ℝ) <
          (1 - k₀) * (U.card : ℝ) := by
      have h1 := Finset.sum_lt_sum_of_nonempty hSne hUbound
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hmul : (S.card : ℝ) * ((1 - k) * (U.card : ℝ)) = (1 - k₀) * (U.card : ℝ) := by
        have h1mk : (S.card : ℝ) * (1 - k) = 1 - k₀ := by
          dsimp [k]
          field_simp [hSpos.ne']
          ring
        linarith [mul_assoc (S.card : ℝ) (1 - k) (U.card : ℝ),
          congrArg (· * (U.card : ℝ)) h1mk]
      linarith
    set Fb : ↥(RestrictedProd G) → Finset (G M) :=
      fun b => (U.filter (fun u => eraseCoord M u = b)).image (fun u => u.1 M)
    set Bset : Finset ↥(RestrictedProd G) := U.image (eraseCoord M)
    have hsum_eq :
        ∑ s ∈ S, (((U.image (singleHom M (φ M s) * ·)) \ U).card : ℝ) =
          ∑ b ∈ Bset, ∑ s ∈ S, (((Fb b).image (φ M s * ·) \ Fb b).card : ℝ) := by
      calc
        ∑ s ∈ S, (((U.image (singleHom M (φ M s) * ·)) \ U).card : ℝ)
            = ∑ s ∈ S, ∑ b ∈ Bset, (((Fb b).image (φ M s * ·) \ Fb b).card : ℝ) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              have hfib := fiber_boundary_sum M U (φ M s)
              exact_mod_cast hfib
        _ = ∑ b ∈ Bset, ∑ s ∈ S, (((Fb b).image (φ M s * ·) \ Fb b).card : ℝ) :=
              Finset.sum_comm
    have hcard_eq : (U.card : ℝ) = ∑ b ∈ Bset, ((Fb b).card : ℝ) := by
      exact_mod_cast fiber_card_sum M U
    have hB_lt :
        ∑ b ∈ Bset, ∑ s ∈ S, (((Fb b).image (φ M s * ·) \ Fb b).card : ℝ) <
          ∑ b ∈ Bset, (1 - k₀) * ((Fb b).card : ℝ) := by
      rw [← hsum_eq, ← Finset.mul_sum, ← hcard_eq]
      exact hsum_lt
    have hex_b : ∃ b ∈ Bset,
        ∑ s ∈ S, (((Fb b).image (φ M s * ·) \ Fb b).card : ℝ) <
          (1 - k₀) * ((Fb b).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hge := Finset.sum_le_sum hall
      linarith
    obtain ⟨b, hbB, hb_lt⟩ := hex_b
    have hVb_ne : (Fb b).Nonempty := by
      obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hbB
      exact ⟨u.1 M, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨huU, rfl⟩)⟩
    have hVb_card_le : (Fb b).card ≤ U.card := by
      calc
        (Fb b).card ≤ (U.filter (fun u => eraseCoord M u = b)).card := Finset.card_image_le
        _ ≤ U.card := Finset.card_filter_le _ _
    have hVb_inter : ∀ s ∈ S,
        k₀ * ((Fb b).card : ℝ) < ((Fb b ∩ (Fb b).image (φ M s * ·)).card : ℝ) := by
      intro s hs
      have hterm : (((Fb b).image (φ M s * ·) \ Fb b).card : ℝ) ≤
          ∑ s' ∈ S, (((Fb b).image (φ M s' * ·) \ Fb b).card : ℝ) :=
        Finset.single_le_sum (f := fun s' => (((Fb b).image (φ M s' * ·) \ Fb b).card : ℝ))
          (fun s' _ => Nat.cast_nonneg _) hs
      have hs_lt : (((Fb b).image (φ M s * ·) \ Fb b).card : ℝ) < (1 - k₀) * ((Fb b).card : ℝ) :=
        lt_of_le_of_lt hterm hb_lt
      have hadd := card_sdiff_add_inter_image_mul (Fb b) (φ M s)
      have haddR : (((Fb b).image (φ M s * ·) \ Fb b).card : ℝ) +
          ((Fb b ∩ (Fb b).image (φ M s * ·)).card : ℝ) = ((Fb b).card : ℝ) := by
        exact_mod_cast hadd
      linarith
    have hMle := hB M (G M) (φ M) (hφinj M) (hφmul M) (Fb b) hVb_ne hVb_inter
    omega
  · exact satisfiesLaw_restrictedProd hw hLawG

end OMA.R_mo_359491_R1_H1_R1
