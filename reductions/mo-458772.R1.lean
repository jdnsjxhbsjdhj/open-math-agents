import OMAStatements.S_mo_458772
import Mathlib

/-!
Reduction of `mo-458772` (Finite fixed fields of the first Weyl division algebra)
via uniqueness of the first Weyl division algebra (`H1`), absence of nontrivial
finite-order inner automorphisms (`H2`), and existence of an invariant Weyl pair
generating a right-fraction division subalgebra of right index at most `|G|` (`H3`).

Inside `main`, we prove the Dedekind-Jacobson linear independence theorem for
outer automorphisms of a division ring and combine it with Gaussian elimination
over a division ring to deduce that any right-index-at-most-`|G|` invariant
division subalgebra must equal the full fixed division algebra `D^G`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_458772_R1
open OMA.S_mo_458772

/-- Uniqueness of the first Weyl division algebra over `ℂ` up to `ℂ`-algebra isomorphism. -/
def H1 : Prop :=
  ∀ (D E : Type) [DivisionRing D] [Algebra ℂ D] [DivisionRing E] [Algebra ℂ E],
    IsFirstWeylDivisionAlgebra D → IsFirstWeylDivisionAlgebra E →
    Nonempty (D ≃ₐ[ℂ] E)

/-- Every finite-order inner `ℂ`-algebra automorphism of a first Weyl division algebra is trivial. -/
def H2 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D], IsFirstWeylDivisionAlgebra D →
  ∀ (g : D ≃ₐ[ℂ] D) (n : ℕ), 0 < n → g ^ n = 1 →
  (∃ c : D, c ≠ 0 ∧ ∀ z : D, g z = c * z * c⁻¹) → g = 1

/-- Every finite group `G` of `ℂ`-automorphisms of a first Weyl division algebra `D`
fixes a Weyl division subalgebra `E ⊆ D^G` over which `D` is right-spanned by at most `|G|` elements. -/
def H3 : Prop :=
  ∀ (D : Type) [DivisionRing D] [Algebra ℂ D], IsFirstWeylDivisionAlgebra D →
  ∀ (G : Subgroup (D ≃ₐ[ℂ] D)) [Finite G],
    ∃ (E : Subalgebra ℂ D),
      (∀ z ∈ E, z⁻¹ ∈ E) ∧
      (∀ z ∈ E, ∀ g : G, (g : D ≃ₐ[ℂ] D) z = z) ∧
      (∃ u v : D, u ∈ E ∧ v ∈ E ∧ v * u - u * v = 1 ∧
        ∀ z ∈ E, ∃ a ∈ Algebra.adjoin ℂ ({u, v} : Set D),
          ∃ b ∈ Algebra.adjoin ℂ ({u, v} : Set D), b ≠ 0 ∧ z = a * b⁻¹) ∧
      (∃ s : Finset D, s.card ≤ Nat.card G ∧
        ∀ z : D, ∃ c : D → D, (∀ x ∈ s, c x ∈ E) ∧ z = ∑ x ∈ s, x * c x)

section Helpers

/-- Homogeneous left-linear system over any division ring with fewer equations than unknowns
has a nontrivial solution. -/
private lemma exists_nonzero_solution {D : Type*} [DivisionRing D] {ι : Type*} [DecidableEq ι]
    (s : Finset D) :
    ∀ (t : Finset ι) (f : ι → D → D), s.card < t.card →
      ∃ a : ι → D, (∀ i, i ∉ t → a i = 0) ∧ (∃ i ∈ t, a i ≠ 0) ∧
        ∀ x ∈ s, ∑ i ∈ t, a i * f i x = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro t f ht
    have hne : t.Nonempty := Finset.card_pos.mp ht
    obtain ⟨i₀, hi₀⟩ := hne
    refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ⟨i₀, hi₀, by simp⟩, ?_⟩
    · intro i hi
      simp [show i ≠ i₀ from fun h => hi (h ▸ hi₀)]
    · intro x hx
      simp at hx
  | @insert x₀ s' hx₀ ih =>
    intro t f ht
    rw [Finset.card_insert_of_notMem hx₀] at ht
    by_cases hall : ∀ i ∈ t, f i x₀ = 0
    · obtain ⟨a, hsupp, hnz, hsol⟩ := ih t f (Nat.lt_of_succ_lt ht)
      refine ⟨a, hsupp, hnz, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · apply Finset.sum_eq_zero
        intro i hi
        simp [hall i hi]
      · exact hsol x hx'
    · push Not at hall
      obtain ⟨i₀, hi₀, hfi₀⟩ := hall
      let t' := t.erase i₀
      have ht'card : s'.card < t'.card := by
        have h1 : t'.card + 1 = t.card := Finset.card_erase_add_one hi₀
        omega
      let f' : ι → D → D := fun i x => f i x - f i x₀ * (f i₀ x₀)⁻¹ * f i₀ x
      obtain ⟨b, hb_supp, ⟨i₁, hi₁, hbi₁⟩, hb_sol⟩ := ih t' f' ht'card
      let a₀ : D := -(∑ i ∈ t', b i * f i x₀) * (f i₀ x₀)⁻¹
      let a : ι → D := fun i => if i = i₀ then a₀ else b i
      have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁).1
      have hi₁_mem : i₁ ∈ t := (Finset.mem_erase.mp hi₁).2
      refine ⟨a, ?_, ⟨i₁, hi₁_mem, by simp [a, hi₁_ne, hbi₁]⟩, ?_⟩
      · intro i hi
        have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀)
        have hnt' : i ∉ t' := fun h => hi (Finset.mem_erase.mp h).2
        simp [a, hne, hb_supp i hnt']
      · intro x hx
        have hsplit : ∑ i ∈ t, a i * f i x = a i₀ * f i₀ x + ∑ i ∈ t', a i * f i x := by
          rw [← Finset.add_sum_erase t (fun i => a i * f i x) hi₀]
        have hsum_t' : ∑ i ∈ t', a i * f i x = ∑ i ∈ t', b i * f i x := by
          apply Finset.sum_congr rfl
          intro i hi
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [a, hne]
        rw [hsplit, hsum_t']
        have ha₀_val : a i₀ = a₀ := by simp [a]
        rw [ha₀_val]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · dsimp only [a₀]
          rw [mul_assoc, inv_mul_cancel₀ hfi₀, mul_one, neg_add_cancel]
        · have hbx := hb_sol x hx'
          dsimp only [f'] at hbx
          have hexp : ∑ i ∈ t', b i * (f i x - f i x₀ * (f i₀ x₀)⁻¹ * f i₀ x) =
              (∑ i ∈ t', b i * f i x) -
              (∑ i ∈ t', b i * f i x₀) * (f i₀ x₀)⁻¹ * f i₀ x := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
          rw [hexp, sub_eq_zero] at hbx
          dsimp only [a₀]
          rw [hbx, neg_mul, neg_mul, neg_add_cancel]

/-- Dedekind-Jacobson linear independence of pairwise non-conjugate automorphisms of a division ring. -/
private lemma dedekind_jacobson {D : Type*} [DivisionRing D] [DecidableEq D]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → (D ≃+* D))
    (houter : ∀ i j, (∃ c : D, c ≠ 0 ∧ ∀ z : D, g i z = c * g j z * c⁻¹) → i = j) :
    ∀ (k : ℕ) (a : ι → D),
      (Finset.univ.filter (fun i => a i ≠ 0)).card = k →
      (∀ z : D, ∑ i : ι, a i * g i z = 0) →
      ∀ i : ι, a i = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk hzero
    by_cases hk0 : k = 0
    · intro i
      by_contra hai
      have hpos : 0 < (Finset.univ.filter (fun j => a j ≠ 0)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩⟩
      omega
    · have hne : (Finset.univ.filter (fun j => a j ≠ 0)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hne
      have hai₀ : a i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      let b : ι → D := fun i => (a i₀)⁻¹ * a i
      have hbi₀ : b i₀ = 1 := inv_mul_cancel₀ hai₀
      have hb_zero : ∀ z : D, ∑ i : ι, b i * g i z = 0 := by
        intro z
        have h1 : ∑ i : ι, b i * g i z = (a i₀)⁻¹ * ∑ i : ι, a i * g i z := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp [b, mul_assoc]
        rw [h1, hzero z, mul_zero]
      have hb_supp : Finset.univ.filter (fun i => b i ≠ 0) =
          Finset.univ.filter (fun i => a i ≠ 0) := by
        ext i
        simp [b, inv_ne_zero hai₀]
      have hcomm : ∀ (w : D) (i : ι), b i * g i w = g i₀ w * b i := by
        intro w
        let c : ι → D := fun i => b i * g i w - g i₀ w * b i
        have hci₀ : c i₀ = 0 := by simp [c, hbi₀]
        have hc_sub : Finset.univ.filter (fun i => c i ≠ 0) ⊂
            Finset.univ.filter (fun i => b i ≠ 0) := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro i hi
            rw [Finset.mem_filter] at hi ⊢
            refine ⟨Finset.mem_univ i, ?_⟩
            intro hbi
            exact hi.2 (by simp [c, hbi])
          · intro heq
            have : i₀ ∈ Finset.univ.filter (fun i => c i ≠ 0) := by
              rw [heq, Finset.mem_filter]
              exact ⟨Finset.mem_univ i₀, by simp [hbi₀]⟩
            exact (Finset.mem_filter.mp this).2 hci₀
        have hc_card : (Finset.univ.filter (fun i => c i ≠ 0)).card < k := by
          rw [← hk, ← hb_supp]
          exact Finset.card_lt_card hc_sub
        have hc_zero : ∀ z : D, ∑ i : ι, c i * g i z = 0 := by
          intro z
          calc ∑ i : ι, c i * g i z
              = ∑ i : ι, (b i * g i (w * z) - g i₀ w * (b i * g i z)) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  simp only [c, sub_mul, map_mul, mul_assoc]
            _ = (∑ i : ι, b i * g i (w * z)) - g i₀ w * (∑ i : ι, b i * g i z) := by
                  rw [Finset.sum_sub_distrib, Finset.mul_sum]
            _ = 0 - g i₀ w * 0 := by rw [hb_zero (w * z), hb_zero z]
            _ = 0 := by simp
        intro i
        have := ih _ hc_card c rfl hc_zero i
        exact sub_eq_zero.mp this
      have hb_only : ∀ i : ι, i ≠ i₀ → b i = 0 := by
        intro i hne_i
        by_contra hbi
        have hconj : ∃ c : D, c ≠ 0 ∧ ∀ z : D, g i z = c * g i₀ z * c⁻¹ := by
          refine ⟨(b i)⁻¹, inv_ne_zero hbi, ?_⟩
          intro z
          have h1 := hcomm z i
          calc g i z = (b i)⁻¹ * (b i * g i z) := by rw [← mul_assoc, inv_mul_cancel₀ hbi, one_mul]
            _ = (b i)⁻¹ * (g i₀ z * b i) := by rw [h1]
            _ = (b i)⁻¹ * g i₀ z * (b i)⁻¹⁻¹ := by rw [inv_inv, mul_assoc]
        exact hne_i (houter i i₀ hconj)
      have h1 : (1 : D) = 0 := by
        have hz := hb_zero 1
        have hsum : ∑ i : ι, b i * g i 1 = b i₀ * g i₀ 1 := by
          rw [Finset.sum_eq_single i₀]
          · intro i _ hne_i
            simp [hb_only i hne_i]
          · intro h
            exact absurd (Finset.mem_univ i₀) h
        rw [hsum, hbi₀, map_one, mul_one] at hz
        exact hz
      exact absurd h1 one_ne_zero

/-- A division `ℂ`-subalgebra (closed under inverses) inherits a `DivisionRing` structure. -/
private noncomputable abbrev subalgebraDivisionRing {D : Type*} [DivisionRing D] [Algebra ℂ D]
    (E : Subalgebra ℂ D) (hinv : ∀ z ∈ E, z⁻¹ ∈ E) : DivisionRing E :=
  { (inferInstance : Ring E) with
    inv := fun x => ⟨x.1⁻¹, hinv x.1 x.2⟩
    mul_inv_cancel := fun x hx => by
      apply Subtype.ext
      exact mul_inv_cancel₀ (fun h => hx (Subtype.ext h))
    inv_zero := by
      apply Subtype.ext
      exact inv_zero
    nnqsmul := _
    qsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul_def := fun _ _ => rfl
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩ }

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_458772.main := by
  intro hH1 hH2 hH3 D _ _ hD G _
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨E, hEinv, hEfix, ⟨u, v, hu, hv, hcomm, hfrac⟩, ⟨s, hscard, hspan⟩⟩ := hH3 D hD G
  -- First prove that every G-fixed element of D belongs to E.
  have hEeq : ∀ y : D, (∀ g : G, (g : D ≃ₐ[ℂ] D) y = y) → y ∈ E := by
    intro y hy
    by_contra hyE
    -- s is nonempty because 1 ≠ 0 is in the right E-span of s.
    have hsne : s.Nonempty := by
      by_contra hsempty
      rw [Finset.not_nonempty_iff_eq_empty] at hsempty
      obtain ⟨c, _, h1⟩ := hspan 1
      rw [hsempty, Finset.sum_empty] at h1
      exact one_ne_zero h1
    obtain ⟨x₀, hx₀⟩ := hsne
    -- Express x₀ * y in the right E-span of s, then solve for x₀ over F = D^G.
    obtain ⟨c₀, hc₀E, hx₀y⟩ := hspan (x₀ * y)
    let w : D := y - c₀ x₀
    have hw_ne : w ≠ 0 := by
      intro hw0
      have : y = c₀ x₀ := sub_eq_zero.mp hw0
      exact hyE (this ▸ hc₀E x₀ hx₀)
    have hw_fix : ∀ g : G, (g : D ≃ₐ[ℂ] D) w = w := by
      intro g
      simp only [w, map_sub, hy g, hEfix (c₀ x₀) (hc₀E x₀ hx₀) g]
    have hwinv_fix : ∀ g : G, (g : D ≃ₐ[ℂ] D) w⁻¹ = w⁻¹ := by
      intro g
      rw [map_inv₀, hw_fix g]
    let s' : Finset D := s.erase x₀
    have hx₀_eq : x₀ = ∑ x ∈ s', x * (c₀ x * w⁻¹) := by
      have hsplit : ∑ x ∈ s, x * c₀ x = x₀ * c₀ x₀ + ∑ x ∈ s', x * c₀ x := by
        rw [← Finset.add_sum_erase s (fun x => x * c₀ x) hx₀]
      have hmul : x₀ * w = ∑ x ∈ s', x * c₀ x := by
        dsimp only [w]
        rw [mul_sub, hx₀y, hsplit, add_sub_cancel_left]
      calc x₀ = (x₀ * w) * w⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hw_ne, mul_one]
        _ = (∑ x ∈ s', x * c₀ x) * w⁻¹ := by rw [hmul]
        _ = ∑ x ∈ s', x * (c₀ x * w⁻¹) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro x _
              rw [mul_assoc]
    -- Every z ∈ D is a right D^G-linear combination of s', and s'.card < Fintype.card G.
    have hspan' : ∀ z : D, ∃ d : D → D,
        (∀ x ∈ s', ∀ g : G, (g : D ≃ₐ[ℂ] D) (d x) = d x) ∧ z = ∑ x ∈ s', x * d x := by
      intro z
      obtain ⟨c, hcE, hz⟩ := hspan z
      refine ⟨fun x => c x + c₀ x * w⁻¹ * c x₀, ?_, ?_⟩
      · intro x hx g
        have hx_s : x ∈ s := (Finset.mem_erase.mp hx).2
        simp only [map_add, map_mul, hEfix (c x) (hcE x hx_s) g,
          hEfix (c₀ x) (hc₀E x hx_s) g, hwinv_fix g, hEfix (c x₀) (hcE x₀ hx₀) g]
      · have hsplit : ∑ x ∈ s, x * c x = x₀ * c x₀ + ∑ x ∈ s', x * c x := by
          rw [← Finset.add_sum_erase s (fun x => x * c x) hx₀]
        rw [hz, hsplit, hx₀_eq, Finset.sum_mul, add_comm, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [mul_add, mul_assoc]
    have hs'card : s'.card < (Finset.univ : Finset G).card := by
      have h1 : s'.card + 1 = s.card := Finset.card_erase_add_one hx₀
      have h2 : Nat.card G = (Finset.univ : Finset G).card := by
        rw [Nat.card_eq_fintype_card, Finset.card_univ]
      omega
    -- Solve ∑ g : G, a g * g x = 0 for all x ∈ s' with a ≠ 0.
    obtain ⟨a, _, ⟨g₁, _, hag₁⟩, hsol⟩ :=
      exists_nonzero_solution s' (Finset.univ : Finset G) (fun g x => (g : D ≃ₐ[ℂ] D) x) hs'card
    have hall_zero : ∀ z : D, ∑ g : G, a g * (g : D ≃ₐ[ℂ] D) z = 0 := by
      intro z
      obtain ⟨d, hdfix, hz⟩ := hspan' z
      rw [hz]
      calc ∑ g : G, a g * (g : D ≃ₐ[ℂ] D) (∑ x ∈ s', x * d x)
          = ∑ g : G, ∑ x ∈ s', a g * (g : D ≃ₐ[ℂ] D) x * d x := by
              apply Finset.sum_congr rfl
              intro g _
              rw [map_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx
              rw [map_mul, hdfix x hx g, mul_assoc]
        _ = ∑ x ∈ s', (∑ g : G, a g * (g : D ≃ₐ[ℂ] D) x) * d x := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.sum_mul]
        _ = ∑ x ∈ s', 0 * d x := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [hsol x hx]
        _ = 0 := by simp
    -- Deduce a = 0 from Dedekind-Jacobson and H2, contradicting a g₁ ≠ 0.
    have houter : ∀ g₁ g₂ : G,
        (∃ c : D, c ≠ 0 ∧ ∀ z : D, (g₁ : D ≃ₐ[ℂ] D) z = c * (g₂ : D ≃ₐ[ℂ] D) z * c⁻¹) →
        g₁ = g₂ := by
      intro i j ⟨c, hc, hconj⟩
      let q : G := i * j⁻¹
      have hord : 0 < orderOf q := orderOf_pos q
      have hpow : (q : D ≃ₐ[ℂ] D) ^ orderOf q = 1 := by
        have h1 : q ^ orderOf q = 1 := pow_orderOf_eq_one q
        exact_mod_cast congrArg Subtype.val h1
      have hinner : ∀ z : D, (q : D ≃ₐ[ℂ] D) z = c * z * c⁻¹ := by
        intro z
        have hqval : (q : D ≃ₐ[ℂ] D) z = (i : D ≃ₐ[ℂ] D) ((j : D ≃ₐ[ℂ] D).symm z) := rfl
        rw [hqval, hconj ((j : D ≃ₐ[ℂ] D).symm z), AlgEquiv.apply_symm_apply]
      have hq1 : (q : D ≃ₐ[ℂ] D) = 1 := hH2 D hD (q : D ≃ₐ[ℂ] D) (orderOf q) hord hpow ⟨c, hc, hinner⟩
      have hq1' : q = 1 := Subtype.ext hq1
      exact mul_inv_eq_one.mp hq1'
    have ha0 := dedekind_jacobson (fun g : G => (g : D ≃ₐ[ℂ] D).toRingEquiv) houter
      (Finset.univ.filter (fun g : G => a g ≠ 0)).card a rfl hall_zero g₁
    exact hag₁ ha0
  -- Now endow E with DivisionRing and prove IsFirstWeylDivisionAlgebra E.
  let _ : DivisionRing E := subalgebraDivisionRing E hEinv
  have hEweyl : IsFirstWeylDivisionAlgebra E := by
    refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ?_, ?_⟩
    · apply Subtype.ext
      exact hcomm
    · intro z
      obtain ⟨a, ha, b, hb, hbne, hz⟩ := hfrac z.1 z.2
      have hsub : Algebra.adjoin ℂ ({u, v} : Set D) =
          (Algebra.adjoin ℂ ({⟨u, hu⟩, ⟨v, hv⟩} : Set E)).map E.val := by
        rw [AlgHom.map_adjoin]
        congr 1
        ext x
        simp [eq_comm]
      rw [hsub] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      refine ⟨a', ha', b', hb', ?_, ?_⟩
      · intro hb'0
        exact hbne (congrArg Subtype.val hb'0)
      · apply Subtype.ext
        exact hz
  -- Apply H1 to get a ℂ-algebra isomorphism D ≃ₐ[ℂ] E and compose with E.val.
  obtain ⟨φ⟩ := hH1 D E hD hEweyl
  refine ⟨E.val.comp φ.toAlgHom, Subtype.val_injective.comp φ.injective, ?_⟩
  ext z
  simp only [Set.mem_range, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    Subalgebra.coe_val, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, rfl⟩ g
    exact hEfix (φ w).1 (φ w).2 g
  · intro hz
    have hzE : z ∈ E := hEeq z hz
    exact ⟨φ.symm ⟨z, hzE⟩, by simp⟩

end OMA.R_mo_458772_R1
