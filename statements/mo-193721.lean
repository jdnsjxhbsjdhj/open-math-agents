import Mathlib

/-!
# Stable Range of Classifying Spaces, Iterated Loop Spaces, Braid Groups,
Symmetric Groups, and $\operatorname{Aut}(F_n)$

Source: https://mathoverflow.net/questions/193721
- Question: "Stable range of some classifying spaces and iterated loop spaces"
  Discusses Galatius's remarks on homological stability and stable homology of classifying
  spaces vs. iterated loop spaces:
  - Example 1: Braid groups $B_n$ with $B B_\infty \simeq_{H_*} \Omega^2_0 S^2$.
  - Example 2: $\operatorname{Aut}(F_n)$ with $B \operatorname{Aut}(F_\infty) \simeq_{H_*} \Omega^\infty_0 S^\infty \simeq_{H_*} B \Sigma_\infty$.
  - Question: Sequences of groups $G_n \to G_{n+1}$ with $B G_\infty \simeq_{H_*} \Omega^i_0 X$
    (in particular $\Omega^n_0 S^n$) for $2 < i < \infty$.

Conventions & Scope:
- Part 1 (Eckmann–Hilton Theorem & $H_1$-Stabilization for Sequential Colimits of Groups):
  1. Eckmann–Hilton Theorem: any two unital operations sharing an identity and satisfying the
     interchange law (modeling $\pi_1(\Omega^i_0 X)$ for $i \ge 2$) coincide and are commutative
     and associative.
  2. Explicit sequential colimit group `SeqColim G f` of any directed sequence of groups
     $G_0 \xrightarrow{f_0} G_1 \xrightarrow{f_1} \dots$, its universal property, and the
     **$H_1(BG_\infty; \mathbb{Z})$ Stabilization Theorem**: if
     `Abelianization.map (f n)` is bijective for all $n \ge N$, then
     `Abelianization (G N) ≃* Abelianization (SeqColim G f)`.
- Part 2 (Example 1 vs. Barratt–Priddy–Quillen: Artin Braid Groups $B_n$ vs. Symmetric Groups $\Sigma_n$):
  1. Artin braid groups `BraidGroup n` via generators and braid relations, with stabilization
     maps `braidStab n : BraidGroup n →* BraidGroup (n + 1)`. For all $n \ge 2$,
     `Abelianization (BraidGroup n) ≃* Multiplicative ℤ`, and hence
     `Abelianization (SeqColim BraidGroup braidStab) ≃* Multiplicative ℤ`
     (matching $H_1(\Omega^2_0 S^2; \mathbb{Z}) \cong \mathbb{Z}$).
  2. Symmetric groups `SymGroup n = Equiv.Perm (Fin n)` with stabilization inclusions
     `symStab n : SymGroup n →* SymGroup (n + 1)`. For all $n \ge 2$, the commutator subgroup
     equals `alternatingGroup (Fin n)`, `Abelianization (SymGroup n) ≃* ℤˣ`, and hence
     `Abelianization (SeqColim SymGroup symStab) ≃* ℤˣ`
     (matching $H_1(\Omega^\infty_0 S^\infty; \mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$).
  3. Homological Separation: `IsEmpty (Abelianization (SeqColim BraidGroup braidStab) ≃* Abelianization (SeqColim SymGroup symStab))`.
- Part 3 (Example 2: $\operatorname{Aut}(F_n)$ — Abelianization Determinant & Nielsen Commutator Identities):
  1. For every $n \ge 1$, the canonical abelianization-determinant homomorphism
     `autFreeDet n : MulAut (FreeGroup (Fin n)) →* ℤˣ` is surjective (yielding the
     $\mathbb{Z}/2\mathbb{Z}$ quotient of $H_1(B \operatorname{Aut}(F_n); \mathbb{Z})$).
  2. For every $n \ge 3$ and distinct $i, j, k : \operatorname{Fin} n$, the elementary right
     Nielsen transvection `nielsenRight n i j hij` satisfies the exact commutator identity
     `nielsenRight n k j hkj⁻¹ * nielsenRight n i k hik⁻¹ * nielsenRight n k j hkj * nielsenRight n i k hik = nielsenRight n i j hij`,
     and hence every right and left Nielsen transvection lies in `commutator (MulAut (FreeGroup (Fin n)))`.
-/

namespace OMA.S_mo_193721

/-! ### Part 1 Definitions: Sequential Colimit of Groups -/

/-- Transition homomorphism `G m →* G n` for `m ≤ n` in a sequential system of groups. -/
def seqMap {G : ℕ → Type} [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1)) :
    ∀ {m n : ℕ}, m ≤ n → G m →* G n
  | m, n, h =>
    if heq : m = n then heq ▸ MonoidHom.id (G m)
    else
      match n, h, heq with
      | 0, h, heq => (heq (Nat.le_zero.mp h)).elim
      | n + 1, h, heq =>
        (f n).comp (seqMap f (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)))

/-- Eventual equality relation on `Σ n, G n` defining the sequential colimit. -/
def SeqRel (G : ℕ → Type) [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1))
    (x y : Σ n : ℕ, G n) : Prop :=
  ∃ (k : ℕ) (hx : x.1 ≤ k) (hy : y.1 ≤ k), seqMap f hx x.2 = seqMap f hy y.2

def seqSetoid (G : ℕ → Type) [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1)) :
    Setoid (Σ n : ℕ, G n) where
  r := SeqRel G f
  iseqv := by
    have hrefl : ∀ m, seqMap f (le_refl m) = MonoidHom.id (G m) := fun m => by
      unfold seqMap; simp
    have hsucc : ∀ {m n : ℕ} (h : m ≤ n),
        seqMap f (Nat.le_succ_of_le h) = (f n).comp (seqMap f h) := fun {m n} h => by
      have hne : m ≠ n + 1 := by omega
      conv_lhs => unfold seqMap
      simp [hne]
    have hcomp : ∀ {m n k : ℕ} (h1 : m ≤ n) (h2 : n ≤ k),
        (seqMap f h2).comp (seqMap f h1) = seqMap f (le_trans h1 h2) := by
      intro m n k h1 h2
      induction k with
      | zero =>
        have hn : n = 0 := Nat.le_zero.mp h2; subst hn
        have hm : m = 0 := Nat.le_zero.mp h1; subst hm
        simp [hrefl]
      | succ k ih =>
        by_cases hnk : n = k + 1
        · subst hnk; rw [hrefl, MonoidHom.id_comp]
        · have hle : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h2 hnk)
          rw [hsucc hle, MonoidHom.comp_assoc, ih hle, ← hsucc (le_trans h1 hle)]
    exact
      { refl := fun x => ⟨x.1, le_rfl, le_rfl, rfl⟩
        symm := fun ⟨k, hx, hy, h⟩ => ⟨k, hy, hx, h.symm⟩
        trans := by
          rintro x y z ⟨k₁, hx₁, hy₁, h₁⟩ ⟨k₂, hy₂, hz₂, h₂⟩
          refine ⟨max k₁ k₂, le_trans hx₁ (le_max_left _ _), le_trans hz₂ (le_max_right _ _), ?_⟩
          have h1' := congrArg (seqMap f (le_max_left k₁ k₂)) h₁
          have h2' := congrArg (seqMap f (le_max_right k₁ k₂)) h₂
          have hc1 : seqMap f (le_max_left k₁ k₂) (seqMap f hx₁ x.2) =
              seqMap f (le_trans hx₁ (le_max_left k₁ k₂)) x.2 := by
            rw [← MonoidHom.comp_apply, hcomp]
          have hc2 : seqMap f (le_max_left k₁ k₂) (seqMap f hy₁ y.2) =
              seqMap f (le_trans hy₁ (le_max_left k₁ k₂)) y.2 := by
            rw [← MonoidHom.comp_apply, hcomp]
          have hc3 : seqMap f (le_max_right k₁ k₂) (seqMap f hy₂ y.2) =
              seqMap f (le_trans hy₂ (le_max_right k₁ k₂)) y.2 := by
            rw [← MonoidHom.comp_apply, hcomp]
          have hc4 : seqMap f (le_max_right k₁ k₂) (seqMap f hz₂ z.2) =
              seqMap f (le_trans hz₂ (le_max_right k₁ k₂)) z.2 := by
            rw [← MonoidHom.comp_apply, hcomp]
          rw [← hc1, h1', hc2, ← hc3, h2', hc4] }

/-- The sequential colimit group `colim_n G_n`. -/
def SeqColim (G : ℕ → Type) [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1)) : Type :=
  Quotient (seqSetoid G f)

instance seqColimGroup (G : ℕ → Type) [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1)) :
    Group (SeqColim G f) := by
  have hrefl : ∀ m, seqMap f (le_refl m) = MonoidHom.id (G m) := fun m => by
    unfold seqMap; simp
  have hsucc : ∀ {m n : ℕ} (h : m ≤ n),
      seqMap f (Nat.le_succ_of_le h) = (f n).comp (seqMap f h) := fun {m n} h => by
    have hne : m ≠ n + 1 := by omega
    conv_lhs => unfold seqMap
    simp [hne]
  have hcomp : ∀ {m n k : ℕ} (h1 : m ≤ n) (h2 : n ≤ k),
      (seqMap f h2).comp (seqMap f h1) = seqMap f (le_trans h1 h2) := by
    intro m n k h1 h2
    induction k with
    | zero =>
      have hn : n = 0 := Nat.le_zero.mp h2; subst hn
      have hm : m = 0 := Nat.le_zero.mp h1; subst hm
      simp [hrefl]
    | succ k ih =>
      by_cases hnk : n = k + 1
      · subst hnk; rw [hrefl, MonoidHom.id_comp]
      · have hle : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h2 hnk)
        rw [hsucc hle, MonoidHom.comp_assoc, ih hle, ← hsucc (le_trans h1 hle)]
  exact
    { one := Quotient.mk (seqSetoid G f) ⟨0, 1⟩
      mul := Quotient.lift₂
        (fun x y => Quotient.mk (seqSetoid G f)
          ⟨max x.1 y.1, seqMap f (le_max_left x.1 y.1) x.2 * seqMap f (le_max_right x.1 y.1) y.2⟩)
        (by
          rintro x₁ y₁ x₂ y₂ ⟨k₁, hx₁, hx₂, hx⟩ ⟨k₂, hy₁, hy₂, hy⟩
          apply Quotient.sound
          let K := max (max x₁.1 y₁.1) (max (max x₂.1 y₂.1) (max k₁ k₂))
          have hK1 : max x₁.1 y₁.1 ≤ K := le_max_left _ _
          have hK2 : max x₂.1 y₂.1 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
          have hk1K : k₁ ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          have hk2K : k₂ ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          refine ⟨K, hK1, hK2, ?_⟩
          simp only [map_mul]
          have ha : seqMap f hK1 (seqMap f (le_max_left x₁.1 y₁.1) x₁.2) =
              seqMap f hK2 (seqMap f (le_max_left x₂.1 y₂.1) x₂.2) := by
            have h1 : seqMap f hK1 (seqMap f (le_max_left x₁.1 y₁.1) x₁.2) =
                seqMap f (le_trans hx₁ hk1K) x₁.2 := by rw [← MonoidHom.comp_apply, hcomp]
            have h2 : seqMap f hK2 (seqMap f (le_max_left x₂.1 y₂.1) x₂.2) =
                seqMap f (le_trans hx₂ hk1K) x₂.2 := by rw [← MonoidHom.comp_apply, hcomp]
            rw [h1, h2, ← hcomp hx₁ hk1K, ← hcomp hx₂ hk1K]
            simp only [MonoidHom.comp_apply, hx]
          have hb : seqMap f hK1 (seqMap f (le_max_right x₁.1 y₁.1) y₁.2) =
              seqMap f hK2 (seqMap f (le_max_right x₂.1 y₂.1) y₂.2) := by
            have h1 : seqMap f hK1 (seqMap f (le_max_right x₁.1 y₁.1) y₁.2) =
                seqMap f (le_trans hy₁ hk2K) y₁.2 := by rw [← MonoidHom.comp_apply, hcomp]
            have h2 : seqMap f hK2 (seqMap f (le_max_right x₂.1 y₂.1) y₂.2) =
                seqMap f (le_trans hy₂ hk2K) y₂.2 := by rw [← MonoidHom.comp_apply, hcomp]
            rw [h1, h2, ← hcomp hy₁ hk2K, ← hcomp hy₂ hk2K]
            simp only [MonoidHom.comp_apply, hy]
          rw [ha, hb])
      inv := Quotient.lift (fun x => Quotient.mk (seqSetoid G f) ⟨x.1, x.2⁻¹⟩)
        (by
          rintro x y ⟨k, hx, hy, h⟩
          apply Quotient.sound
          refine ⟨k, hx, hy, ?_⟩
          simp [map_inv, h])
      mul_assoc := by
        intro a b c
        refine Quotient.inductionOn₃ a b c fun x y z => ?_
        apply Quotient.sound
        let K := max (max x.1 y.1) z.1
        have hKeq : max x.1 (max y.1 z.1) = K := (max_assoc x.1 y.1 z.1).symm
        refine ⟨K, le_rfl, hKeq.le, ?_⟩
        simp only [map_mul, ← MonoidHom.comp_apply, hcomp, mul_assoc]
      one_mul := by
        intro a
        refine Quotient.inductionOn a fun x => ?_
        apply Quotient.sound
        refine ⟨x.1, le_of_eq (max_eq_right (Nat.zero_le x.1)), le_rfl, ?_⟩
        simp [map_mul, ← MonoidHom.comp_apply, hcomp, hrefl]
      mul_one := by
        intro a
        refine Quotient.inductionOn a fun x => ?_
        apply Quotient.sound
        refine ⟨x.1, le_of_eq (max_eq_left (Nat.zero_le x.1)), le_rfl, ?_⟩
        simp [map_mul, ← MonoidHom.comp_apply, hcomp, hrefl]
      inv_mul_cancel := by
        intro a
        refine Quotient.inductionOn a fun x => ?_
        apply Quotient.sound
        refine ⟨x.1, le_of_eq (max_self x.1), Nat.zero_le x.1, ?_⟩
        simp [map_mul, ← MonoidHom.comp_apply, hcomp, hrefl] }

/-- Canonical inclusion `G n →* SeqColim G f`. -/
def seqColimIn (G : ℕ → Type) [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1)) (n : ℕ) :
    G n →* SeqColim G f where
  toFun x := Quotient.mk (seqSetoid G f) ⟨n, x⟩
  map_one' := by
    apply Quotient.sound
    have hrefl : seqMap f (le_refl n) = MonoidHom.id (G n) := by unfold seqMap; simp
    exact ⟨n, le_rfl, Nat.zero_le n, by simp [hrefl]⟩
  map_mul' x y := by
    apply Quotient.sound
    have hrefl : ∀ m, seqMap f (le_refl m) = MonoidHom.id (G m) := fun m => by unfold seqMap; simp
    have hsucc : ∀ {m k : ℕ} (h : m ≤ k),
        seqMap f (Nat.le_succ_of_le h) = (f k).comp (seqMap f h) := fun {m k} h => by
      have hne : m ≠ k + 1 := by omega
      conv_lhs => unfold seqMap
      simp [hne]
    have hcomp : ∀ {m k l : ℕ} (h1 : m ≤ k) (h2 : k ≤ l),
        (seqMap f h2).comp (seqMap f h1) = seqMap f (le_trans h1 h2) := by
      intro m k l h1 h2
      induction l with
      | zero =>
        have hk : k = 0 := Nat.le_zero.mp h2; subst hk
        have hm : m = 0 := Nat.le_zero.mp h1; subst hm
        simp [hrefl]
      | succ l ih =>
        by_cases hkl : k = l + 1
        · subst hkl; rw [hrefl, MonoidHom.id_comp]
        · have hle : k ≤ l := Nat.le_of_lt_succ (lt_of_le_of_ne h2 hkl)
          rw [hsucc hle, MonoidHom.comp_assoc, ih hle, ← hsucc (le_trans h1 hle)]
    refine ⟨n, le_rfl, le_of_eq (max_self n), ?_⟩
    simp only [map_mul, ← MonoidHom.comp_apply, hcomp, hrefl, MonoidHom.id_apply]

/-! ### Part 2 Definitions: Artin Braid Groups and Symmetric Groups -/

/-- Artin braid relations on `n - 1` generators `σ_0, ..., σ_{n-2}`. -/
def braidRels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  { r | ∃ (i j : Fin (n - 1)), (i : ℕ) + 2 ≤ (j : ℕ) ∧
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ } ∪
  { r | ∃ (i j : Fin (n - 1)), (i : ℕ) + 1 = (j : ℕ) ∧
      r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ }

/-- The Artin braid group `B_n` on `n` strands. -/
abbrev BraidGroup (n : ℕ) : Type := PresentedGroup (braidRels n)

/-- Stabilization homomorphism `B_n →* B_{n+1}` adding one unbraided strand. -/
def braidStab (n : ℕ) : BraidGroup n →* BraidGroup (n + 1) :=
  PresentedGroup.toGroup (f := fun i : Fin (n - 1) =>
    PresentedGroup.of (rels := braidRels (n + 1)) ⟨i.1, by omega⟩) (by
    rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · have hmem : FreeGroup.of (⟨i.1, by omega⟩ : Fin (n + 1 - 1)) *
          FreeGroup.of (⟨j.1, by omega⟩ : Fin (n + 1 - 1)) *
          (FreeGroup.of (⟨i.1, by omega⟩ : Fin (n + 1 - 1)))⁻¹ *
          (FreeGroup.of (⟨j.1, by omega⟩ : Fin (n + 1 - 1)))⁻¹ ∈ braidRels (n + 1) :=
        Or.inl ⟨⟨i.1, by omega⟩, ⟨j.1, by omega⟩, hij, rfl⟩
      have h1 : PresentedGroup.mk (rels := braidRels (n + 1))
          (FreeGroup.of ⟨i.1, by omega⟩ * FreeGroup.of ⟨j.1, by omega⟩ *
            (FreeGroup.of ⟨i.1, by omega⟩)⁻¹ * (FreeGroup.of ⟨j.1, by omega⟩)⁻¹) = 1 :=
        QuotientGroup.eq_one_iff _ |>.mpr (Subgroup.subset_normalClosure hmem)
      simpa [PresentedGroup.of, map_mul, map_inv] using h1
    · have hmem : FreeGroup.of (⟨i.1, by omega⟩ : Fin (n + 1 - 1)) *
          FreeGroup.of (⟨j.1, by omega⟩ : Fin (n + 1 - 1)) *
          FreeGroup.of (⟨i.1, by omega⟩ : Fin (n + 1 - 1)) *
          (FreeGroup.of (⟨j.1, by omega⟩ : Fin (n + 1 - 1)) *
            FreeGroup.of (⟨i.1, by omega⟩ : Fin (n + 1 - 1)) *
            FreeGroup.of (⟨j.1, by omega⟩ : Fin (n + 1 - 1)))⁻¹ ∈ braidRels (n + 1) :=
        Or.inr ⟨⟨i.1, by omega⟩, ⟨j.1, by omega⟩, hij, rfl⟩
      have h1 : PresentedGroup.mk (rels := braidRels (n + 1))
          (FreeGroup.of ⟨i.1, by omega⟩ * FreeGroup.of ⟨j.1, by omega⟩ *
            FreeGroup.of ⟨i.1, by omega⟩ *
            (FreeGroup.of ⟨j.1, by omega⟩ * FreeGroup.of ⟨i.1, by omega⟩ *
              FreeGroup.of ⟨j.1, by omega⟩)⁻¹) = 1 :=
        QuotientGroup.eq_one_iff _ |>.mpr (Subgroup.subset_normalClosure hmem)
      simpa [PresentedGroup.of, map_mul, map_inv] using h1)

/-- The symmetric group `Σ_n`. -/
abbrev SymGroup (n : ℕ) : Type := Equiv.Perm (Fin n)

/-- Stabilization inclusion `Σ_n →* Σ_{n+1}` fixing the last element. -/
def symStab (n : ℕ) : SymGroup n →* SymGroup (n + 1) where
  toFun σ :=
    { toFun := fun i => if h : i.1 < n then (σ ⟨i.1, h⟩).castSucc else i
      invFun := fun i => if h : i.1 < n then (σ.symm ⟨i.1, h⟩).castSucc else i
      left_inv := fun i => by
        by_cases h : i.1 < n
        · simp [h]
        · simp [h]
      right_inv := fun i => by
        by_cases h : i.1 < n
        · simp [h]
        · simp [h] }
  map_one' := by
    ext i
    by_cases h : i.1 < n <;> simp [h]
  map_mul' σ τ := by
    ext i
    by_cases h : i.1 < n <;> simp [h]

/-! ### Part 3 Definitions: `Aut(F_n)`, Abelianization Determinant, and Nielsen Transvections -/

/-- Abelianization homomorphism `F_n →* Multiplicative (Fin n → ℤ)`. -/
def freeToAb (n : ℕ) : FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i (1 : ℤ))

/-- Induced matrix in `M_n(ℤ)` of an endomorphism/automorphism of `F_n` on `F_n^{ab} ≅ ℤ^n`. -/
def autFreeMatrix (n : ℕ) (φ : MulAut (FreeGroup (Fin n))) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => Multiplicative.toAdd (freeToAb n (φ (FreeGroup.of j))) i

/-- Elementary right Nielsen transvection `R_{ij}` (`x_i ↦ x_i * x_j`, fixing `x_k` for `k ≠ i`). -/
def nielsenRight (n : ℕ) (i j : Fin n) (hij : i ≠ j) : MulAut (FreeGroup (Fin n)) :=
  let fwd : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    FreeGroup.lift fun k => if k = i then FreeGroup.of i * FreeGroup.of j else FreeGroup.of k
  let bwd : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    FreeGroup.lift fun k => if k = i then FreeGroup.of i * (FreeGroup.of j)⁻¹ else FreeGroup.of k
  { toFun := fwd
    invFun := bwd
    left_inv := fun w => by
      have h : bwd.comp fwd = MonoidHom.id _ := by
        apply FreeGroup.ext_hom; intro k
        by_cases hk : k = i
        · subst hk; simp [fwd, bwd, hij.symm]
        · simp [fwd, bwd, hk]
      exact congrFun (congrArg DFunLike.coe h) w
    right_inv := fun w => by
      have h : fwd.comp bwd = MonoidHom.id _ := by
        apply FreeGroup.ext_hom; intro k
        by_cases hk : k = i
        · subst hk; simp [fwd, bwd, hij.symm]
        · simp [fwd, bwd, hk]
      exact congrFun (congrArg DFunLike.coe h) w
    map_mul' := map_mul fwd }

/-- Elementary left Nielsen transvection `L_{ij}` (`x_i ↦ x_j * x_i`, fixing `x_k` for `k ≠ i`). -/
def nielsenLeft (n : ℕ) (i j : Fin n) (hij : i ≠ j) : MulAut (FreeGroup (Fin n)) :=
  let fwd : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    FreeGroup.lift fun k => if k = i then FreeGroup.of j * FreeGroup.of i else FreeGroup.of k
  let bwd : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    FreeGroup.lift fun k => if k = i then (FreeGroup.of j)⁻¹ * FreeGroup.of i else FreeGroup.of k
  { toFun := fwd
    invFun := bwd
    left_inv := fun w => by
      have h : bwd.comp fwd = MonoidHom.id _ := by
        apply FreeGroup.ext_hom; intro k
        by_cases hk : k = i
        · subst hk; simp [fwd, bwd, hij.symm]
        · simp [fwd, bwd, hk]
      exact congrFun (congrArg DFunLike.coe h) w
    right_inv := fun w => by
      have h : fwd.comp bwd = MonoidHom.id _ := by
        apply FreeGroup.ext_hom; intro k
        by_cases hk : k = i
        · subst hk; simp [fwd, bwd, hij.symm]
        · simp [fwd, bwd, hk]
      exact congrFun (congrArg DFunLike.coe h) w
    map_mul' := map_mul fwd }

/-- Main theorem addressing MO 193721: Eckmann–Hilton for iterated loop spaces,
    `H_1`-stabilization for sequential colimits of groups, exact stable abelianizations of
    Artin braid groups `B_n` and symmetric groups `Σ_n` (with non-isomorphism separation),
    and `Aut(F_n)` determinant surjection and Nielsen commutator identities. -/
theorem main :
    -- Part 1: Eckmann–Hilton theorem & H_1-stabilization for sequential colimits of groups
    ((∀ (M : Type) (e : M) (op₁ op₂ : M → M → M),
        (∀ x, op₁ e x = x) → (∀ x, op₁ x e = x) →
        (∀ x, op₂ e x = x) → (∀ x, op₂ x e = x) →
        (∀ a b c d, op₂ (op₁ a b) (op₁ c d) = op₁ (op₂ a c) (op₂ b d)) →
        (op₁ = op₂) ∧ (∀ a b, op₁ a b = op₁ b a) ∧ (∀ a b c, op₁ (op₁ a b) c = op₁ a (op₁ b c))) ∧
     (∀ (G : ℕ → Type) [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1)) (N : ℕ),
        (∀ n ≥ N, Function.Bijective (Abelianization.map (f n))) →
        Nonempty (Abelianization (G N) ≃* Abelianization (SeqColim G f)))) ∧
    -- Part 2: Exact abelianizations of B_n, colim B_n, Σ_n, colim Σ_n, and separation
    ((∀ n : ℕ, 2 ≤ n → Nonempty (Abelianization (BraidGroup n) ≃* Multiplicative ℤ)) ∧
     Nonempty (Abelianization (SeqColim BraidGroup braidStab) ≃* Multiplicative ℤ) ∧
     (∀ n : ℕ, 2 ≤ n →
        commutator (SymGroup n) = alternatingGroup (Fin n) ∧
        Nonempty (Abelianization (SymGroup n) ≃* ℤˣ)) ∧
     Nonempty (Abelianization (SeqColim SymGroup symStab) ≃* ℤˣ) ∧
     IsEmpty (Abelianization (SeqColim BraidGroup braidStab) ≃*
              Abelianization (SeqColim SymGroup symStab))) ∧
    -- Part 3: Aut(F_n) abelianization-determinant surjection & Nielsen commutator identities
    ((∀ n : ℕ, 1 ≤ n →
        ∃ detHom : MulAut (FreeGroup (Fin n)) →* ℤˣ,
          (∀ φ, (detHom φ : ℤ) = (autFreeMatrix n φ).det) ∧
          Function.Surjective detHom) ∧
     (∀ (n : ℕ) (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j),
        (nielsenRight n k j hkj)⁻¹ * (nielsenRight n i k hik)⁻¹ *
          nielsenRight n k j hkj * nielsenRight n i k hik = nielsenRight n i j hij ∧
        nielsenRight n i j hij ∈ commutator (MulAut (FreeGroup (Fin n))) ∧
        nielsenLeft n i j hij ∈ commutator (MulAut (FreeGroup (Fin n))))) := by
  sorry

end OMA.S_mo_193721
