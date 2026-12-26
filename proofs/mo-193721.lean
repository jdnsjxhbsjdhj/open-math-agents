import OMAStatements.S_mo_193721

namespace OMA.P_mo_193721

open OMA.S_mo_193721
open scoped commutatorElement

/-! ### Auxiliary `seqMap` Lemmas -/

lemma seqMap_refl {G : ℕ → Type} [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1)) (m : ℕ) :
    seqMap f (le_refl m) = MonoidHom.id (G m) := by
  unfold seqMap
  simp

lemma seqMap_succ {G : ℕ → Type} [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1))
    {m n : ℕ} (h : m ≤ n) :
    seqMap f (Nat.le_succ_of_le h) = (f n).comp (seqMap f h) := by
  have hne : m ≠ n + 1 := by omega
  conv_lhs => unfold seqMap
  simp [hne]

lemma seqMap_comp {G : ℕ → Type} [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1))
    {m n k : ℕ} (h1 : m ≤ n) (h2 : n ≤ k) :
    (seqMap f h2).comp (seqMap f h1) = seqMap f (le_trans h1 h2) := by
  induction k with
  | zero =>
    have hn : n = 0 := Nat.le_zero.mp h2
    subst hn
    have hm : m = 0 := Nat.le_zero.mp h1
    subst hm
    simp [seqMap_refl]
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk
      rw [seqMap_refl, MonoidHom.id_comp]
    · have hle : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h2 hnk)
      rw [seqMap_succ f hle, MonoidHom.comp_assoc, ih hle, ← seqMap_succ f (le_trans h1 hle)]

lemma presentedGroup_hom_ext {α : Type*} {rels : Set (FreeGroup α)} {H : Type*} [Group H]
    {g₁ g₂ : PresentedGroup rels →* H}
    (h : ∀ i : α, g₁ (PresentedGroup.of i) = g₂ (PresentedGroup.of i)) : g₁ = g₂ := by
  ext i
  exact h i

lemma ab_lift_of {G A : Type*} [Group G] [CommGroup A] (f : G →* A) (x : G) :
    Abelianization.lift f (Abelianization.of x) = f x := rfl

lemma ab_of_surjective {G : Type*} [Group G] :
    Function.Surjective (Abelianization.of : G →* Abelianization G) :=
  QuotientGroup.mk_surjective

/-! ### Part 1: Eckmann–Hilton Theorem & Sequential Colimit H₁-Stabilization -/

lemma eckmann_hilton (M : Type) (e : M) (op₁ op₂ : M → M → M)
    (hl₁ : ∀ x, op₁ e x = x) (hr₁ : ∀ x, op₁ x e = x)
    (hl₂ : ∀ x, op₂ e x = x) (hr₂ : ∀ x, op₂ x e = x)
    (hint : ∀ a b c d, op₂ (op₁ a b) (op₁ c d) = op₁ (op₂ a c) (op₂ b d)) :
    (op₁ = op₂) ∧ (∀ a b, op₁ a b = op₁ b a) ∧ (∀ a b c, op₁ (op₁ a b) c = op₁ a (op₁ b c)) := by
  have heq : ∀ a b, op₁ a b = op₂ a b := fun a b => by
    calc op₁ a b = op₁ (op₂ a e) (op₂ e b) := by rw [hr₂, hl₂]
      _ = op₂ (op₁ a e) (op₁ e b) := (hint a e e b).symm
      _ = op₂ a b := by rw [hr₁, hl₁]
  have hop : op₁ = op₂ := by funext a b; exact heq a b
  have hcomm : ∀ a b, op₁ a b = op₁ b a := fun a b => by
    calc op₁ a b = op₂ (op₁ e a) (op₁ b e) := by rw [hl₁, hr₁, ← heq]
      _ = op₁ (op₂ e b) (op₂ a e) := hint e a b e
      _ = op₁ b a := by rw [hl₂, hr₂]
  have hassoc : ∀ a b c, op₁ (op₁ a b) c = op₁ a (op₁ b c) := fun a b c => by
    calc op₁ (op₁ a b) c = op₂ (op₁ a b) (op₁ e c) := by rw [← heq, hl₁]
      _ = op₁ (op₂ a e) (op₂ b c) := hint a b e c
      _ = op₁ a (op₁ b c) := by rw [hr₂, ← heq]
  exact ⟨hop, hcomm, hassoc⟩

/-- Universal property of `SeqColim G f`: lift a compatible cocone `φ : ∀ n, G n →* H`. -/
def seqColimLift {G : ℕ → Type} [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1))
    {H : Type*} [Group H] (φ : ∀ n, G n →* H)
    (hcompat : ∀ n, (φ (n + 1)).comp (f n) = φ n) :
    SeqColim G f →* H where
  toFun := Quotient.lift (fun x => φ x.1 x.2) (by
    have hcomp_all : ∀ {m k : ℕ} (h : m ≤ k) (x : G m), φ k (seqMap f h x) = φ m x := by
      intro m k h x
      induction k with
      | zero =>
        have hm : m = 0 := Nat.le_zero.mp h
        subst hm; simp [seqMap_refl]
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; simp [seqMap_refl]
        · have hle : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h hmk)
          rw [seqMap_succ f hle]
          change ((φ (k + 1)).comp (f k)) (seqMap f hle x) = φ m x
          rw [hcompat k, ih hle]
    rintro x y ⟨k, hx, hy, hxy⟩
    rw [← hcomp_all hx x.2, hxy, hcomp_all hy y.2])
  map_one' := map_one (φ 0)
  map_mul' a b := by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    have hcomp_all : ∀ {m k : ℕ} (h : m ≤ k) (z : G m), φ k (seqMap f h z) = φ m z := by
      intro m k h z
      induction k with
      | zero =>
        have hm : m = 0 := Nat.le_zero.mp h
        subst hm; simp [seqMap_refl]
      | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; simp [seqMap_refl]
        · have hle : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h hmk)
          rw [seqMap_succ f hle]
          change ((φ (k + 1)).comp (f k)) (seqMap f hle z) = φ m z
          rw [hcompat k, ih hle]
    change φ (max x.1 y.1) (seqMap f (le_max_left x.1 y.1) x.2 *
        seqMap f (le_max_right x.1 y.1) y.2) = φ x.1 x.2 * φ y.1 y.2
    rw [map_mul, hcomp_all (le_max_left x.1 y.1) x.2, hcomp_all (le_max_right x.1 y.1) y.2]

lemma seqColimIn_comp_f {G : ℕ → Type} [∀ n, Group (G n)] (f : ∀ n, G n →* G (n + 1)) (n : ℕ) :
    (seqColimIn G f (n + 1)).comp (f n) = seqColimIn G f n := by
  ext x
  apply Quotient.sound
  refine ⟨n + 1, le_rfl, Nat.le_succ n, ?_⟩
  rw [seqMap_refl, seqMap_succ f (le_refl n), seqMap_refl]
  rfl

lemma seqColim_abelianization_stab (G : ℕ → Type) [∀ n, Group (G n)]
    (f : ∀ n, G n →* G (n + 1)) (N : ℕ)
    (hstab : ∀ n ≥ N, Function.Bijective (Abelianization.map (f n))) :
    Nonempty (Abelianization (G N) ≃* Abelianization (SeqColim G f)) := by
  -- For all `n ≥ N`, `Abelianization.map (seqMap f h)` is bijective.
  have hbij : ∀ {n : ℕ} (h : N ≤ n), Function.Bijective (Abelianization.map (seqMap f h)) := by
    intro n h
    induction n with
    | zero =>
      have hN : N = 0 := Nat.le_zero.mp h
      subst hN
      rw [seqMap_refl]
      have hid : Abelianization.map (MonoidHom.id (G 0)) = MonoidHom.id (Abelianization (G 0)) := by
        apply Abelianization.hom_ext
        ext x
        simp
      rw [hid]
      exact Function.bijective_id
    | succ n ih =>
      by_cases hNn : N = n + 1
      · subst hNn
        rw [seqMap_refl]
        have hid : Abelianization.map (MonoidHom.id (G (n + 1))) =
            MonoidHom.id (Abelianization (G (n + 1))) := by
          apply Abelianization.hom_ext
          ext x
          simp
        rw [hid]
        exact Function.bijective_id
      · have hle : N ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h hNn)
        rw [seqMap_succ f hle]
        have hcomp : Abelianization.map ((f n).comp (seqMap f hle)) =
            (Abelianization.map (f n)).comp (Abelianization.map (seqMap f hle)) := by
          apply Abelianization.hom_ext
          ext x
          simp
        rw [hcomp]
        exact (hstab n hle).comp (ih hle)
  -- Build a compatible cocone `φ : ∀ n, G n →* Abelianization (G N)`.
  let φ : ∀ n : ℕ, G n →* Abelianization (G N) := fun n =>
    if h : n ≤ N then
      (Abelianization.map (seqMap f h)).comp Abelianization.of
    else
      have hge : N ≤ n := le_of_not_ge h
      ((MulEquiv.ofBijective _ (hbij hge)).symm.toMonoidHom).comp Abelianization.of
  have hcompat : ∀ n : ℕ, (φ (n + 1)).comp (f n) = φ n := by
    intro n
    ext x
    by_cases h1 : n + 1 ≤ N
    · have h0 : n ≤ N := Nat.le_of_succ_le h1
      simp only [φ, dif_pos h1, dif_pos h0, MonoidHom.comp_apply, Abelianization.map_of]
      have hstep : seqMap f h1 (f n x) = seqMap f h0 x := by
        have hc := seqMap_comp f (Nat.le_succ n) h1
        have hsn : seqMap f (Nat.le_succ n) = f n := by
          rw [seqMap_succ f (le_refl n), seqMap_refl, MonoidHom.comp_id]
        rw [hsn] at hc
        exact congrFun (congrArg DFunLike.coe hc) x
      rw [hstep]
    · have hge1 : N ≤ n + 1 := le_of_not_ge h1
      by_cases h0 : n ≤ N
      · have hnN : n = N := le_antisymm h0 (by omega)
        subst hnN
        simp only [φ, dif_neg h1, dif_pos h0, MonoidHom.comp_apply, Abelianization.map_of,
          MulEquiv.coe_toMonoidHom]
        apply (MulEquiv.ofBijective _ (hbij hge1)).injective
        rw [MulEquiv.apply_symm_apply]
        symm
        change Abelianization.map (seqMap f hge1) (Abelianization.of (seqMap f (le_refl n) x)) =
          Abelianization.of (f n x)
        rw [seqMap_refl, MonoidHom.id_apply, Abelianization.map_of,
            seqMap_succ f (le_refl n), seqMap_refl, MonoidHom.comp_id]
      · have hge0 : N ≤ n := le_of_not_ge h0
        simp only [φ, dif_neg h1, dif_neg h0, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        apply (MulEquiv.ofBijective _ (hbij hge1)).injective
        rw [MulEquiv.apply_symm_apply]
        symm
        change Abelianization.map (seqMap f hge1)
            ((MulEquiv.ofBijective _ (hbij hge0)).symm (Abelianization.of x)) =
          Abelianization.of (f n x)
        have hcomp : Abelianization.map (seqMap f hge1) =
            (Abelianization.map (f n)).comp (Abelianization.map (seqMap f hge0)) := by
          rw [seqMap_succ f hge0]
          apply Abelianization.hom_ext; ext z; simp
        rw [hcomp, MonoidHom.comp_apply]
        have hcancel : Abelianization.map (seqMap f hge0)
            ((MulEquiv.ofBijective _ (hbij hge0)).symm (Abelianization.of x)) =
            Abelianization.of x :=
          (MulEquiv.ofBijective _ (hbij hge0)).apply_symm_apply (Abelianization.of x)
        rw [hcancel, Abelianization.map_of]
  let fwd : Abelianization (G N) →* Abelianization (SeqColim G f) :=
    Abelianization.map (seqColimIn G f N)
  let bwd : Abelianization (SeqColim G f) →* Abelianization (G N) :=
    Abelianization.lift (seqColimLift f φ hcompat)
  have hleft : bwd.comp fwd = MonoidHom.id _ := by
    apply Abelianization.hom_ext
    ext x
    simp only [bwd, fwd, MonoidHom.comp_apply, MonoidHom.id_apply, Abelianization.map_of, ab_lift_of]
    change φ N x = Abelianization.of x
    simp [φ, seqMap_refl]
  have hright : fwd.comp bwd = MonoidHom.id _ := by
    apply Abelianization.hom_ext
    ext q
    refine Quotient.inductionOn q fun ⟨n, x⟩ => ?_
    simp only [fwd, bwd, MonoidHom.comp_apply, MonoidHom.id_apply, ab_lift_of]
    change Abelianization.map (seqColimIn G f N) (φ n x) =
      Abelianization.of (seqColimIn G f n x)
    have hin_map : ∀ {m k : ℕ} (h : m ≤ k) (z : G m),
        seqColimIn G f k (seqMap f h z) = seqColimIn G f m z := by
      intro m k h z
      apply Quotient.sound
      exact ⟨k, le_rfl, h, by rw [seqMap_refl]; rfl⟩
    by_cases h : n ≤ N
    · simp only [φ, dif_pos h, MonoidHom.comp_apply, Abelianization.map_of]
      rw [hin_map h x]
    · have hge : N ≤ n := le_of_not_ge h
      simp only [φ, dif_neg h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      let u : Abelianization (G N) := (MulEquiv.ofBijective _ (hbij hge)).symm (Abelianization.of x)
      have hu : Abelianization.map (seqMap f hge) u = Abelianization.of x :=
        (MulEquiv.ofBijective _ (hbij hge)).apply_symm_apply (Abelianization.of x)
      have hcomm_in : Abelianization.map (seqColimIn G f N) =
          (Abelianization.map (seqColimIn G f n)).comp (Abelianization.map (seqMap f hge)) := by
        apply Abelianization.hom_ext
        ext z
        simp [hin_map hge z]
      rw [hcomm_in, MonoidHom.comp_apply, hu, Abelianization.map_of]
  exact ⟨{ toFun := fwd
           invFun := bwd
           left_inv := fun x => congrFun (congrArg DFunLike.coe hleft) x
           right_inv := fun y => congrFun (congrArg DFunLike.coe hright) y
           map_mul' := map_mul fwd }⟩

/-! ### Part 2: Artin Braid Groups `B_n` and Symmetric Groups `Σ_n` -/

/-- Exponent-sum homomorphism `B_n →* Multiplicative ℤ`. -/
def braidExpSum (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) (by
    rintro r (⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩) <;> simp [map_mul, map_inv])

lemma braidExpSum_lift_bijective (m : ℕ) (hm : 2 ≤ m) :
    Function.Bijective (Abelianization.lift (braidExpSum m)) := by
  let σ : Fin (m - 1) → BraidGroup m := PresentedGroup.of (rels := braidRels m)
  let σ₀ : Fin (m - 1) := ⟨0, by omega⟩
  let bwd' : Multiplicative ℤ →* Abelianization (BraidGroup m) :=
    { toFun := fun k => (Abelianization.of (σ σ₀)) ^ (Multiplicative.toAdd k)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add] }
  have hstep : ∀ (i j : Fin (m - 1)), (i : ℕ) + 1 = (j : ℕ) →
      Abelianization.of (σ i) = Abelianization.of (σ j) := by
    intro i j hij
    have hmem : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ braidRels m :=
      Or.inr ⟨i, j, hij, rfl⟩
    have hrel : σ i * σ j * σ i * (σ j * σ i * σ j)⁻¹ = 1 := by
      have h1 : PresentedGroup.mk (rels := braidRels m)
          (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
            (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
      simpa [σ, PresentedGroup.of, map_mul, map_inv] using h1
    have hbraid : σ i * σ j * σ i = σ j * σ i * σ j := mul_inv_eq_one.mp hrel
    have hab := congrArg Abelianization.of hbraid
    simp only [map_mul] at hab
    have hmul : Abelianization.of (σ i) * (Abelianization.of (σ i) * Abelianization.of (σ j)) =
        Abelianization.of (σ j) * (Abelianization.of (σ i) * Abelianization.of (σ j)) := by
      calc Abelianization.of (σ i) * (Abelianization.of (σ i) * Abelianization.of (σ j))
          = Abelianization.of (σ i) * (Abelianization.of (σ j) * Abelianization.of (σ i)) := by
              rw [mul_comm (Abelianization.of (σ i)) (Abelianization.of (σ j))]
        _ = Abelianization.of (σ i) * Abelianization.of (σ j) * Abelianization.of (σ i) := by
              rw [← mul_assoc]
        _ = Abelianization.of (σ j) * Abelianization.of (σ i) * Abelianization.of (σ j) := hab
        _ = Abelianization.of (σ j) * (Abelianization.of (σ i) * Abelianization.of (σ j)) := by
              rw [mul_assoc]
    exact mul_right_cancel hmul
  have hall_eq : ∀ i : Fin (m - 1), Abelianization.of (σ i) = Abelianization.of (σ σ₀) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < m - 1 := by omega
      exact (hstep ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl).symm.trans (ih hk')
  refine ⟨Function.LeftInverse.injective (g := bwd') fun y => ?_,
          Function.RightInverse.surjective (g := bwd') fun k => ?_⟩
  · have hleft : bwd'.comp (Abelianization.lift (braidExpSum m)) = MonoidHom.id _ := by
      apply Abelianization.hom_ext
      apply presentedGroup_hom_ext
      intro i
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, bwd', ab_lift_of,
        MonoidHom.coe_mk, OneHom.coe_mk]
      have hexp : braidExpSum m (σ i) = Multiplicative.ofAdd (1 : ℤ) := by
        simp [braidExpSum, σ]
      change (Abelianization.of (σ σ₀)) ^ (Multiplicative.toAdd (braidExpSum m (σ i))) =
        Abelianization.of (σ i)
      rw [hexp]
      simp only [toAdd_ofAdd, zpow_one]
      exact (hall_eq i).symm
    exact congrFun (congrArg DFunLike.coe hleft) y
  · simp only [bwd', MonoidHom.coe_mk, OneHom.coe_mk, map_zpow, ab_lift_of]
    have hexp : braidExpSum m (σ σ₀) = Multiplicative.ofAdd (1 : ℤ) := by
      simp [braidExpSum, σ]
    rw [hexp]
    change (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd k) = k
    rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, ofAdd_toAdd]

lemma braidGroup_abelianization_equiv (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (Abelianization (BraidGroup n) ≃* Multiplicative ℤ) :=
  ⟨MulEquiv.ofBijective _ (braidExpSum_lift_bijective n hn)⟩

lemma braidStab_abelianization_bijective (n : ℕ) (hn : 2 ≤ n) :
    Function.Bijective (Abelianization.map (braidStab n)) := by
  have hexp_compat : (braidExpSum (n + 1)).comp (braidStab n) = braidExpSum n := by
    apply presentedGroup_hom_ext
    intro i
    simp [braidExpSum, braidStab]
  have hfwd_eq : (Abelianization.lift (braidExpSum (n + 1))).comp (Abelianization.map (braidStab n)) =
      Abelianization.lift (braidExpSum n) := by
    apply Abelianization.hom_ext
    apply MonoidHom.ext
    intro x
    simp only [MonoidHom.comp_apply, Abelianization.map_of, ab_lift_of]
    exact congrFun (congrArg DFunLike.coe hexp_compat) x
  have h1 := braidExpSum_lift_bijective n hn
  have h2 := braidExpSum_lift_bijective (n + 1) (by omega)
  have hcomp_eq : (Abelianization.lift (braidExpSum (n + 1))) ∘ (Abelianization.map (braidStab n)) =
      Abelianization.lift (braidExpSum n) := congrArg DFunLike.coe hfwd_eq
  constructor
  · intro x y hxy
    have h' := congrArg (Abelianization.lift (braidExpSum (n + 1))) hxy
    exact h1.1 (by simpa only [← hcomp_eq, Function.comp_apply] using h')
  · intro y
    obtain ⟨x, hx⟩ := h1.2 (Abelianization.lift (braidExpSum (n + 1)) y)
    refine ⟨x, h2.1 ?_⟩
    have : (Abelianization.lift (braidExpSum (n + 1))) (Abelianization.map (braidStab n) x) =
        Abelianization.lift (braidExpSum n) x := congrFun hcomp_eq x
    rw [this, hx]

lemma braidColim_abelianization :
    Nonempty (Abelianization (SeqColim BraidGroup braidStab) ≃* Multiplicative ℤ) := by
  obtain ⟨e1⟩ := seqColim_abelianization_stab BraidGroup braidStab 2 braidStab_abelianization_bijective
  obtain ⟨e2⟩ := braidGroup_abelianization_equiv 2 le_rfl
  exact ⟨e1.symm.trans e2⟩

lemma exists_swap_list (n : ℕ) (σ : SymGroup n) :
    ∃ l : List (SymGroup n), (∀ t ∈ l, t.IsSwap) ∧ l.prod = σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨[], by simp, rfl⟩
  | swap_mul σ a b hab ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Equiv.swap a b :: l, fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨a, b, hab, rfl⟩
      · exact hl t ht', rfl⟩

lemma commutator_symGroup_eq_alternating (n : ℕ) (hn : 2 ≤ n) :
    commutator (SymGroup n) = alternatingGroup (Fin n) := by
  apply le_antisymm
  · rw [commutator_eq_closure]
    rw [Subgroup.closure_le]
    rintro _ ⟨g, h, rfl⟩
    change ⁅g, h⁆ ∈ alternatingGroup (Fin n)
    rw [Equiv.Perm.mem_alternatingGroup, commutatorElement_def, map_mul, map_mul, map_mul,
        map_inv, map_inv]
    rw [mul_comm (Equiv.Perm.sign g) (Equiv.Perm.sign h)]
    group
  · -- Every element of `alternatingGroup (Fin n)` is a product of 3-cycles, and every 3-cycle is a commutator.
    have h3 : ∀ (a b c : Fin n), a ≠ b → b ≠ c → a ≠ c →
        Equiv.swap a b * Equiv.swap b c ∈ commutator (SymGroup n) := by
      intro a b c hab hbc hac
      have hcomm : Equiv.swap a b * Equiv.swap b c =
          ⁅Equiv.swap a c, Equiv.swap b c⁆ := by
        rw [commutatorElement_def]
        ext x
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_swap,
          Equiv.swap_apply_def]
        split_ifs <;> simp_all
      rw [hcomm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    -- Any product of two transpositions `swap a b * swap c d` is in `commutator (SymGroup n)`.
    have h2swap : ∀ (a b c d : Fin n), a ≠ b → c ≠ d →
        Equiv.swap a b * Equiv.swap c d ∈ commutator (SymGroup n) := by
      intro a b c d hab hcd
      by_cases hac : a = c
      · subst hac
        by_cases hbd : b = d
        · subst hbd; simp
        · rw [Equiv.swap_comm a b]
          exact h3 b a d hab.symm hcd hbd
      · by_cases had : a = d
        · subst had
          by_cases hbc : b = c
          · subst hbc; rw [Equiv.swap_comm a b]; simp
          · rw [Equiv.swap_comm a b, Equiv.swap_comm c a]
            exact h3 b a c hab.symm hcd.symm hbc
        · by_cases hbc : b = c
          · subst hbc
            exact h3 a b d hab hcd had
          · by_cases hbd : b = d
            · subst hbd
              rw [Equiv.swap_comm c b]
              exact h3 a b c hab hcd.symm hac
            · have hdecomp : Equiv.swap a b * Equiv.swap c d =
                  (Equiv.swap a b * Equiv.swap b c) * (Equiv.swap b c * Equiv.swap c d) := by
                rw [mul_assoc, ← mul_assoc (Equiv.swap b c), Equiv.swap_mul_self, one_mul]
              rw [hdecomp]
              exact mul_mem (h3 a b c hab hbc hac) (h3 b c d hbc hcd hbd)
    -- Every permutation in `alternatingGroup (Fin n)` is a product of an even number of transpositions!
    intro σ hσ
    rw [Equiv.Perm.mem_alternatingGroup] at hσ
    obtain ⟨l, hl_trans, rfl⟩ := exists_swap_list n σ
    -- Prove by strong induction on `l.length` that any list of transpositions with `sign = 1`
    -- has product in `commutator (SymGroup n)`.
    induction hlen : l.length using Nat.strong_induction_on generalizing l with
    | h k ih =>
      match l with
      | [] => simp
      | [t] =>
        have ht : t.IsSwap := hl_trans t (by simp)
        have hsign : Equiv.Perm.sign t = -1 := ht.sign_eq
        simp [hsign] at hσ
      | t₁ :: t₂ :: rest =>
        have ht₁ : t₁.IsSwap := hl_trans t₁ (by simp)
        have ht₂ : t₂.IsSwap := hl_trans t₂ (by simp)
        obtain ⟨a, b, hab, rfl⟩ := ht₁
        obtain ⟨c, d, hcd, rfl⟩ := ht₂
        have hrest_trans : ∀ t ∈ rest, t.IsSwap := fun t ht => hl_trans t (by simp [ht])
        have hrest_sign : Equiv.Perm.sign rest.prod = 1 := by
          simp only [List.prod_cons, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd] at hσ
          simpa using hσ
        have hrest_mem : rest.prod ∈ commutator (SymGroup n) :=
          ih rest.length (by simp [← hlen]) rest hrest_trans hrest_sign rfl
        have hprod : (Equiv.swap a b :: Equiv.swap c d :: rest).prod =
            (Equiv.swap a b * Equiv.swap c d) * rest.prod := by
          simp [mul_assoc]
        rw [hprod]
        exact mul_mem (h2swap a b c d hab hcd) hrest_mem

lemma symGroup_abelianization_equiv (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (Abelianization (SymGroup n) ≃* ℤˣ) := by
  let f : Abelianization (SymGroup n) →* ℤˣ := Abelianization.lift Equiv.Perm.sign
  have hsurj : Function.Surjective f := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one f⟩
    · let s : SymGroup n := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      refine ⟨Abelianization.of s, ?_⟩
      dsimp only [f]
      rw [ab_lift_of]
      exact Equiv.Perm.sign_swap (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp)
  have hinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    obtain ⟨σ, rfl⟩ := ab_of_surjective x
    rw [Subgroup.mem_bot]
    dsimp only [f] at hx
    rw [ab_lift_of] at hx
    have hmem : σ ∈ alternatingGroup (Fin n) := Equiv.Perm.mem_alternatingGroup.mpr hx
    rw [← commutator_symGroup_eq_alternating n hn] at hmem
    exact (QuotientGroup.eq_one_iff σ).mpr hmem
  exact ⟨MulEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

lemma symStab_sign (n : ℕ) (σ : SymGroup n) :
    Equiv.Perm.sign (symStab n σ) = Equiv.Perm.sign σ := by
  -- Both `sign ∘ symStab` and `sign` agree on every transposition `swap a b`!
  obtain ⟨l, hl, rfl⟩ := exists_swap_list n σ
  induction l with
  | nil => simp
  | cons t ts ih =>
    have ht : t.IsSwap := hl t (by simp)
    obtain ⟨a, b, hab, rfl⟩ := ht
    have hts : ∀ x ∈ ts, x.IsSwap := fun x hx => hl x (by simp [hx])
    have hstab_swap : symStab n (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
      ext ⟨i, hi⟩
      by_cases hin : i < n
      · simp only [symStab, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, dif_pos hin]
        by_cases hia : (⟨i, hin⟩ : Fin n) = a
        · subst hia; simp [Fin.castSucc_inj]
        · by_cases hib : (⟨i, hin⟩ : Fin n) = b
          · subst hib; simp [Fin.castSucc_inj, hab.symm]
          · have h1 : (⟨i, hi⟩ : Fin (n + 1)) ≠ a.castSucc := fun h => hia (by ext; simpa using congrArg Fin.val h)
            have h2 : (⟨i, hi⟩ : Fin (n + 1)) ≠ b.castSucc := fun h => hib (by ext; simpa using congrArg Fin.val h)
            simp [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · simp only [symStab, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, dif_neg hin]
        have h1 : (⟨i, hi⟩ : Fin (n + 1)) ≠ a.castSucc := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        have h2 : (⟨i, hi⟩ : Fin (n + 1)) ≠ b.castSucc := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hne : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_inj.mp h)
    simp only [List.prod_cons, map_mul, hstab_swap, Equiv.Perm.sign_swap hab,
      Equiv.Perm.sign_swap hne, ih hts]

lemma symStab_abelianization_bijective (n : ℕ) (hn : 2 ≤ n) :
    Function.Bijective (Abelianization.map (symStab n)) := by
  have hbij_sign : ∀ m : ℕ, 2 ≤ m →
      Function.Bijective (Abelianization.lift (Equiv.Perm.sign : SymGroup m →* ℤˣ)) := by
    intro m hm
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      rw [MonoidHom.mem_ker] at hx
      obtain ⟨σ, rfl⟩ := ab_of_surjective x
      rw [Subgroup.mem_bot]
      rw [ab_lift_of] at hx
      have hmem : σ ∈ alternatingGroup (Fin m) := Equiv.Perm.mem_alternatingGroup.mpr hx
      rw [← commutator_symGroup_eq_alternating m hm] at hmem
      exact (QuotientGroup.eq_one_iff σ).mpr hmem
    · intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one _⟩
      · refine ⟨Abelianization.of (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩), ?_⟩
        rw [ab_lift_of]
        exact Equiv.Perm.sign_swap (show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ by simp)
  have h1 := hbij_sign n hn
  have h2 := hbij_sign (n + 1) (by omega)
  have hcompat : (Abelianization.lift (Equiv.Perm.sign : SymGroup (n + 1) →* ℤˣ)).comp
      (Abelianization.map (symStab n)) =
      Abelianization.lift (Equiv.Perm.sign : SymGroup n →* ℤˣ) := by
    apply Abelianization.hom_ext
    ext σ
    simp [symStab_sign]
  have hcomp_eq : (Abelianization.lift (Equiv.Perm.sign : SymGroup (n + 1) →* ℤˣ)) ∘
      (Abelianization.map (symStab n)) =
      Abelianization.lift (Equiv.Perm.sign : SymGroup n →* ℤˣ) :=
    congrArg DFunLike.coe hcompat
  constructor
  · intro x y hxy
    have h' := congrArg (Abelianization.lift (Equiv.Perm.sign : SymGroup (n + 1) →* ℤˣ)) hxy
    exact h1.1 (by simpa only [← hcomp_eq, Function.comp_apply] using h')
  · intro y
    obtain ⟨x, hx⟩ := h1.2 (Abelianization.lift (Equiv.Perm.sign : SymGroup (n + 1) →* ℤˣ) y)
    refine ⟨x, h2.1 ?_⟩
    have : (Abelianization.lift (Equiv.Perm.sign : SymGroup (n + 1) →* ℤˣ))
        (Abelianization.map (symStab n) x) =
        Abelianization.lift (Equiv.Perm.sign : SymGroup n →* ℤˣ) x := congrFun hcomp_eq x
    rw [this, hx]

lemma symColim_abelianization :
    Nonempty (Abelianization (SeqColim SymGroup symStab) ≃* ℤˣ) := by
  obtain ⟨e1⟩ := seqColim_abelianization_stab SymGroup symStab 2 symStab_abelianization_bijective
  obtain ⟨e2⟩ := symGroup_abelianization_equiv 2 le_rfl
  exact ⟨e1.symm.trans e2⟩

lemma braid_sym_colim_not_equiv :
    IsEmpty (Abelianization (SeqColim BraidGroup braidStab) ≃*
             Abelianization (SeqColim SymGroup symStab)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨eB⟩ := braidColim_abelianization
  obtain ⟨eS⟩ := symColim_abelianization
  let eqv : Multiplicative ℤ ≃ ℤˣ := (eB.symm.trans (e.trans eS)).toEquiv
  have hinf : Infinite ℤˣ := Equiv.infinite_iff eqv |>.mp inferInstance
  exact not_finite ℤˣ

/-! ### Part 3: `Aut(F_n)` Determinant Surjection & Nielsen Commutator Identities -/

lemma autFreeMatrix_mulVec (n : ℕ) (φ : MulAut (FreeGroup (Fin n))) (w : FreeGroup (Fin n)) :
    Multiplicative.toAdd (freeToAb n (φ w)) =
      (autFreeMatrix n φ).mulVec (Multiplicative.toAdd (freeToAb n w)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [map_one]
  | of j =>
    ext i
    simp [freeToAb, autFreeMatrix, Matrix.mulVec, dotProduct, Pi.single_apply]
  | inv_of j =>
    ext i
    simp [freeToAb, autFreeMatrix, Matrix.mulVec, dotProduct, Pi.single_apply]
  | mul x y ihx ihy =>
    rw [map_mul φ, map_mul (freeToAb n), map_mul (freeToAb n), toAdd_mul, toAdd_mul, ihx, ihy,
        Matrix.mulVec_add]

lemma autFreeMatrix_mul (n : ℕ) (φ ψ : MulAut (FreeGroup (Fin n))) :
    autFreeMatrix n (φ * ψ) = autFreeMatrix n φ * autFreeMatrix n ψ := by
  ext i j
  change Multiplicative.toAdd (freeToAb n (φ (ψ (FreeGroup.of j)))) i =
    (autFreeMatrix n φ * autFreeMatrix n ψ) i j
  rw [autFreeMatrix_mulVec n φ (ψ (FreeGroup.of j))]
  simp [autFreeMatrix, Matrix.mulVec, Matrix.mul_apply, dotProduct]

lemma autFreeMatrix_one (n : ℕ) : autFreeMatrix n 1 = 1 := by
  ext i j
  simp [autFreeMatrix, freeToAb, Pi.single_apply, Matrix.one_apply, eq_comm]

lemma autFreeDet_exists_surjective (n : ℕ) (hn : 1 ≤ n) :
    ∃ detHom : MulAut (FreeGroup (Fin n)) →* ℤˣ,
      (∀ φ, (detHom φ : ℤ) = (autFreeMatrix n φ).det) ∧
      Function.Surjective detHom := by
  have hunit : ∀ φ : MulAut (FreeGroup (Fin n)), IsUnit (autFreeMatrix n φ).det := fun φ => by
    refine isUnit_iff_exists_inv.mpr ⟨(autFreeMatrix n φ⁻¹).det, ?_⟩
    rw [← Matrix.det_mul, ← autFreeMatrix_mul, mul_inv_cancel, autFreeMatrix_one, Matrix.det_one]
  let detHom : MulAut (FreeGroup (Fin n)) →* ℤˣ :=
    { toFun := fun φ => (hunit φ).unit
      map_one' := by
        apply Units.ext
        change (autFreeMatrix n 1).det = 1
        rw [autFreeMatrix_one, Matrix.det_one]
      map_mul' := fun φ ψ => by
        apply Units.ext
        change (autFreeMatrix n (φ * ψ)).det = (autFreeMatrix n φ).det * (autFreeMatrix n ψ).det
        rw [autFreeMatrix_mul, Matrix.det_mul] }
  refine ⟨detHom, fun φ => rfl, fun u => ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one detHom⟩
  · -- Flip the 0-th generator `x_0 ↦ x_0⁻¹`, fixing all other generators.
    let i₀ : Fin n := ⟨0, by omega⟩
    let flipHom : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
      FreeGroup.lift fun k => if k = i₀ then (FreeGroup.of i₀)⁻¹ else FreeGroup.of k
    have hflip_inv : flipHom.comp flipHom = MonoidHom.id _ := by
      apply FreeGroup.ext_hom; intro k
      by_cases hk : k = i₀
      · subst hk; simp [flipHom]
      · simp [flipHom, hk]
    let flip : MulAut (FreeGroup (Fin n)) :=
      { toFun := flipHom
        invFun := flipHom
        left_inv := fun w => congrFun (congrArg DFunLike.coe hflip_inv) w
        right_inv := fun w => congrFun (congrArg DFunLike.coe hflip_inv) w
        map_mul' := map_mul flipHom }
    refine ⟨flip, ?_⟩
    apply Units.ext
    change (autFreeMatrix n flip).det = -1
    have hdiag : autFreeMatrix n flip = Matrix.diagonal (fun k : Fin n => if k = i₀ then (-1 : ℤ) else 1) := by
      ext i j
      by_cases hj : j = i₀
      · subst hj
        by_cases hi : i = i₀
        · subst hi; simp [autFreeMatrix, flip, flipHom, freeToAb]
        · simp [autFreeMatrix, flip, flipHom, freeToAb, Pi.single_apply, hi]
      · by_cases hij : i = j
        · subst hij; simp [autFreeMatrix, flip, flipHom, freeToAb, hj]
        · simp [autFreeMatrix, flip, flipHom, freeToAb, hj, hij, Pi.single_apply]
    rw [hdiag, Matrix.det_diagonal]
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ i₀)).elim

lemma nielsen_commutator_identities (n : ℕ) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    (nielsenRight n k j hkj)⁻¹ * (nielsenRight n i k hik)⁻¹ *
      nielsenRight n k j hkj * nielsenRight n i k hik = nielsenRight n i j hij ∧
    nielsenRight n i j hij ∈ commutator (MulAut (FreeGroup (Fin n))) ∧
    nielsenLeft n i j hij ∈ commutator (MulAut (FreeGroup (Fin n))) := by
  have hcomm_eq : (nielsenRight n k j hkj)⁻¹ * (nielsenRight n i k hik)⁻¹ *
      nielsenRight n k j hkj * nielsenRight n i k hik = nielsenRight n i j hij := by
    apply MulEquiv.ext
    intro w
    change ((nielsenRight n k j hkj)⁻¹ * (nielsenRight n i k hik)⁻¹ *
        nielsenRight n k j hkj * nielsenRight n i k hik).toMonoidHom w =
      (nielsenRight n i j hij).toMonoidHom w
    refine congrFun (congrArg DFunLike.coe ?_) w
    apply FreeGroup.ext_hom
    intro m
    change (nielsenRight n k j hkj).symm ((nielsenRight n i k hik).symm
        (nielsenRight n k j hkj (nielsenRight n i k hik (FreeGroup.of m)))) =
      nielsenRight n i j hij (FreeGroup.of m)
    by_cases hmi : m = i
    · subst hmi
      simp [nielsenRight, hik, hik.symm, hij.symm, hkj.symm]
    · by_cases hmk : m = k
      · subst hmk
        simp [nielsenRight, hik.symm, hij.symm, hkj.symm]
      · simp [nielsenRight, hmi, hmk]
  have hR_mem : nielsenRight n i j hij ∈ commutator (MulAut (FreeGroup (Fin n))) := by
    rw [← hcomm_eq]
    have h1 : (nielsenRight n k j hkj)⁻¹ * (nielsenRight n i k hik)⁻¹ *
        nielsenRight n k j hkj * nielsenRight n i k hik =
        ⁅(nielsenRight n k j hkj)⁻¹, (nielsenRight n i k hik)⁻¹⁆ := by
      simp [commutatorElement_def]
    rw [h1]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hL_mem : nielsenLeft n i j hij ∈ commutator (MulAut (FreeGroup (Fin n))) := by
    let flipIHom : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
      FreeGroup.lift fun m => if m = i then (FreeGroup.of i)⁻¹ else FreeGroup.of m
    have hflipI_inv : flipIHom.comp flipIHom = MonoidHom.id _ := by
      apply FreeGroup.ext_hom; intro m
      by_cases hm : m = i
      · subst hm; simp [flipIHom]
      · simp [flipIHom, hm]
    let flipI : MulAut (FreeGroup (Fin n)) :=
      { toFun := flipIHom
        invFun := flipIHom
        left_inv := fun w => congrFun (congrArg DFunLike.coe hflipI_inv) w
        right_inv := fun w => congrFun (congrArg DFunLike.coe hflipI_inv) w
        map_mul' := map_mul flipIHom }
    have hconj : flipI * (nielsenRight n i j hij)⁻¹ * flipI⁻¹ = nielsenLeft n i j hij := by
      apply MulEquiv.ext
      intro w
      change (flipI * (nielsenRight n i j hij)⁻¹ * flipI⁻¹).toMonoidHom w =
        (nielsenLeft n i j hij).toMonoidHom w
      refine congrFun (congrArg DFunLike.coe ?_) w
      apply FreeGroup.ext_hom
      intro m
      change flipI ((nielsenRight n i j hij).symm (flipI.symm (FreeGroup.of m))) =
        nielsenLeft n i j hij (FreeGroup.of m)
      by_cases hmi : m = i
      · subst hmi
        simp [flipI, flipIHom, nielsenRight, nielsenLeft, hij.symm]
      · simp [flipI, flipIHom, nielsenRight, nielsenLeft, hmi]
    rw [← hconj]
    exact Subgroup.Normal.conj_mem inferInstance _ (inv_mem hR_mem) flipI
  exact ⟨hcomm_eq, hR_mem, hL_mem⟩

end OMA.P_mo_193721

open OMA.S_mo_193721 OMA.P_mo_193721

theorem OMA.solution : type_of% @OMA.S_mo_193721.main :=
  ⟨⟨eckmann_hilton,
    fun G _ f N hstab => seqColim_abelianization_stab G f N hstab⟩,
   ⟨braidGroup_abelianization_equiv,
    braidColim_abelianization,
    fun n hn => ⟨commutator_symGroup_eq_alternating n hn, symGroup_abelianization_equiv n hn⟩,
    symColim_abelianization,
    braid_sym_colim_not_equiv⟩,
   ⟨autFreeDet_exists_surjective,
    nielsen_commutator_identities⟩⟩
