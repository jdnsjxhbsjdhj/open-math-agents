import OMAStatements.S_mo_509693
open OMA.S_mo_509693

open scoped commutatorElement
namespace MO
universe u v w

abbrev M3 (R : Type) [Ring R] := Matrix (Fin 3) (Fin 3) R

/-- elementary unit `1 + r E_ij` -/
def el {R : Type} [Ring R] (i j : Fin 3) (h : i ≠ j) (r : R) : (M3 R)ˣ where
  val := 1 + Matrix.single i j r
  inv := 1 - Matrix.single i j r
  val_inv := by
    simp [mul_sub, add_mul, Matrix.single_mul_single_of_ne, h.symm]
  inv_val := by
    simp [mul_add, sub_mul, Matrix.single_mul_single_of_ne, h.symm]

/-- `K = E_3(J)`, `J = ker ε`. -/
def Kel {R : Type} [Ring R] (ε : R →+* ZMod 2) : Subgroup (M3 R)ˣ :=
  Subgroup.closure {g | ∃ (i j : Fin 3) (h : i ≠ j) (r : R), ε r = 0 ∧ g = el i j h r}

/-- powers of `J = ker ε`. -/
def Jp {R : Type} [Ring R] (ε : R →+* ZMod 2) : ℕ → AddSubgroup R
  | 0 => ⊤
  | (n + 1) => AddSubgroup.closure {x | ∃ a b, ε a = 0 ∧ b ∈ Jp ε n ∧ x = a * b}

structure Level (R : Type) [Ring R] (ε : R →+* ZMod 2) (F : Finset R) where
  ι : Type
  fι : Fintype ι
  dι : DecidableEq ι
  A : Type
  rA : Ring A
  θ : R →+* Matrix ι ι A
  θinj : Function.Injective θ
  L : AddSubgroup A
  Lmul_left : ∀ a, ∀ l ∈ L, a * l ∈ L
  Lmul_right : ∀ a, ∀ l ∈ L, l * a ∈ L
  full : ∀ M : Matrix ι ι A, (∀ u v, M u v ∈ L) → ∃ r, ε r = 0 ∧ θ r = M
  c : ℕ
  deep : ∀ r ∈ Jp ε c, ∀ u v, θ r u v ∈ L
  good : Finset ι
  good_card : 8 ≤ good.card
  good_col : ∀ x ∈ F, ∀ v ∈ good, ∀ u, θ x u v = 0 ∨ θ x u v = 1
  good_row : ∀ x ∈ F, ∀ u ∈ good, ∀ v, θ x u v = 0 ∨ θ x u v = 1
  nonzero : ∀ x ∈ F, x ≠ 0 → ∃ u, ∃ v ∈ good, θ x u v = 1


section shared
open SemidirectProduct
variable {R : Type} [Ring R]

/-- `diag(a,1,1)` -/
def dgu (a : Rˣ) : (M3 R)ˣ where
  val := Matrix.diagonal ![(a : R), 1, 1]
  inv := Matrix.diagonal ![((a⁻¹ : Rˣ) : R), 1, 1]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; fin_cases i <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; fin_cases i <;> simp

/-- entrywise action of the ring automorphism on `GL_3` -/
def phiGL (φ : R ≃+* R) : MulAut (M3 R)ˣ := Units.mapEquiv (φ.mapMatrix (m := Fin 3)).toMulEquiv

def Phi (φ : R ≃+* R) : Multiplicative ℤ →* MulAut (M3 R)ˣ := zpowersHom _ (phiGL φ)

abbrev GG (φ : R ≃+* R) := (M3 R)ˣ ⋊[Phi φ] Multiplicative ℤ

/-- the group `G` -/
def Gt (ε : R →+* ZMod 2) (φ : R ≃+* R) (t : Rˣ) : Subgroup (GG φ) :=
  (Kel ε).map SemidirectProduct.inl ⊔
    Subgroup.closure {SemidirectProduct.inl (dgu t), SemidirectProduct.inr (Multiplicative.ofAdd 1)}

/-- the non-splitting property -/
def Key (ε : R →+* ZMod 2) (φ : R ≃+* R) (t : Rˣ) : Prop :=
  ∀ k ∈ Kel ε, ∀ i : ℤ, ∀ j : ℕ, i ≠ 0 → 0 < j → ∀ V : (M3 R)ˣ,
    (V : M3 R) * ((k * dgu t ^ i : (M3 R)ˣ) : M3 R).map (φ^[j]) = ((k * dgu t ^ i : (M3 R)ˣ) : M3 R) * V → False
end shared


section part1




/-- If `y` normalises a finite subgroup `F` and `y` commutes with `x` modulo `F`, some positive
power of `y` commutes with `x`. -/
lemma exists_pow_commute {G : Type u} [Group G] (x y : G) (F : Subgroup G) [Finite F]
    (hF : ∀ a ∈ F, y * a * y⁻¹ ∈ F) (hxy : x⁻¹ * (y * x * y⁻¹) ∈ F) :
    ∃ b : ℕ, 0 < b ∧ Commute (y ^ b) x := by
  have key : ∀ n : ℕ, x⁻¹ * (y ^ n * x * (y ^ n)⁻¹) ∈ F := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := F.mul_mem hxy (hF _ ih)
      have e : x⁻¹ * (y * x * y⁻¹) * (y * (x⁻¹ * (y ^ n * x * (y ^ n)⁻¹)) * y⁻¹)
          = x⁻¹ * (y ^ (n + 1) * x * (y ^ (n + 1))⁻¹) := by
        rw [pow_succ']; group
      rwa [e] at h
  obtain ⟨m, n, hmn, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨_, key n⟩ : F))
  have he' : y ^ m * x * (y ^ m)⁻¹ = y ^ n * x * (y ^ n)⁻¹ :=
    mul_left_cancel (congrArg Subtype.val he)
  have gen : ∀ m n : ℕ, m < n → y ^ m * x * (y ^ m)⁻¹ = y ^ n * x * (y ^ n)⁻¹ →
      ∃ b : ℕ, 0 < b ∧ Commute (y ^ b) x := by
    intro m n hlt he
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    refine ⟨b + 1, Nat.succ_pos _, ?_⟩
    rw [show m + b + 1 = m + (b + 1) by ring, pow_add] at he
    have h2 : x = y ^ (b + 1) * x * (y ^ (b + 1))⁻¹ := by
      have h3 := congrArg (fun z => (y ^ m)⁻¹ * z * y ^ m) he
      simp only [mul_inv_rev] at h3
      calc x = (y ^ m)⁻¹ * (y ^ m * x * (y ^ m)⁻¹) * y ^ m := by group
        _ = _ := h3
        _ = _ := by group
    have h4 : x * y ^ (b + 1) = y ^ (b + 1) * x := by
      calc x * y ^ (b + 1) = y ^ (b + 1) * x * (y ^ (b + 1))⁻¹ * y ^ (b + 1) := by rw [← h2]
        _ = _ := by group
    exact h4.symm
  rcases lt_or_gt_of_ne hmn with h | h
  · exact gen m n h he'
  · exact gen n m h he'.symm

/-- The abelian subgroup of all `t ^ i * y ^ j`. -/
def pairSub {G : Type u} [Group G] (t y : G) (h : Commute y t) : Subgroup G where
  carrier := {g | ∃ i j : ℤ, g = t ^ i * y ^ j}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
    refine ⟨i + k, j + l, ?_⟩
    have := (h.zpow_zpow j k).eq
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (y ^ j), this]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨i, j, rfl⟩
    refine ⟨-i, -j, ?_⟩
    rw [mul_inv_rev, zpow_neg, zpow_neg, ← zpow_neg, ← zpow_neg]
    exact (h.zpow_zpow (-j) (-i)).eq

lemma pairSub_comm {G : Type u} [Group G] (t y : G) (h : Commute y t) (a b : pairSub t y h) :
    a * b = b * a := by
  obtain ⟨_, i, j, rfl⟩ := a
  obtain ⟨_, k, l, rfl⟩ := b
  apply Subtype.ext
  change t ^ i * y ^ j * (t ^ k * y ^ l) = t ^ k * y ^ l * (t ^ i * y ^ j)
  have c1 : Commute (t ^ i) (t ^ k) := (Commute.refl t).zpow_zpow i k
  have c2 : Commute (t ^ i) (y ^ l) := (h.zpow_zpow l i).symm
  have c3 : Commute (y ^ j) (t ^ k) := h.zpow_zpow j k
  have c4 : Commute (y ^ j) (y ^ l) := (Commute.refl y).zpow_zpow j l
  exact ((c1.mul_right c2).mul_left (c3.mul_right c4)).eq

lemma pairSub_finiteIndex {G : Type u} [Group G] (F : Subgroup G) [F.Normal] [Finite F] (t f : G)
    (b : ℕ) (hb : 0 < b) (h : Commute (f ^ b) t)
    (hcov : ∀ g : G, ∃ i j : ℤ, ∃ k ∈ F, g = k * t ^ i * f ^ j) :
    (pairSub t (f ^ b) h).FiniteIndex := by
  have hs : Function.Surjective (fun p : Fin b × F =>
      (QuotientGroup.mk ((f ^ (p.1 : ℕ))⁻¹ * (p.2 : G)) : G ⧸ pairSub t (f ^ b) h)) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨i, j, k, hk, hg⟩ := hcov g⁻¹
      have hb' : (0 : ℤ) < b := by exact_mod_cast hb
      have hr0 := Int.emod_nonneg j hb'.ne'
      have hr1 := Int.emod_lt_of_pos j hb'
      obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hr0
      have hrb : r < b := by rw [hr] at hr1; exact_mod_cast hr1
      set a : G := t ^ i * (f ^ b) ^ (j / b) with ha
      have ham : a ∈ pairSub t (f ^ b) h := ⟨i, j / b, rfl⟩
      have hj : f ^ j = (f ^ b) ^ (j / b) * f ^ r := by
        rw [← zpow_natCast f b, ← zpow_natCast f r, ← zpow_mul, ← zpow_add]
        congr 1
        have := Int.mul_ediv_add_emod j b
        have hr' : j % b = (r : ℤ) := hr
        omega
      have hk' : a⁻¹ * k⁻¹ * a ∈ F := by
        have := (inferInstance : F.Normal).conj_mem k⁻¹ (F.inv_mem hk) a⁻¹
        simpa using this
      refine ⟨(⟨r, hrb⟩, ⟨_, hk'⟩), ?_⟩
      apply QuotientGroup.eq.mpr
      have hg' : g = (k * t ^ i * f ^ j)⁻¹ := by rw [← hg, inv_inv]
      have : ((f ^ r)⁻¹ * (a⁻¹ * k⁻¹ * a))⁻¹ * g = a⁻¹ := by
        rw [hg', hj, ha]; group
      change ((f ^ r)⁻¹ * (a⁻¹ * k⁻¹ * a))⁻¹ * g ∈ _
      rw [this]
      exact Subgroup.inv_mem _ ham
  have := Finite.of_surjective _ hs
  exact Subgroup.finiteIndex_of_finite_quotient

lemma pairSub_series {G : Type u} [Group G] (t y : G) (h : Commute y t) :
    ∃ (r : ℕ) (series : ℕ → Subgroup (pairSub t y h)),
      series 0 = ⊤ ∧ series r = ⊥ ∧
      (∀ i : Fin r, series (i.val + 1) ≤ series i.val) ∧
      (∀ i : Fin r,
        ∃ hn : ((series (i.val + 1)).subgroupOf (series i.val)).Normal,
          letI := hn
          IsCyclic (series i.val ⧸ (series (i.val + 1)).subgroupOf (series i.val))) ∧
      Nat.card {i : Fin r //
        Infinite (series i.val ⧸ (series (i.val + 1)).subgroupOf (series i.val))} ≤ 2 := by
  let ts : pairSub t y h := ⟨t, 1, 0, by simp⟩
  let ys : pairSub t y h := ⟨y, 0, 1, by simp⟩
  have hnorm : ∀ A B : Subgroup (pairSub t y h), (A.subgroupOf B).Normal := by
    intro A B
    refine ⟨fun n hn g => ?_⟩
    have : g * n * g⁻¹ = n := by
      apply Subtype.ext
      change (g : pairSub t y h) * n * (g : pairSub t y h)⁻¹ = n
      rw [pairSub_comm t y h g n, mul_inv_cancel_right]
    rwa [this]
  let s : ℕ → Subgroup (pairSub t y h) := fun n =>
    match n with
    | 0 => ⊤
    | 1 => Subgroup.zpowers ts
    | _ => ⊥
  refine ⟨2, s, rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact le_top
    · exact bot_le
  · intro i
    refine ⟨hnorm _ _, ?_⟩
    let _ := hnorm (s (i.val + 1)) (s i.val)
    fin_cases i
    · refine ⟨QuotientGroup.mk (⟨ys, trivial⟩ : (⊤ : Subgroup (pairSub t y h))), ?_⟩
      intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨⟨_, i, j, rfl⟩, hg⟩ := g
        refine ⟨j, ?_⟩
        change ((QuotientGroup.mk (⟨ys, trivial⟩ : (⊤ : Subgroup (pairSub t y h)))) ^ j) = _
        rw [← QuotientGroup.mk_zpow]
        apply QuotientGroup.eq.mpr
        refine ⟨i, ?_⟩
        apply Subtype.ext
        change t ^ i = (y ^ j)⁻¹ * (t ^ i * y ^ j)
        rw [← (h.zpow_zpow j i).eq, inv_mul_cancel_left]
    · have : IsCyclic (s 1) := by
        change IsCyclic (Subgroup.zpowers ts)
        infer_instance
      exact isCyclic_of_surjective (QuotientGroup.mk' ((s 2).subgroupOf (s 1)))
        (QuotientGroup.mk'_surjective _)
  · refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
    simp

/-- finite-by-Z^2 groups satisfy the Hirsch bound 2. -/
lemma vnil_of_finite {G : Type u} [Group G] (F : Subgroup G) [F.Normal] [Finite F] (t f : G)
    (hcov : ∀ g : G, ∃ i j : ℤ, ∃ k ∈ F, g = k * t ^ i * f ^ j)
    (hc : t⁻¹ * (f * t * f⁻¹) ∈ F) : virtuallyNilpotentWithHirschBound G 2 := by
  obtain ⟨b, hb, h⟩ := exists_pow_commute t f F
    (fun a ha => (inferInstance : F.Normal).conj_mem a ha f) hc
  refine ⟨pairSub t (f ^ b) h, pairSub_finiteIndex F t f b hb h hcov, ?_, pairSub_series _ _ _⟩
  let _ : CommGroup (pairSub t (f ^ b) h) :=
    { (inferInstance : Group (pairSub t (f ^ b) h)) with mul_comm := pairSub_comm _ _ _ }
  exact CommGroup.isNilpotent

/-- Elements of `G` in coordinates `k * t ^ i * f ^ j`. -/
lemma cover {G : Type u} [Group G] (K : Subgroup G) (t f : G) (π : G →* Multiplicative (ℤ × ℤ))
    (hker : π.ker = K) (ht : π t = Multiplicative.ofAdd (1,0))
    (hf : π f = Multiplicative.ofAdd (0,1)) (g : G) :
    ∃ i j : ℤ, ∃ k ∈ K, g = k * t ^ i * f ^ j := by
  refine ⟨(Multiplicative.toAdd (π g)).1, (Multiplicative.toAdd (π g)).2,
    g * (f ^ (Multiplicative.toAdd (π g)).2)⁻¹ * (t ^ (Multiplicative.toAdd (π g)).1)⁻¹, ?_, ?_⟩
  · rw [← hker, MonoidHom.mem_ker]
    simp only [map_mul, map_inv, map_zpow, ht, hf]
    apply Multiplicative.toAdd.injective
    ext <;> simp
  · group

/-- Quotients by nontrivial normal subgroups satisfy the Hirsch bound. -/
lemma quotient_vnil {G : Type u} [Group G] (K : Subgroup G) [K.Normal] (t f : G)
    (π : G →* Multiplicative (ℤ × ℤ))
    (hker : π.ker = K) (ht : π t = Multiplicative.ofAdd (1,0))
    (hf : π f = Multiplicative.ofAdd (0,1))
    (N : Subgroup G) [N.Normal] (hN : (N ⊓ K).relIndex K ≠ 0) :
    virtuallyNilpotentWithHirschBound (G ⧸ N) 2 := by
  have hfin : Finite (K.map (QuotientGroup.mk' N)) := by
    apply Nat.finite_of_card_ne_zero
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk', ← Subgroup.inf_relIndex_right]
    exact hN
  have hnor : (K.map (QuotientGroup.mk' N)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
  refine vnil_of_finite (K.map (QuotientGroup.mk' N)) (QuotientGroup.mk' N t)
    (QuotientGroup.mk' N f) ?_ ?_
  · intro g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N g
    obtain ⟨i, j, k, hk, hg⟩ := cover K t f π hker ht hf g
    refine ⟨i, j, QuotientGroup.mk' N k, ⟨k, hk, rfl⟩, ?_⟩
    rw [← map_zpow, ← map_zpow, ← map_mul, ← map_mul, ← hg]
  · refine ⟨t⁻¹ * (f * t * f⁻¹), ?_, by simp only [map_mul, map_inv]⟩
    change _ ∈ K
    rw [← hker, MonoidHom.mem_ker]
    simp only [map_mul, map_inv, mul_comm (π f), mul_inv_cancel_right, inv_mul_cancel]

/-- Case `N ≠ ⊥`. -/
lemma case_ne_bot {G : Type u} [Group G] (K : Subgroup G) (π : G →* Multiplicative (ℤ × ℤ))
    (hker : π.ker = K)
    (hJI : ∀ N K0 : Subgroup G, N ≠ ⊥ → K0 ≤ K → K0.relIndex K ≠ 0 →
      (∀ k ∈ K0, ∀ n ∈ N, k * n * k⁻¹ ∈ N) → (N ⊓ K).relIndex K ≠ 0)
    (H : Subgroup G) (hH : H.FiniteIndex) (N : Subgroup H) [N.Normal] (hN : N ≠ ⊥)
    {L : Type v} [Group L] [Infinite L]
    (hL : ((⊤ : Subgroup L).lowerCentralSeries 1).FiniteIndex)
    (ι : L →* H ⧸ N) (hι : Function.Injective ι) : False := by
  have hinj : Function.Injective H.subtype := H.subtype_injective
  have h1 : ((N.map H.subtype) ⊓ K).relIndex K ≠ 0 := by
    refine hJI _ (H ⊓ K) ?_ inf_le_right ?_ ?_
    · rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ hinj]
    · rw [Subgroup.inf_relIndex_right]
      have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := H) (K := K)
      exact Subgroup.relIndex_ne_zero
    · rintro k ⟨hk, -⟩ _ ⟨n, hn, rfl⟩
      exact ⟨⟨k, hk⟩ * n * ⟨k, hk⟩⁻¹, (inferInstance : N.Normal).conj_mem n hn _, rfl⟩
  have h2 : N.relIndex (K.subgroupOf H) ≠ 0 := by
    rw [← Subgroup.relIndex_map_map_of_injective _ _ hinj]
    intro h0
    rw [Subgroup.inf_relIndex_right] at h1
    exact h1 (Subgroup.relIndex_eq_zero_of_le_right ((Subgroup.subgroupOf_map_subtype K H).trans_le inf_le_left) h0)
  have h3 : Finite ((K.subgroupOf H).map (QuotientGroup.mk' N)) := by
    apply Nat.finite_of_card_ne_zero
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
    exact h2
  have h4 : ((⊤ : Subgroup L).lowerCentralSeries 1).map ι
      ≤ (K.subgroupOf H).map (QuotientGroup.mk' N) := by
    rw [Subgroup.top_lowerCentralSeries_one, Subgroup.map_le_iff_le_comap, _root_.commutator_def,
      Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective N (ι a)
    obtain ⟨v, hv⟩ := QuotientGroup.mk'_surjective N (ι b)
    refine ⟨⁅u, v⁆, ?_, ?_⟩
    · change ((⁅u, v⁆ : H) : G) ∈ K
      rw [← hker, MonoidHom.mem_ker]
      change (π.comp H.subtype) ⁅u, v⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    · rw [map_commutatorElement, map_commutatorElement, hu, hv]
  have h5 : Finite (((⊤ : Subgroup L).lowerCentralSeries 1).map ι) :=
    Finite.of_injective _ (Subgroup.inclusion_injective h4)
  have h6 : Finite ((⊤ : Subgroup L).lowerCentralSeries 1) :=
    Finite.of_equiv _ (Subgroup.equivMapOfInjective _ ι hι).symm.toEquiv
  have h7 : Finite L := (Subgroup.finite_iff_finite_and_finiteIndex _).mpr ⟨h6, hL⟩
  exact not_finite L

/-- A hom to a torsion-free abelian group kills a group with finite abelianisation. -/
lemma kills {L : Type v} [Group L] (hL : ((⊤ : Subgroup L).lowerCentralSeries 1).FiniteIndex)
    (ρ : L →* Multiplicative (ℤ × ℤ)) (a : L) : ρ a = 1 := by
  obtain ⟨n, hn, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hL.index_ne_zero a
  rw [Subgroup.top_lowerCentralSeries_one] at h
  have h1 : ρ (a ^ n) = 1 := Abelianization.commutator_subset_ker ρ h
  rw [map_pow] at h1
  have h2 : n • Multiplicative.toAdd (ρ a) = 0 := congrArg Multiplicative.toAdd h1
  have h3 := (smul_eq_zero.mp h2).resolve_left hn.ne'
  exact Multiplicative.toAdd.injective h3

/-- Case `N = ⊥`. -/
lemma case_bot {G : Type u} [Group G] (K : Subgroup G) [K.Normal] (t f : G)
    (π : G →* Multiplicative (ℤ × ℤ))
    (hker : π.ker = K) (ht : π t = Multiplicative.ofAdd (1,0))
    (hf : π f = Multiplicative.ofAdd (0,1))
    (hJI : ∀ N K0 : Subgroup G, N ≠ ⊥ → K0 ≤ K → K0.relIndex K ≠ 0 →
      (∀ k ∈ K0, ∀ n ∈ N, k * n * k⁻¹ ∈ N) → (N ⊓ K).relIndex K ≠ 0)
    (hns : ∀ a b : G, Commute a b → (Multiplicative.toAdd (π a)).2 = 0 →
      (Multiplicative.toAdd (π a)).1 ≠ 0 → (Multiplicative.toAdd (π b)).2 ≠ 0 → False)
    {L : Type v} {Q : Type w} [Group L] [Group Q] (act : Q →* MulAut L) [Infinite L]
    (hL : ((⊤ : Subgroup L).lowerCentralSeries 1).FiniteIndex)
    (σ : L ⋊[act] Q →* G) (hσ : Function.Injective σ) (hfin : σ.range.FiniteIndex) : False := by
  have hLK : ∀ a : L, π (σ (SemidirectProduct.inl a)) = 1 := fun a =>
    kills hL ((π.comp σ).comp SemidirectProduct.inl) a
  set M : Subgroup G := (σ.comp SemidirectProduct.inl).range with hM
  have hMbot : M ≠ ⊥ := by
    intro h0
    obtain ⟨a, ha⟩ := exists_ne (1 : L)
    have h1 : σ (SemidirectProduct.inl a) ∈ M := ⟨a, rfl⟩
    rw [h0, Subgroup.mem_bot] at h1
    exact ha (SemidirectProduct.inl_injective (hσ (h1.trans (map_one σ).symm) |>.trans
      (map_one _).symm))
  have hMK : M.relIndex K ≠ 0 := by
    rw [← Subgroup.inf_relIndex_right]
    refine hJI M (σ.range ⊓ K) hMbot inf_le_right ?_ ?_
    · rw [Subgroup.inf_relIndex_right]
      have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := σ.range) (K := K)
      exact Subgroup.relIndex_ne_zero
    · rintro _ ⟨⟨s, rfl⟩, -⟩ _ ⟨a, rfl⟩
      have h1 : s * SemidirectProduct.inl a * s⁻¹ ∈
          (SemidirectProduct.inl : L →* L ⋊[act] Q).range := by
        rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
        simp
      obtain ⟨a', ha'⟩ := h1
      refine ⟨a', ?_⟩
      change σ (SemidirectProduct.inl a') = _
      rw [ha', map_mul, map_mul, map_inv]
      rfl
  set X : Subgroup G := (σ.comp SemidirectProduct.inr).range with hX
  have hdis : M ⊓ (X ⊓ K) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨a, rfl⟩, ⟨q, hq⟩, -⟩
    have h1 : (SemidirectProduct.inr q : L ⋊[act] Q) = SemidirectProduct.inl a := hσ hq
    have h2 : a = 1 := by
      have := congrArg SemidirectProduct.left h1
      simpa using this.symm
    subst h2
    simp
  have hXfin : Finite (X ⊓ K : Subgroup G) := by
    apply Nat.finite_of_card_ne_zero
    rw [← Subgroup.relIndex_bot_left, ← hdis, Subgroup.inf_relIndex_right]
    intro h0
    exact hMK (Subgroup.relIndex_eq_zero_of_le_right inf_le_right h0)
  have lift : ∀ g : G, ∃ n : ℕ, 0 < n ∧ ∃ x ∈ X, π x = π g ^ n := by
    intro g
    obtain ⟨n, hn, -, s, hs⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero g
    refine ⟨n, hn, σ (SemidirectProduct.inr s.right), ⟨s.right, rfl⟩, ?_⟩
    rw [← map_pow, ← hs]
    conv_rhs => rw [← SemidirectProduct.inl_left_mul_inr_right s]
    rw [map_mul, map_mul, hLK, one_mul]
  obtain ⟨m, hm, x1, hx1, hp1⟩ := lift t
  obtain ⟨n, hn, x2, hx2, hp2⟩ := lift f
  obtain ⟨b, hb, hcom⟩ := exists_pow_commute x1 x2 (X ⊓ K)
    (fun a ha => ⟨X.mul_mem (X.mul_mem hx2 ha.1) (X.inv_mem hx2),
      (inferInstance : K.Normal).conj_mem a ha.2 x2⟩)
    ⟨X.mul_mem (X.inv_mem hx1) (X.mul_mem (X.mul_mem hx2 hx1) (X.inv_mem hx2)), by
      change _ ∈ K
      rw [← hker, MonoidHom.mem_ker]
      simp only [map_mul, map_inv, mul_comm (π x2), mul_inv_cancel_right, inv_mul_cancel]⟩
  refine hns x1 (x2 ^ b) hcom.symm ?_ ?_ ?_
  · rw [hp1, ht]; simp
  · rw [hp1, ht]; simp; omega
  · rw [map_pow, hp2, hf]; simp; omega

/-- The group-theoretic endgame, for `G` in any universe. -/
theorem not_main_of_group {G : Type u} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    (hrn : (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥)
    (K : Subgroup G) [K.Normal] (t f : G) (π : G →* Multiplicative (ℤ × ℤ))
    (hker : π.ker = K) (ht : π t = Multiplicative.ofAdd (1,0))
    (hf : π f = Multiplicative.ofAdd (0,1))
    (hKinf : Infinite K) (hKlcs : hasFiniteIndexLowerCentralSeries K)
    (hJI : ∀ N K0 : Subgroup G, N ≠ ⊥ → K0 ≤ K → K0.relIndex K ≠ 0 →
      (∀ k ∈ K0, ∀ n ∈ N, k * n * k⁻¹ ∈ N) → (N ⊓ K).relIndex K ≠ 0)
    (hns : ∀ a b : G, Commute a b → (Multiplicative.toAdd (π a)).2 = 0 →
      (Multiplicative.toAdd (π a)).1 ≠ 0 → (Multiplicative.toAdd (π b)).2 ≠ 0 → False) :
    ¬ (type_of% @OMA.S_mo_509693.main.{u}) := by
  intro hmain
  obtain ⟨H, hH, N, hN, L, Q, gL, gQ, act, hLinf, hLlcs, ⟨e⟩⟩ := hmain G 2 hrn
    (fun N hN hNb => quotient_vnil K t f π hker ht hf N
      (hJI N K hNb le_rfl (by rw [Subgroup.relIndex_self]; exact one_ne_zero)
        (fun k _ n hn => hN.conj_mem n hn k)))
    ⟨K, inferInstance, hKinf, hKlcs⟩
  by_cases hNb : N = ⊥
  · subst hNb
    let e' : L ⋊[act] Q ≃* H := e.symm.trans QuotientGroup.quotientBot
    refine case_bot K t f π hker ht hf hJI hns act (hLlcs 1) (H.subtype.comp e'.toMonoidHom)
      (H.subtype_injective.comp e'.injective) ?_
    have : (H.subtype.comp e'.toMonoidHom).range = H := by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e'.surjective,
        ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rw [this]
    exact hH
  · exact case_ne_bot K π hker hJI H hH N hNb (hLlcs 1)
      (e.symm.toMonoidHom.comp SemidirectProduct.inl)
      (e.symm.injective.comp SemidirectProduct.inl_injective)

lemma map_lcs_equiv {G : Type u} {G' : Type v} [Group G] [Group G'] (e : G ≃* G') (n : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries n).map e.toMonoidHom
      = (⊤ : Subgroup G').lowerCentralSeries n := by
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ e.surjective]

lemma hasFiniteIndex_equiv {G : Type u} {G' : Type v} [Group G] [Group G'] (e : G ≃* G')
    (h : hasFiniteIndexLowerCentralSeries G) : hasFiniteIndexLowerCentralSeries G' := by
  intro n
  rw [← map_lcs_equiv e n, Subgroup.finiteIndex_iff]
  have := (h n).index_ne_zero
  rwa [← Subgroup.index_map_equiv _ e] at this

lemma residuallyFinite_equiv {G : Type u} {G' : Type v} [Group G] [Group G'] (e : G ≃* G')
    [Group.ResiduallyFinite G'] : Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_forall_finiteIndex]
  intro g hg
  apply e.injective
  rw [map_one]
  refine (Group.residuallyFinite_iff_forall_finiteIndex.mp ‹_›) (e g) ?_
  intro H hH
  have : (H.comap e.toMonoidHom).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap_of_surjective H e.surjective]
    exact hH.index_ne_zero
  exact hg (H.comap e.toMonoidHom)

/-- The endgame for `G : Type`, refuting `main` in every universe. -/
theorem not_main_of_group_lift {G : Type} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    (hrn : (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥)
    (K : Subgroup G) [K.Normal] (t f : G) (π : G →* Multiplicative (ℤ × ℤ))
    (hker : π.ker = K) (ht : π t = Multiplicative.ofAdd (1,0))
    (hf : π f = Multiplicative.ofAdd (0,1))
    (hKinf : Infinite K) (hKlcs : hasFiniteIndexLowerCentralSeries K)
    (hJI : ∀ N K0 : Subgroup G, N ≠ ⊥ → K0 ≤ K → K0.relIndex K ≠ 0 →
      (∀ k ∈ K0, ∀ n ∈ N, k * n * k⁻¹ ∈ N) → (N ⊓ K).relIndex K ≠ 0)
    (hns : ∀ a b : G, Commute a b → (Multiplicative.toAdd (π a)).2 = 0 →
      (Multiplicative.toAdd (π a)).1 ≠ 0 → (Multiplicative.toAdd (π b)).2 ≠ 0 → False) :
    ¬ (type_of% @OMA.S_mo_509693.main.{u}) := by
  let e : ULift.{u} G ≃* G := MulEquiv.ulift
  have hinj : Function.Injective e.toMonoidHom := e.injective
  have : Group.FG (ULift.{u} G) :=
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have : Group.ResiduallyFinite (ULift.{u} G) := residuallyFinite_equiv e
  have hKm : (K.comap e.toMonoidHom).map e.toMonoidHom = K :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective K
  let eK : K ≃* K.comap e.toMonoidHom :=
    ((Subgroup.equivMapOfInjective (K.comap e.toMonoidHom) e.toMonoidHom hinj).trans
      (MulEquiv.subgroupCongr hKm)).symm
  refine not_main_of_group (G := ULift.{u} G) ?_ (K.comap e.toMonoidHom) (e.symm t) (e.symm f)
    (π.comp e.toMonoidHom) ?_ ht hf (Infinite.of_injective eK eK.injective)
    (hasFiniteIndex_equiv eK hKlcs) ?_ ?_
  · rw [eq_bot_iff]
    intro x hx
    have h1 : e x ∈ ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n := by
      rw [Subgroup.mem_iInf] at hx ⊢
      intro n
      rw [← map_lcs_equiv e n]
      exact ⟨x, hx n, rfl⟩
    rw [hrn, Subgroup.mem_bot] at h1
    rw [Subgroup.mem_bot]
    exact e.injective (h1.trans (map_one e).symm)
  · rw [← hker, MonoidHom.comap_ker]
  · intro N K0 hN hK0 hrel hnorm
    rw [← Subgroup.relIndex_map_map_of_injective _ _ hinj, hKm] at hrel
    rw [← Subgroup.relIndex_map_map_of_injective _ _ hinj, hKm, Subgroup.map_inf _ _ _ hinj, hKm]
    refine hJI _ _ ?_ ?_ hrel ?_
    · rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ hinj]
    · rw [← hKm]; exact Subgroup.map_mono hK0
    · rintro _ ⟨k, hk, rfl⟩ _ ⟨n, hn, rfl⟩
      exact ⟨k * n * k⁻¹, hnorm k hk n hn, by simp only [map_mul, map_inv]⟩
  · intro a b hab
    exact hns (e a) (e b) (hab.map e)

/-- The hypothesis `hJI` follows from its case `N ≤ K` together with triviality of the
centraliser in `G` of every finite-index subgroup of `K`. -/
lemma hJI_of_le {G : Type u} [Group G] (K : Subgroup G) [K.Normal]
    (hcent : ∀ K0 : Subgroup G, K0 ≤ K → K0.relIndex K ≠ 0 →
      ∀ g : G, (∀ k ∈ K0, k * g = g * k) → g = 1)
    (hle : ∀ N K0 : Subgroup G, N ≤ K → N ≠ ⊥ → K0 ≤ K → K0.relIndex K ≠ 0 →
      (∀ k ∈ K0, ∀ n ∈ N, k * n * k⁻¹ ∈ N) → N.relIndex K ≠ 0)
    (N K0 : Subgroup G) (hN : N ≠ ⊥) (hK0 : K0 ≤ K) (hrel : K0.relIndex K ≠ 0)
    (hnorm : ∀ k ∈ K0, ∀ n ∈ N, k * n * k⁻¹ ∈ N) : (N ⊓ K).relIndex K ≠ 0 := by
  refine hle (N ⊓ K) K0 inf_le_right ?_ hK0 hrel fun k hk n hn =>
    ⟨hnorm k hk n hn.1, (inferInstance : K.Normal).conj_mem n hn.2 k⟩
  intro h0
  refine hN ((Subgroup.eq_bot_iff_forall _).mpr fun n hn => hcent K0 hK0 hrel n fun k hk => ?_)
  have h1 : k * n * k⁻¹ * n⁻¹ ∈ N ⊓ K := by
    refine ⟨N.mul_mem (hnorm k hk n hn) (N.inv_mem hn), ?_⟩
    have h2 := K.mul_mem (hK0 hk)
      ((inferInstance : K.Normal).conj_mem k⁻¹ (K.inv_mem (hK0 hk)) n)
    change k * n * k⁻¹ * n⁻¹ ∈ K
    simpa only [mul_assoc] using h2
  rw [h0, Subgroup.mem_bot] at h1
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
  exact h1

/-- Given `hns`, only centralising elements inside `K` have to be excluded. -/
lemma hcent_of_mem {G : Type u} [Group G] (K : Subgroup G) [K.Normal] (t f : G)
    (π : G →* Multiplicative (ℤ × ℤ))
    (hker : π.ker = K) (ht : π t = Multiplicative.ofAdd (1,0))
    (hf : π f = Multiplicative.ofAdd (0,1))
    (hns : ∀ a b : G, Commute a b → (Multiplicative.toAdd (π a)).2 = 0 →
      (Multiplicative.toAdd (π a)).1 ≠ 0 → (Multiplicative.toAdd (π b)).2 ≠ 0 → False)
    (hcK : ∀ K0 : Subgroup G, K0 ≤ K → K0.relIndex K ≠ 0 →
      ∀ g ∈ K, (∀ k ∈ K0, k * g = g * k) → g = 1)
    (K0 : Subgroup G) (hK0 : K0 ≤ K) (hrel : K0.relIndex K ≠ 0)
    (g : G) (hg : ∀ k ∈ K0, k * g = g * k) : g = 1 := by
  have hcomm : ∀ s : G, Commute s g := by
    intro s
    have hKs : K.comap (MulAut.conj s⁻¹).toMonoidHom = K := by
      ext x
      change s⁻¹ * x * s⁻¹⁻¹ ∈ K ↔ x ∈ K
      exact ((inferInstance : K.Normal).mem_comm_iff.trans (by rw [inv_inv, mul_inv_cancel_left]))
    have h1 : (K0.comap (MulAut.conj s⁻¹).toMonoidHom).relIndex K ≠ 0 := by
      have := Subgroup.relIndex_comap_ne_zero (MulAut.conj s⁻¹).toMonoidHom hrel
      rwa [hKs] at this
    have h2 : s * g * s⁻¹ * g⁻¹ = 1 := by
      refine hcK (K0 ⊓ K0.comap (MulAut.conj s⁻¹).toMonoidHom) (inf_le_left.trans hK0)
        (Subgroup.relIndex_inf_ne_zero hrel h1) _ ?_ ?_
      · rw [← hker, MonoidHom.mem_ker]
        simp only [map_mul, map_inv, mul_comm (π s), mul_inv_cancel_right, mul_inv_cancel]
      · rintro k ⟨hk, hk'⟩
        have h3 : Commute k g := hg k hk
        have h4 : Commute (s⁻¹ * k * s⁻¹⁻¹) g := hg _ hk'
        have h5 : Commute k (s * g * s⁻¹) := by
          have h6 := h4.map (MulAut.conj s).toMonoidHom
          have h7 : (MulAut.conj s).toMonoidHom (s⁻¹ * k * s⁻¹⁻¹) = k := by
            change s * (s⁻¹ * k * s⁻¹⁻¹) * s⁻¹ = k
            group
          rw [h7] at h6
          exact h6
        exact (h5.mul_right h3.inv_right).eq
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
    exact h2
  have h2 : (Multiplicative.toAdd (π g)).2 = 0 := by
    by_contra h
    exact hns t g (hcomm t) (by rw [ht]; rfl) (by rw [ht]; exact one_ne_zero) h
  have h1 : (Multiplicative.toAdd (π g)).1 = 0 := by
    by_contra h
    exact hns g f (hcomm f).symm h2 h (by rw [hf]; exact one_ne_zero)
  refine hcK K0 hK0 hrel g ?_ hg
  rw [← hker, MonoidHom.mem_ker]
  exact Multiplicative.toAdd.injective (Prod.ext h1 h2)

/-- The endgame with the weakest hypotheses on `K`: `hcK` and `hle` only speak about
elements and subgroups of `K`. -/
theorem not_main_of_group_lift' {G : Type} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    (hrn : (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥)
    (K : Subgroup G) [K.Normal] (t f : G) (π : G →* Multiplicative (ℤ × ℤ))
    (hker : π.ker = K) (ht : π t = Multiplicative.ofAdd (1,0))
    (hf : π f = Multiplicative.ofAdd (0,1))
    (hKinf : Infinite K) (hKlcs : hasFiniteIndexLowerCentralSeries K)
    (hcK : ∀ K0 : Subgroup G, K0 ≤ K → K0.relIndex K ≠ 0 →
      ∀ g ∈ K, (∀ k ∈ K0, k * g = g * k) → g = 1)
    (hle : ∀ N K0 : Subgroup G, N ≤ K → N ≠ ⊥ → K0 ≤ K → K0.relIndex K ≠ 0 →
      (∀ k ∈ K0, ∀ n ∈ N, k * n * k⁻¹ ∈ N) → N.relIndex K ≠ 0)
    (hns : ∀ a b : G, Commute a b → (Multiplicative.toAdd (π a)).2 = 0 →
      (Multiplicative.toAdd (π a)).1 ≠ 0 → (Multiplicative.toAdd (π b)).2 ≠ 0 → False) :
    ¬ (type_of% @OMA.S_mo_509693.main.{u}) :=
  not_main_of_group_lift hrn K t f π hker ht hf hKinf hKlcs
    (hJI_of_le K (hcent_of_mem K t f π hker ht hf hns hcK) hle) hns


end part1

section part2



section A
variable {R : Type} [Ring R] (ε : R →+* ZMod 2)

lemma Jp_mul_left (n : ℕ) : ∀ (r x : R), x ∈ Jp ε n → r * x ∈ Jp ε n := by
  cases n with
  | zero => intro r x _; exact AddSubgroup.mem_top _
  | succ n =>
    intro r x hx
    change x ∈ AddSubgroup.closure _ at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨r * a, b, by simp [ha], hb, by rw [mul_assoc]⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | neg x _ hx => rw [mul_neg]; exact neg_mem hx

lemma Jp_mul_right (n : ℕ) : ∀ (r x : R), x ∈ Jp ε n → x * r ∈ Jp ε n := by
  induction n with
  | zero => intro r x _; exact AddSubgroup.mem_top _
  | succ n ih =>
    intro r x hx
    change x ∈ AddSubgroup.closure _ at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨a, b * r, ha, ih r b hb, by rw [mul_assoc]⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | neg x _ hx => rw [neg_mul]; exact neg_mem hx

lemma Jp_succ_le (n : ℕ) : Jp ε (n + 1) ≤ Jp ε n := by
  change AddSubgroup.closure _ ≤ _
  rw [AddSubgroup.closure_le]
  rintro x ⟨a, b, _, hb, rfl⟩
  exact Jp_mul_left ε n a b hb

lemma Jp_antitone : Antitone (Jp ε) := antitone_nat_of_succ_le (Jp_succ_le ε)

lemma Jp_mul (m n : ℕ) : ∀ a ∈ Jp ε m, ∀ b ∈ Jp ε n, a * b ∈ Jp ε (m + n) := by
  induction m with
  | zero => intro a _ b hb; rw [zero_add]; exact Jp_mul_left ε n a b hb
  | succ m ih =>
    intro a ha b hb
    change a ∈ AddSubgroup.closure _ at ha
    rw [show m + 1 + n = (m + n) + 1 by omega]
    induction ha using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, q, hp, hq, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨p, q * b, hp, ih q hq b hb, by rw [mul_assoc]⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | neg x _ hx => rw [neg_mul]; exact neg_mem hx

lemma mem_Jp_one (r : R) : r ∈ Jp ε 1 ↔ ε r = 0 := by
  constructor
  · intro hx
    change r ∈ AddSubgroup.closure _ at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨a, b, ha, _, rfl⟩ := hx; simp [ha]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | neg x _ hx => simp [hx]
  · intro h
    exact AddSubgroup.subset_closure ⟨r, 1, h, AddSubgroup.mem_top _, by simp⟩

lemma Jp_ker (n : ℕ) (hn : 1 ≤ n) (r : R) (hr : r ∈ Jp ε n) : ε r = 0 :=
  (mem_Jp_one ε r).1 (Jp_antitone ε hn hr)

/-- an additive subgroup containing all products `Jp a * Jp b` contains `Jp (a+b)` -/
lemma Jp_add_le (a b : ℕ) : ∀ S : AddSubgroup R,
    (∀ x ∈ Jp ε a, ∀ y ∈ Jp ε b, x * y ∈ S) → Jp ε (a + b) ≤ S := by
  induction a with
  | zero =>
    intro S hS y hy
    rw [zero_add] at hy
    simpa using hS 1 (AddSubgroup.mem_top _) y hy
  | succ a ih =>
    intro S hS
    rw [show a + 1 + b = (a + b) + 1 by omega]
    change AddSubgroup.closure _ ≤ _
    rw [AddSubgroup.closure_le]
    rintro _ ⟨j, z, hj, hz, rfl⟩
    have := ih (S.comap (AddMonoidHom.mulLeft j)) (by
      intro x hx y hy
      change j * (x * y) ∈ S
      rw [← mul_assoc]
      exact hS _ (AddSubgroup.subset_closure ⟨j, x, hj, hx, rfl⟩) y hy) hz
    exact this

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- generators of `J` may be taken inside `J` -/
lemma hgen_normal (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R)) :
    ∃ V : Finset R, (∀ v ∈ V, ε v = 0) ∧
      ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R) := by
  classical
  obtain ⟨V, hV⟩ := hgen
  have h11 : (1 : R) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  let f : R → R := fun v => if ε v = 0 then v else v - 1
  have hf : ∀ v, ε (f v) = 0 := by
    intro v
    by_cases h : ε v = 0
    · simp [f, h]
    · have := (zmod2_cases (ε v)).resolve_left h
      simp [f, this]
  refine ⟨V.image f, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hv
    exact hf w
  · set T := NonUnitalSubring.closure ((V.image f : Finset R) : Set R) with hT
    have hTe : ∀ t ∈ T, ε t = 0 := by
      intro t ht
      induction ht using NonUnitalSubring.closure_induction with
      | mem x hx =>
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        exact hf w
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | neg x _ hx => simp [hx]
      | mul x y _ _ hx hy => simp [hx, hy]
    have key : ∀ r ∈ NonUnitalSubring.closure (V : Set R), r ∈ T ∨ r - 1 ∈ T := by
      intro r hr
      induction hr using NonUnitalSubring.closure_induction with
      | mem x hx =>
        have hx' : f x ∈ T := NonUnitalSubring.subset_closure
          (Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_coe.1 hx)))
        by_cases h : ε x = 0
        · left; simpa [f, h] using hx'
        · right; simpa [f, h] using hx'
      | zero => left; exact zero_mem _
      | add x y _ _ hx hy =>
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · left; exact add_mem hx hy
        · right; have := add_mem hx hy; rwa [← add_sub_assoc] at this
        · right; have := add_mem hx hy; rwa [sub_add_eq_add_sub] at this
        · left
          have := add_mem hx hy
          have e : x - 1 + (y - 1) = x + y - (1 + 1) := by abel
          rwa [e, h11, sub_zero] at this
      | neg x _ hx =>
        rcases hx with hx | hx
        · left; exact neg_mem hx
        · right
          have := neg_mem hx
          have e : -(x - 1) = -x - 1 + (1 + 1) := by abel
          rwa [e, h11, add_zero] at this
      | mul x y _ _ hx hy =>
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · left; exact mul_mem hx hy
        · left
          have := add_mem (mul_mem hx hy) hx
          have e : x * (y - 1) + x = x * y := by noncomm_ring
          rwa [e] at this
        · left
          have := add_mem (mul_mem hx hy) hy
          have e : (x - 1) * y + y = x * y := by noncomm_ring
          rwa [e] at this
        · right
          have := add_mem (add_mem (mul_mem hx hy) hx) hy
          have e : (x - 1) * (y - 1) + (x - 1) + (y - 1) = x * y - 1 := by noncomm_ring
          rwa [e] at this
    intro r hr
    rcases key r (hV r hr) with h | h
    · exact h
    · have := hTe _ h
      simp [hr] at this

lemma J_decomp (V : Finset R) (r : R) (hr : r ∈ NonUnitalSubring.closure (V : Set R)) :
    ∃ f : R → R, r = ∑ v ∈ V, v * f v := by
  classical
  induction hr using NonUnitalSubring.closure_induction with
  | mem x hx =>
    refine ⟨fun v => if v = x then 1 else 0, ?_⟩
    simp [Finset.mem_coe.1 hx]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨fun v => f v + g v, by simp [mul_add, Finset.sum_add_distrib]⟩
  | neg x _ hx =>
    obtain ⟨f, rfl⟩ := hx
    exact ⟨fun v => - f v, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f, rfl⟩ := hx
    exact ⟨fun v => f v * y, by simp [Finset.sum_mul, mul_assoc]⟩

/-- finitely many representatives modulo `Jp n` -/
lemma Jp_reps (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R)) (n : ℕ) :
    ∃ S : Set R, S.Finite ∧ ∀ r, ∃ s ∈ S, r - s ∈ Jp ε n := by
  classical
  obtain ⟨V, hVe, hV⟩ := hgen_normal ε h2 hgen
  induction n with
  | zero => exact ⟨{0}, Set.finite_singleton _, fun r => ⟨0, rfl, AddSubgroup.mem_top _⟩⟩
  | succ n ih =>
    obtain ⟨S, hS, hr⟩ := ih
    haveI : Finite S := hS
    choose g hg hg' using hr
    refine ⟨Set.range (fun p : Bool × (V → S) =>
      (if p.1 then (1 : R) else 0) + ∑ v : V, (v : R) * (p.2 v : R)), Set.finite_range _, ?_⟩
    have main : ∀ j, ε j = 0 → ∃ F : V → S, j - ∑ v : V, (v : R) * (F v : R) ∈ Jp ε (n + 1) := by
      intro j hj
      obtain ⟨f, hf⟩ := J_decomp V j (hV j hj)
      refine ⟨fun v => ⟨g (f v), hg _⟩, ?_⟩
      rw [hf, ← Finset.sum_coe_sort V (fun v => v * f v), ← Finset.sum_sub_distrib]
      refine sum_mem fun v _ => ?_
      rw [← mul_sub]
      exact AddSubgroup.subset_closure ⟨v, _, hVe v v.2, hg' _, rfl⟩
    intro r
    rcases zmod2_cases (ε r) with h | h
    · obtain ⟨F, hF⟩ := main r h
      exact ⟨_, ⟨(false, F), rfl⟩, by simpa using hF⟩
    · obtain ⟨F, hF⟩ := main (r - 1) (by simp [h])
      refine ⟨_, ⟨(true, F), rfl⟩, ?_⟩
      simpa [sub_sub] using hF

lemma Jp_quot_finite (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R)) (n : ℕ) :
    Finite (R ⧸ Jp ε n) := by
  obtain ⟨S, hS, h⟩ := Jp_reps ε h2 hgen n
  haveI : Finite S := hS
  refine Finite.of_surjective (fun s : S => ((s : R) : R ⧸ Jp ε n)) ?_
  intro q
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨s, hs, hrs⟩ := h r
  refine ⟨⟨s, hs⟩, ?_⟩
  rw [QuotientAddGroup.eq]
  simpa [neg_add_eq_sub] using hrs

lemma Jp_infinite [Infinite R] (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R)) (n : ℕ) :
    Infinite (Jp ε n) := by
  haveI := Jp_quot_finite ε h2 hgen n
  by_contra h
  rw [not_infinite_iff_finite] at h
  exact not_finite_iff_infinite.2 ‹Infinite R›
    (Finite.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := Jp ε n)).symm)

lemma Jp_ne_bot [Infinite R] (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R)) (n : ℕ) :
    ∃ r ∈ Jp ε n, r ≠ 0 := by
  haveI := Jp_infinite ε h2 hgen n
  obtain ⟨x, hx⟩ := exists_ne (0 : Jp ε n)
  exact ⟨x, x.2, fun h => hx (Subtype.ext h)⟩

end A

section B
variable {R : Type} [Ring R] (ε : R →+* ZMod 2)

lemma ideal_contains (hL : ∀ F : Finset R, Nonempty (Level R ε F)) (x : R) (hx : x ≠ 0) :
    ∃ c, ∀ S : AddSubgroup R, (∀ r, ∀ s ∈ S, r * s ∈ S) → (∀ r, ∀ s ∈ S, s * r ∈ S) →
      x ∈ S → Jp ε c ≤ S := by
  classical
  obtain ⟨ℓ⟩ := hL {x}
  letI := ℓ.fι
  letI := ℓ.dι
  letI := ℓ.rA
  obtain ⟨u, v, _, huv⟩ := ℓ.nonzero x (by simp) hx
  refine ⟨ℓ.c + ℓ.c, fun S hl hr hxS => Jp_add_le ε _ _ S ?_⟩
  intro p hp q hq
  have h1 : ∀ w, ∃ r, ℓ.θ r = ℓ.θ p * Matrix.single w u 1 := by
    intro w
    obtain ⟨r, _, h⟩ := ℓ.full (ℓ.θ p * Matrix.single w u 1) (by
      intro a b
      by_cases hb : b = u
      · subst hb; simpa using ℓ.deep p hp a w
      · rw [Matrix.mul_single_apply_of_ne (hbj := hb)]; exact zero_mem _)
    exact ⟨r, h⟩
  have h2 : ∀ w, ∃ r, ℓ.θ r = Matrix.single v w 1 * ℓ.θ q := by
    intro w
    obtain ⟨r, _, h⟩ := ℓ.full (Matrix.single v w 1 * ℓ.θ q) (by
      intro a b
      by_cases hb : a = v
      · subst hb; simpa using ℓ.deep q hq w b
      · rw [Matrix.single_mul_apply_of_ne (h := hb)]; exact zero_mem _)
    exact ⟨r, h⟩
  choose P hP using h1
  choose Q hQ using h2
  have : p * q = ∑ w, P w * x * Q w := by
    apply ℓ.θinj
    rw [map_sum, map_mul]
    have e : ∀ w, ℓ.θ (P w * x * Q w) = ℓ.θ p * Matrix.single w w 1 * ℓ.θ q := by
      intro w
      rw [map_mul, map_mul, hP, hQ]
      have : Matrix.single w u 1 * ℓ.θ x * Matrix.single v w 1 = Matrix.single w w (1 : ℓ.A) := by
        rw [Matrix.single_mul_mul_single, huv, one_mul, one_mul]
      rw [← this]
      simp only [Matrix.mul_assoc]
    simp only [e]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have : ∑ w, Matrix.single w w (1 : ℓ.A) = (1 : Matrix ℓ.ι ℓ.ι ℓ.A) := by
      ext a b
      rw [Matrix.sum_apply, Matrix.one_apply, Finset.sum_eq_single a]
      · simp [Matrix.single_apply]
      · intro w _ hw
        simp [Matrix.single_apply, hw]
      · simp
    rw [this, mul_one]
  rw [this]
  exact sum_mem fun w _ => hr _ _ (hl _ _ hxS)

lemma right_faithful [Infinite R] (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (hL : ∀ F : Finset R, Nonempty (Level R ε F)) (c : ℕ) (x : R)
    (h : ∀ j ∈ Jp ε c, x * j = 0) : x = 0 := by
  by_contra hx
  obtain ⟨d, hd⟩ := ideal_contains ε hL x hx
  let S : AddSubgroup R :=
    { carrier := {s | ∀ j ∈ Jp ε c, s * j = 0}
      zero_mem' := by intro j _; simp
      add_mem' := by intro a b ha hb j hj; rw [add_mul, ha j hj, hb j hj, add_zero]
      neg_mem' := by intro a ha j hj; rw [neg_mul, ha j hj, neg_zero] }
  have hS := hd S (by intro r s hs j hj; rw [mul_assoc, hs j hj, mul_zero])
    (by intro r s hs j hj; rw [mul_assoc]; exact hs _ (Jp_mul_left ε c r j hj)) h
  obtain ⟨r, hr, hr0⟩ := Jp_ne_bot ε h2 hgen (d + c)
  have := Jp_add_le ε d c ⊥ (by intro x hx y hy; exact hS hx y hy) hr
  exact hr0 (by simpa using this)

lemma left_faithful [Infinite R] (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (hL : ∀ F : Finset R, Nonempty (Level R ε F)) (c : ℕ) (x : R)
    (h : ∀ j ∈ Jp ε c, j * x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨d, hd⟩ := ideal_contains ε hL x hx
  let S : AddSubgroup R :=
    { carrier := {s | ∀ j ∈ Jp ε c, j * s = 0}
      zero_mem' := by intro j _; simp
      add_mem' := by intro a b ha hb j hj; rw [mul_add, ha j hj, hb j hj, add_zero]
      neg_mem' := by intro a ha j hj; rw [mul_neg, ha j hj, neg_zero] }
  have hS := hd S
    (by intro r s hs j hj; rw [← mul_assoc]; exact hs _ (Jp_mul_right ε c r j hj))
    (by intro r s hs j hj; rw [← mul_assoc, hs j hj, zero_mul]) h
  obtain ⟨r, hr, hr0⟩ := Jp_ne_bot ε h2 hgen (c + d)
  have := Jp_add_le ε c d ⊥ (by intro x hx y hy; exact hS hy x hx) hr
  exact hr0 (by simpa using this)

/-- the centre of `R` is `{0,1}` -/
lemma centre_trivial [Infinite R] (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (hL : ∀ F : Finset R, Nonempty (Level R ε F)) (c : ℕ) (u : R)
    (h : ∀ j ∈ Jp ε c, u * j = j * u) : u = 0 ∨ u = 1 := by
  classical
  by_cases hu : u = 0
  · exact Or.inl hu
  right
  have hc : ∀ r, u * r = r * u := by
    intro r
    have := right_faithful ε h2 hgen hL c (u * r - r * u) (by
      intro j hj
      rw [sub_mul, mul_assoc, h _ (Jp_mul_left ε c r j hj), mul_assoc, ← h j hj, mul_assoc,
        sub_self])
    exact sub_eq_zero.1 this
  obtain ⟨ℓ⟩ := hL {u}
  letI := ℓ.fι
  letI := ℓ.dι
  letI := ℓ.rA
  obtain ⟨a, v, _, hav⟩ := ℓ.nonzero u (by simp) hu
  have comm : ∀ i j, ∀ l ∈ ℓ.L, ℓ.θ u * Matrix.single i j l = Matrix.single i j l * ℓ.θ u := by
    intro i j l hl
    obtain ⟨r, _, hr⟩ := ℓ.full (Matrix.single i j l) (by
      intro a b
      rw [Matrix.single_apply]
      split_ifs
      · exact hl
      · exact zero_mem _)
    rw [← hr, ← map_mul, ← map_mul, hc]
  have off : ∀ i j, i ≠ j → ∀ l ∈ ℓ.L, ℓ.θ u i j * l = 0 := by
    intro i j hij l hl
    have := congrFun (congrFun (comm j j l hl) i) j
    rwa [Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne (h := hij)] at this
  have diag : ∀ i j, ∀ l ∈ ℓ.L, ℓ.θ u i i * l = l * ℓ.θ u j j := by
    intro i j l hl
    have := congrFun (congrFun (comm i j l hl) i) j
    rwa [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same] at this
  obtain ⟨r, hr, hr0⟩ := Jp_ne_bot ε h2 hgen ℓ.c
  have hav' : a = v := by
    by_contra hne
    apply hr0
    apply ℓ.θinj
    rw [map_zero]
    ext i j
    have := off a v hne _ (ℓ.deep r hr i j)
    rw [hav, one_mul] at this
    simpa using this
  subst hav'
  have := right_faithful ε h2 hgen hL ℓ.c (u - 1) (by
    intro j hj
    apply ℓ.θinj
    rw [map_mul, map_sub, map_one, map_zero, sub_mul, one_mul, sub_eq_zero]
    ext i k
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [diag i a _ (ℓ.deep j hj i k), hav, mul_one]
    · intro b _ hb
      exact off i b (Ne.symm hb) _ (ℓ.deep j hj b k)
    · simp)
  exact sub_eq_zero.1 this

end B

section D
open scoped commutatorElement
variable {R : Type} [Ring R]

lemma el_val (i j : Fin 3) (h : i ≠ j) (r : R) :
    (el i j h r : M3 R) = 1 + Matrix.single i j r := rfl

lemma el_mul (i j : Fin 3) (h : i ≠ j) (r s : R) : el i j h r * el i j h s = el i j h (r + s) := by
  apply Units.ext
  rw [Units.val_mul, el_val, el_val, el_val]
  simp [mul_add, add_mul, Matrix.single_mul_single_of_ne, h.symm, Matrix.single_add, add_assoc]

lemma el_zero (i j : Fin 3) (h : i ≠ j) : el i j h (0 : R) = 1 := by
  apply Units.ext
  simp [el_val]

lemma el_inv (i j : Fin 3) (h : i ≠ j) (r : R) : (el i j h r)⁻¹ = el i j h (-r) := by
  rw [inv_eq_iff_mul_eq_one, el_mul, add_neg_cancel, el_zero]

lemma el_injective (i j : Fin 3) (h : i ≠ j) : Function.Injective (el (R := R) i j h) := by
  intro r s hrs
  have := congrArg (fun g : (M3 R)ˣ => (g : M3 R) i j) hrs
  simpa [el_val, h] using this

lemma el_comm_aux (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    el i j hij r * el j k hjk s = el i k hik (r * s) * (el j k hjk s * el i j hij r) := by
  apply Units.ext
  simp only [Units.val_mul, el_val]
  simp [mul_add, add_mul, Matrix.single_mul_single_of_ne, hij.symm, hjk.symm, hik.symm]
  abel

/-- the commutator relation `[el i j r, el j k s] = el i k (r s)` -/
lemma el_comm (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    ⁅el i j hij r, el j k hjk s⁆ = el i k hik (r * s) := by
  rw [commutatorElement_def, el_comm_aux i j k hij hjk hik]
  group

lemma third (i j : Fin 3) (h : i ≠ j) : ∃ k, i ≠ k ∧ k ≠ j := by
  revert i j; decide

variable (ε : R →+* ZMod 2)

lemma el_mem_Kel (i j : Fin 3) (h : i ≠ j) (r : R) (hr : ε r = 0) : el i j h r ∈ Kel ε :=
  Subgroup.subset_closure ⟨i, j, h, r, hr, rfl⟩

lemma Kel_fg (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R)) :
    Group.FG (Kel ε) := by
  classical
  obtain ⟨V, hVe, hV⟩ := hgen_normal ε h2 hgen
  rw [Group.fg_iff_subgroup_fg]
  let X : Set (M3 R)ˣ := Set.range (fun p : {q : Fin 3 × Fin 3 // q.1 ≠ q.2} × V =>
    el p.1.1.1 p.1.1.2 p.1.2 (p.2 : R))
  have hX : X.Finite := Set.finite_range _
  rw [Subgroup.fg_iff]
  refine ⟨X, le_antisymm ?_ ?_, hX⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨p, rfl⟩
    exact el_mem_Kel ε _ _ _ _ (hVe _ p.2.2)
  · unfold Kel
    rw [Subgroup.closure_le]
    have key : ∀ r ∈ NonUnitalSubring.closure (V : Set R), ∀ i j h,
        el i j h r ∈ Subgroup.closure X := by
      intro r hr
      induction hr using NonUnitalSubring.closure_induction with
      | mem x hx =>
        intro i j h
        exact Subgroup.subset_closure ⟨(⟨(i, j), h⟩, ⟨x, hx⟩), rfl⟩
      | zero => intro i j h; rw [el_zero]; exact one_mem _
      | add x y _ _ hx hy => intro i j h; rw [← el_mul]; exact mul_mem (hx i j h) (hy i j h)
      | neg x _ hx => intro i j h; rw [← el_inv]; exact inv_mem (hx i j h)
      | mul x y _ _ hx hy =>
        intro i j h
        obtain ⟨k, hik, hkj⟩ := third i j h
        rw [← el_comm i k j hik hkj h, commutatorElement_def]
        exact mul_mem (mul_mem (mul_mem (hx _ _ _) (hy _ _ _)) (inv_mem (hx _ _ _)))
          (inv_mem (hy _ _ _))
    rintro _ ⟨i, j, h, r, hr, rfl⟩
    exact key r (hV r hr) i j h

/-- `el i j r` as an element of `Kel ε` -/
def elK (i j : Fin 3) (h : i ≠ j) (r : Jp ε 1) : Kel ε :=
  ⟨el i j h (r : R), el_mem_Kel ε _ _ _ _ ((mem_Jp_one ε _).1 r.2)⟩

lemma Kel_infinite [Infinite R] (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R)) :
    Infinite (Kel ε) := by
  have := Jp_infinite ε h2 hgen 1
  refine Infinite.of_injective (fun r : Jp ε 1 =>
    (⟨el 0 1 (by decide) (r : R), el_mem_Kel ε _ _ _ _ ((mem_Jp_one ε _).1 r.2)⟩ : Kel ε)) ?_
  intro r s hrs
  exact Subtype.ext (el_injective 0 1 (by decide) (congrArg Subtype.val hrs))

lemma Kel_sq (h2 : (2 : R) = 0) (x : Kel ε) : x ^ 2 ∈ commutator (Kel ε) := by
  let f : Kel ε →* Abelianization (Kel ε) := (powMonoidHom 2).comp Abelianization.of
  have key : ∀ x (hx : x ∈ Kel ε), f ⟨x, hx⟩ = 1 := by
    intro x hx
    refine Subgroup.closure_induction (p := fun x hx => f ⟨x, hx⟩ = 1) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, j, h, r, hr, rfl⟩
      change (Abelianization.of (⟨_, _⟩ : Kel ε)) ^ 2 = 1
      rw [← map_pow]
      convert map_one Abelianization.of
      apply Subtype.ext
      change (el i j h r) ^ 2 = 1
      rw [pow_two, el_mul, ← two_mul, h2, zero_mul, el_zero]
    · exact map_one f
    · intro a b ha hb h1 h3
      have := map_mul f ⟨a, ha⟩ ⟨b, hb⟩
      rw [h1, h3, one_mul] at this
      exact this
    · intro a ha h1
      have := map_inv f ⟨a, ha⟩
      rw [h1, inv_one] at this
      exact this
  have := key x.1 x.2
  change Abelianization.of x ^ 2 = 1 at this
  rw [← map_pow] at this
  rw [← Abelianization.ker_of]
  exact this

end D

section LCS
open scoped commutatorElement

lemma lcs_sq {G : Type*} [Group G] (h : ∀ x : G, x ^ 2 ∈ commutator G) (n : ℕ) :
    ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries n, x ^ 2 ∈ (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
  induction n with
  | zero => intro x _; exact h x
  | succ n ih =>
    intro x hx
    set N := (⊤ : Subgroup G).lowerCentralSeries (n + 1 + 1) with hN
    have cen : ∀ y ∈ (⊤ : Subgroup G).lowerCentralSeries (n + 1), ∀ g : G,
        (y : G ⧸ N) * (g : G ⧸ N) = (g : G ⧸ N) * (y : G ⧸ N) := by
      intro y hy g
      have : ⁅y, g⁆ ∈ N := Subgroup.commutator_mem_commutator hy (Subgroup.mem_top g)
      have h1 := (QuotientGroup.eq_one_iff _).2 this
      rw [commutatorElement_def] at h1
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
      exact h1
    suffices H : (x : G ⧸ N) ^ 2 = 1 by
      rw [← QuotientGroup.mk_pow] at H
      exact (QuotientGroup.eq_one_iff _).1 H
    have hx' := (Subgroup.mem_lowerCentralSeries_succ_iff _ n x).1 hx
    refine Subgroup.closure_induction
      (p := fun (y : G) _ => ((y : G) : G ⧸ N) ^ 2 = 1) ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨a, ha, b, _, rfl⟩
      have c1 : ⁅a, b⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (n + 1) :=
        Subgroup.commutator_mem_commutator ha (Subgroup.mem_top b)
      have c2 := cen _ c1
      have c3 := cen _ (ih a ha) b
      set c : G ⧸ N := ((⁅a, b⁆ : G) : G ⧸ N) with hc
      have hab : (a : G ⧸ N) * b = c * (b * a) := by
        rw [hc, commutatorElement_def]
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        group
      rw [QuotientGroup.mk_pow] at c3
      have e : ((a : G ⧸ N) ^ 2) * b = c ^ 2 * (b * (a : G ⧸ N) ^ 2) := by
        calc ((a : G ⧸ N) ^ 2) * b = a * (a * b) := by rw [pow_two, mul_assoc]
          _ = (a * c) * (b * a) := by rw [hab, mul_assoc]
          _ = c * (a * b) * a := by rw [← c2 a]; simp only [mul_assoc]
          _ = c ^ 2 * (b * (a : G ⧸ N) ^ 2) := by rw [hab, pow_two, pow_two]; simp only [mul_assoc]
      rw [c3] at e
      exact (mul_eq_right.1 e.symm)
    · simp
    · intro a b ha _ h1 h3
      have c2 := cen a ((Subgroup.mem_lowerCentralSeries_succ_iff _ n a).2 ha) b
      rw [QuotientGroup.mk_mul, pow_two]
      calc (a : G ⧸ N) * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
        _ = (a : G ⧸ N) ^ 2 * (b : G ⧸ N) ^ 2 := by
          rw [← c2, pow_two, pow_two]; simp only [mul_assoc]
        _ = 1 := by rw [h1, h3, one_mul]
    · intro a _ h1
      rw [QuotientGroup.mk_inv, inv_pow, h1, inv_one]

lemma lcs_finite {G : Type} [Group G] [Group.FG G] (h : ∀ x : G, x ^ 2 ∈ commutator G) :
    hasFiniteIndexLowerCentralSeries G := by
  intro n
  induction n with
  | zero => rw [Subgroup.lowerCentralSeries_zero]; infer_instance
  | succ n ih =>
    set A := (⊤ : Subgroup G).lowerCentralSeries n with hA
    set B := (⊤ : Subgroup G).lowerCentralSeries (n + 1) with hB
    have hBA : B ≤ A := Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ n)
    have : Group.FG A := Subgroup.fg_of_index_ne_zero A
    have sq : ∀ q : A ⧸ B.subgroupOf A, q * q = 1 := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      have := lcs_sq h n x x.2
      rwa [pow_two] at this
    letI : CommGroup (A ⧸ B.subgroupOf A) :=
      { (inferInstance : Group (A ⧸ B.subgroupOf A)) with
        mul_comm := by
          intro a b
          have h1 := sq (a * b)
          have ha := inv_eq_of_mul_eq_one_left (sq a)
          have hb := inv_eq_of_mul_eq_one_left (sq b)
          have h3 := inv_eq_of_mul_eq_one_left h1
          rw [mul_inv_rev, ha, hb] at h3
          exact h3.symm }
    have fin : Finite (A ⧸ B.subgroupOf A) := CommGroup.finite_of_fg_isMulTorsion _ (by
      intro q
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by rw [pow_two]; exact sq q⟩)
    have h1 : B.relIndex A ≠ 0 := by
      have : (B.subgroupOf A).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      exact this.index_ne_zero
    refine ⟨?_⟩
    rw [← Subgroup.relIndex_mul_index hBA]
    exact mul_ne_zero h1 ih.index_ne_zero

lemma Kel_lcs {R : Type} [Ring R] (ε : R →+* ZMod 2) (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R)) :
    hasFiniteIndexLowerCentralSeries (Kel ε) := by
  have := Kel_fg ε h2 hgen
  exact lcs_finite (Kel_sq ε h2)

end LCS

section E
open scoped commutatorElement
variable {R : Type} [Ring R] (ε : R →+* ZMod 2)

/-- If `M` is normalised by `Kel ε` and contains all `el i j x` for one nonzero `x ∈ J`, then
it contains all `el i j r`, `r ∈ Jp c`. -/
lemma normal_contains (hL : ∀ F : Finset R, Nonempty (Level R ε F)) (x : R) (hx : x ≠ 0)
    (hxe : ε x = 0) :
    ∃ c, ∀ M : Subgroup (M3 R)ˣ, (∀ k ∈ Kel ε, ∀ g ∈ M, k * g * k⁻¹ ∈ M) →
      (∀ i j h, el i j h x ∈ M) → ∀ i j h, ∀ r ∈ Jp ε c, el i j h r ∈ M := by
  obtain ⟨c, hc⟩ := ideal_contains ε hL x hx
  refine ⟨c, fun M hM hxM => ?_⟩
  let S : AddSubgroup R :=
    { carrier := {s | ε s = 0 ∧ ∀ i j h, el i j h s ∈ M}
      zero_mem' := ⟨by simp, fun i j h => by rw [el_zero]; exact one_mem _⟩
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨by simp [ha, hb], fun i j h => by rw [← el_mul]; exact mul_mem (ha' _ _ _) (hb' _ _ _)⟩
      neg_mem' := by
        rintro a ⟨ha, ha'⟩
        exact ⟨by simp [ha], fun i j h => by rw [← el_inv]; exact inv_mem (ha' _ _ _)⟩ }
  have hS := hc S ?_ ?_ ⟨hxe, hxM⟩
  · intro i j h r hr
    exact (hS hr).2 i j h
  · have key : ∀ r, ε r = 0 → ∀ s ∈ S, r * s ∈ S := by
      intro r hr s hs
      refine ⟨by simp [hr], fun i j h => ?_⟩
      obtain ⟨k, hik, hkj⟩ := third i j h
      rw [← el_comm i k j hik hkj h, commutatorElement_def]
      exact mul_mem (hM _ (el_mem_Kel ε _ _ _ _ hr) _ (hs.2 _ _ _)) (inv_mem (hs.2 _ _ _))
    intro r s hs
    rcases zmod2_cases (ε r) with h | h
    · exact key r h s hs
    · have := add_mem (key (r - 1) (by simp [h]) s hs) hs
      rwa [sub_mul, one_mul, sub_add_cancel] at this
  · have key : ∀ r, ε r = 0 → ∀ s ∈ S, s * r ∈ S := by
      intro r hr s hs
      refine ⟨by simp [hr], fun i j h => ?_⟩
      obtain ⟨k, hik, hkj⟩ := third i j h
      rw [← el_comm i k j hik hkj h, commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc (el k j hkj r)]
      exact mul_mem (hs.2 _ _ _) (hM _ (el_mem_Kel ε _ _ _ _ hr) _ (inv_mem (hs.2 _ _ _)))
    intro r s hs
    rcases zmod2_cases (ε r) with h | h
    · exact key r h s hs
    · have := add_mem (key (r - 1) (by simp [h]) s hs) hs
      rwa [mul_sub, mul_one, sub_add_cancel] at this

/-- a finite-index subgroup of `Kel ε` contains `el i j (Jp c)` -/
lemma finite_index_contains [Infinite R] (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (hL : ∀ F : Finset R, Nonempty (Level R ε F)) (K0 : Subgroup (M3 R)ˣ)
    (hK : K0.relIndex (Kel ε) ≠ 0) :
    ∃ c, 1 ≤ c ∧ ∀ i j h, ∀ r ∈ Jp ε c, el i j h r ∈ K0 := by
  have hfin : (K0.subgroupOf (Kel ε)).FiniteIndex := ⟨hK⟩
  obtain ⟨M', hM'n, hM'f, hM'le⟩ : ∃ M' : Subgroup (Kel ε), M'.Normal ∧ M'.FiniteIndex ∧
      M' ≤ K0.subgroupOf (Kel ε) :=
    ⟨_, inferInstance, inferInstance, Subgroup.normalCore_le _⟩
  have : Finite (Kel ε ⧸ M') := Subgroup.finite_quotient_of_finiteIndex
  have := Jp_infinite ε h2 hgen 1
  obtain ⟨r, s, hrs, hf⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun (r : Jp ε 1) (q : {q : Fin 3 × Fin 3 // q.1 ≠ q.2}) =>
      (QuotientGroup.mk (elK ε q.1.1 q.1.2 q.2 r) : Kel ε ⧸ M'))
  have hf' : ∀ i j h, (elK ε i j h r)⁻¹ * elK ε i j h s ∈ M' := fun i j h =>
    QuotientGroup.eq.1 (congrFun hf ⟨(i, j), h⟩)
  have hMK : M'.map (Kel ε).subtype ≤ K0 := by
    rintro _ ⟨k, hk, rfl⟩
    exact hM'le hk
  have hx : (-(r : R) + s) ≠ 0 := by
    intro h
    exact hrs (Subtype.ext (neg_add_eq_zero.1 h))
  have hr0 := (mem_Jp_one ε _).1 r.2
  have hs0 := (mem_Jp_one ε _).1 s.2
  obtain ⟨c, hc⟩ := normal_contains ε hL (-(r : R) + s) hx (by simp [hr0, hs0])
  have h1 : ∀ k ∈ Kel ε, ∀ g ∈ M'.map (Kel ε).subtype, k * g * k⁻¹ ∈ M'.map (Kel ε).subtype := by
    rintro k hk _ ⟨g, hg, rfl⟩
    exact ⟨_, hM'n.conj_mem g hg ⟨k, hk⟩, by simp⟩
  have h3 : ∀ i j h, el i j h (-(r : R) + s) ∈ M'.map (Kel ε).subtype := by
    intro i j h
    refine ⟨_, hf' i j h, ?_⟩
    rw [← el_mul, ← el_inv, map_mul, map_inv]
    rfl
  exact ⟨c + 1, by omega, fun i j h r hr => hMK (hc _ h1 h3 i j h r (Jp_succ_le ε c hr))⟩

end E

section F1
open scoped commutatorElement

/-- commutator of two square-zero transvections whose product one way vanishes -/
lemma map_inv_unit {S B : Type} [Ring S] [Ring B] (Φ : S →+* B) (k : Sˣ) (X : B)
    (h : Φ k = 1 + X) (hX : X * X = 0) : Φ (k⁻¹ : Sˣ) = 1 - X := by
  have h1 : Φ (k⁻¹ : Sˣ) * Φ k = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have h2 : (1 + X) * (1 - X) = 1 := by
    rw [mul_sub, mul_one, add_mul, one_mul, hX, add_zero, add_sub_cancel_right]
  calc Φ (k⁻¹ : Sˣ) = Φ (k⁻¹ : Sˣ) * ((1 + X) * (1 - X)) := by rw [h2, mul_one]
    _ = 1 - X := by rw [← mul_assoc, ← h, h1, one_mul]

lemma map_comm_unit {S B : Type} [Ring S] [Ring B] (Φ : S →+* B) (k l : Sˣ) (X Y : B)
    (hk : Φ k = 1 + X) (hl : Φ l = 1 + Y) (hX : X * X = 0) (hY : Y * Y = 0) (hYX : Y * X = 0) :
    Φ (⁅k, l⁆ : Sˣ) = 1 + X * Y := by
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul,
    hk, hl, map_inv_unit Φ k X hk hX, map_inv_unit Φ l Y hl hY]
  have e : (1 + X) * (1 + Y) * (1 - X) * (1 - Y) = 1 + X * Y - X * X - X * X * Y * 0
      - Y * X + Y * X * Y - Y * Y + X * X * Y - X * (Y * X) + X * (Y * X) * Y - X * (Y * Y) := by
    noncomm_ring
  rw [e, hX, hY, hYX]
  simp

variable {I : Type} [Fintype I] [DecidableEq I] {A : Type} [Ring A]

lemma lin_exists (G : Finset I) (hG : 4 ≤ G.card) (f : Fin 3 → I → ZMod 2) :
    ∃ w : I → ZMod 2, (∃ p ∈ G, w p = 1) ∧ ∀ i, ∑ q, w q * f i q = 0 := by
  classical
  let φ := Matrix.mulVecLin (Matrix.of fun (i : Fin 3) (q : G) => f i q)
  have hker : LinearMap.ker φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hker
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hx0
  refine ⟨fun q => if h : q ∈ G then x ⟨q, h⟩ else 0, ⟨p, p.2, ?_⟩, fun i => ?_⟩
  · simp only [p.2, dif_pos]
    exact (zmod2_cases _).resolve_left hp
  · have h1 := congrFun (LinearMap.mem_ker.1 hx) i
    rw [← Finset.sum_subset (Finset.subset_univ G) (by intro q _ hq; simp [hq]),
      ← Finset.sum_coe_sort G]
    simp only [φ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [mul_comm]

/-- the matrix `e_v l w` with `w` a row over `F_2` -/
def rho (κ : ZMod 2 →+* A) (v : I) (l : A) (w : I → ZMod 2) : Matrix I I A :=
  Matrix.of fun p q => if p = v then l * κ (w q) else 0

lemma rho_mul (κ : ZMod 2 →+* A) (v v' : I) (l l' : A) (w w' : I → ZMod 2) (M : Matrix I I A)
    (β : ZMod 2) (h : ∑ q, κ (w q) * M q v' = κ β) :
    rho κ v l w * M * rho κ v' l' w' = rho κ v (l * κ β * l') w' := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single v']
  · rw [Matrix.mul_apply]
    by_cases hp : p = v
    · simp only [rho, Matrix.of_apply, hp, if_true]
      rw [← h, Finset.mul_sum]
      simp only [mul_assoc]
    · simp [rho, hp]
  · intro b _ hb
    simp [rho, hb]
  · simp

lemma rho_zero (κ : ZMod 2 →+* A) (v : I) (w : I → ZMod 2) : rho κ v 0 w = 0 := by
  ext p q; simp [rho]

lemma rho_mul0 (κ : ZMod 2 →+* A) (v v' : I) (l l' : A) (w w' : I → ZMod 2) (M : Matrix I I A)
    (h : ∑ q, κ (w q) * M q v' = 0) :
    rho κ v l w * M * rho κ v' l' w' = 0 := by
  rw [rho_mul κ v v' l l' w w' M 0 (by rw [h, map_zero]), map_zero, mul_zero, zero_mul, rho_zero]

lemma rho_mul1 (κ : ZMod 2 →+* A) (v v' : I) (l l' : A) (w w' : I → ZMod 2) :
    rho κ v l w * rho κ v' l' w' = rho κ v (l * κ (w v') * l') w' := by
  have := rho_mul κ v v' l l' w w' 1 (w v') (by simp [Matrix.one_apply])
  rwa [mul_one] at this

lemma rho_mul10 (κ : ZMod 2 →+* A) (v v' : I) (l l' : A) (w w' : I → ZMod 2) (h : w v' = 0) :
    rho κ v l w * rho κ v' l' w' = 0 := by
  rw [rho_mul1, h, map_zero, mul_zero, zero_mul, rho_zero]

lemma rho_single (κ : ZMod 2 →+* A) (v t : I) (l : A) :
    rho κ v l (Pi.single t 1) = Matrix.single v t l := by
  ext p q
  by_cases hp : p = v <;> by_cases hq : q = t
  · simp [rho, hp, hq]
  · simp [rho, hp, hq, Matrix.single_apply, Ne.symm hq]
  · simp [rho, hp, Matrix.single_apply, Ne.symm hp]
  · simp [rho, hp, Matrix.single_apply, Ne.symm hp]

/-- a family closed under products containing the elementary matrices contains `1 + e_v l w` -/
lemma rho_mem (κ : ZMod 2 →+* A) (T : Matrix I I A → Prop) (h1 : T 1)
    (hmul : ∀ X Y, T X → T Y → T (X * Y)) (v : I) (l : A)
    (he : ∀ q, q ≠ v → T (1 + Matrix.single v q l)) (w : I → ZMod 2) (hw : w v = 0) :
    T (1 + rho κ v l w) := by
  have key : ∀ s : Finset I, T (1 + ∑ q ∈ s, Matrix.single v q (l * κ (w q))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert q s hq ih =>
      rw [Finset.sum_insert hq]
      rcases zmod2_cases (w q) with h | h
      · simpa [h] using ih
      · have hqv : q ≠ v := by
          rintro rfl
          rw [hw] at h
          exact zero_ne_one h
        have := hmul _ _ ih (he q hqv)
        have z : (∑ q ∈ s, Matrix.single v q (l * κ (w q))) * Matrix.single v q l = 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr : r = v
          · rw [hr, hw, map_zero, mul_zero, Matrix.single_zero, zero_mul]
          · exact Matrix.single_mul_single_of_ne _ _ _ _ hr _
        rw [mul_add, mul_one, add_mul, one_mul, z, add_zero] at this
        rw [h, map_one, mul_one]
        convert this using 1
        abel
  convert key Finset.univ using 2
  ext p q
  rw [Matrix.sum_apply, Finset.sum_eq_single q]
  · by_cases hp : p = v
    · simp [rho, hp]
    · simp [rho, hp, Matrix.single_apply, Ne.symm hp]
  · intro b _ hb
    simp [Matrix.single_apply, hb]
  · simp

end F1

section F2
open scoped commutatorElement
variable {R : Type} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [Ring A]

/-- `M_3(R) → M_{3×ι}(A)` -/
def PhiM (θ : R →+* Matrix ι ι A) : M3 R →+* Matrix (Fin 3 × ι) (Fin 3 × ι) A :=
  (Matrix.compRingEquiv (Fin 3) ι A).toRingHom.comp θ.mapMatrix

lemma PhiM_apply (θ : R →+* Matrix ι ι A) (M : M3 R) (i j : Fin 3) (a b : ι) :
    PhiM θ M (i, a) (j, b) = θ (M i j) a b := rfl

lemma PhiM_el (θ : R →+* Matrix ι ι A) (i j : Fin 3) (h : i ≠ j) (r : R) (a b : ι) (l : A)
    (hr : θ r = Matrix.single a b l) :
    PhiM θ (el i j h r : (M3 R)ˣ) = 1 + Matrix.single (i, a) (j, b) l := by
  rw [el_val, map_add, map_one]
  congr 1
  ext ⟨i', a'⟩ ⟨j', b'⟩
  rw [PhiM_apply]
  by_cases h1 : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hr, Matrix.single_apply]
  · rw [Matrix.single_apply, if_neg h1, map_zero, Matrix.single_apply, if_neg]
    · rfl
    · rintro ⟨h2, h3⟩
      exact h1 ⟨congrArg Prod.fst h2, congrArg Prod.fst h3⟩

/-- the deep scalars: `Q` gives elementary matrices over `ι` inside `Jp c0` -/
def Qs (ε : R →+* ZMod 2) (θ : R →+* Matrix ι ι A) (L : AddSubgroup A) (c0 : ℕ) : AddSubgroup A where
  carrier := {l | l ∈ L ∧ ∀ a b, ∃ r ∈ Jp ε c0, θ r = Matrix.single a b l}
  zero_mem' := ⟨zero_mem _, fun a b => ⟨0, zero_mem _, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨add_mem hx hy, fun a b => ?_⟩
    obtain ⟨r, hr, h1⟩ := hx' a b
    obtain ⟨s, hs, h2⟩ := hy' a b
    exact ⟨r + s, add_mem hr hs, by rw [map_add, h1, h2, Matrix.single_add]⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨neg_mem hx, fun a b => ?_⟩
    obtain ⟨r, hr, h1⟩ := hx' a b
    exact ⟨-r, neg_mem hr, by rw [map_neg, h1, Matrix.single_neg]⟩

lemma Qs_entry (ε : R →+* ZMod 2) (θ : R →+* Matrix ι ι A) (L : AddSubgroup A)
    (hl : ∀ a, ∀ l ∈ L, a * l ∈ L)
    (full : ∀ M : Matrix ι ι A, (∀ u v, M u v ∈ L) → ∃ r, ε r = 0 ∧ θ r = M) (c c0 : ℕ)
    (deep : ∀ r ∈ Jp ε c, ∀ u v, θ r u v ∈ L) :
    ∀ r ∈ Jp ε (c + (c0 + c)), ∀ a b, θ r a b ∈ Qs ε θ L c0 := by
  intro r hr a b
  let E : R →+ A :=
    { toFun := fun r => θ r a b
      map_zero' := by simp
      map_add' := by intro x y; simp }
  refine Jp_add_le ε c (c0 + c) ((Qs ε θ L c0).comap E) ?_ hr
  intro x hx y hy
  refine Jp_add_le ε c0 c (((Qs ε θ L c0).comap E).comap (AddMonoidHom.mulLeft x)) ?_ hy
  intro z hz w hw
  change θ (x * (z * w)) a b ∈ Qs ε θ L c0
  constructor
  · rw [← mul_assoc, map_mul, Matrix.mul_apply]
    exact sum_mem fun i _ => hl _ _ (deep w hw _ _)
  · intro a' b'
    obtain ⟨s, _, hs⟩ := full (Matrix.single a' a 1 * θ x) (by
      intro u v
      by_cases hu : u = a'
      · subst hu; simpa using deep x hx a v
      · rw [Matrix.single_mul_apply_of_ne (h := hu)]; exact zero_mem _)
    obtain ⟨t, _, ht⟩ := full (θ w * Matrix.single b b' 1) (by
      intro u v
      by_cases hv : v = b'
      · subst hv; simpa using deep w hw u b
      · rw [Matrix.mul_single_apply_of_ne (hbj := hv)]; exact zero_mem _)
    refine ⟨s * z * t, Jp_mul_right ε c0 _ _ (Jp_mul_left ε c0 _ _ hz), ?_⟩
    rw [map_mul, map_mul, hs, ht]
    have := Matrix.single_mul_mul_single a' a b b' (1 : A) (θ (x * (z * w))) 1
    rw [one_mul, mul_one] at this
    rw [← this, map_mul, map_mul]
    simp only [Matrix.mul_assoc]

/-- no element of `L` is killed by `Q` -/
lemma Qs_faithful (ε : R →+* ZMod 2) (θ : R →+* Matrix ι ι A) (θinj : Function.Injective θ)
    (L : AddSubgroup A) (hl : ∀ a, ∀ l ∈ L, a * l ∈ L)
    (full : ∀ M : Matrix ι ι A, (∀ u v, M u v ∈ L) → ∃ r, ε r = 0 ∧ θ r = M) (c c0 : ℕ)
    (deep : ∀ r ∈ Jp ε c, ∀ u v, θ r u v ∈ L)
    (hf : ∀ c x, (∀ j ∈ Jp ε c, x * j = 0) → x = 0) (a : ι) (m : A) (hm : m ∈ L) (hm0 : m ≠ 0) :
    ∃ l ∈ Qs ε θ L c0, m * l ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, _, hx⟩ := full (Matrix.single a a m) (by
    intro u v
    rw [Matrix.single_apply]
    split_ifs
    · exact hm
    · exact zero_mem _)
  have hx0 : x = 0 := hf (c + (c0 + c)) x (by
    intro j hj
    apply θinj
    rw [map_mul, map_zero, hx]
    ext u v
    by_cases hu : u = a
    · subst hu
      rw [Matrix.single_mul_apply_same]
      exact hcon _ (Qs_entry ε θ L hl full c c0 deep j hj u v)
    · rw [Matrix.single_mul_apply_of_ne (h := hu)]; rfl)
  rw [hx0, map_zero] at hx
  have := congrFun (congrFun hx a) a
  simp at this
  exact hm0 this.symm

lemma Qs_ne (ε : R →+* ZMod 2) (θ : R →+* Matrix ι ι A) (θinj : Function.Injective θ)
    (L : AddSubgroup A) (hl : ∀ a, ∀ l ∈ L, a * l ∈ L)
    (full : ∀ M : Matrix ι ι A, (∀ u v, M u v ∈ L) → ∃ r, ε r = 0 ∧ θ r = M) (c c0 : ℕ)
    (deep : ∀ r ∈ Jp ε c, ∀ u v, θ r u v ∈ L)
    (hne : ∀ c, ∃ r ∈ Jp ε c, r ≠ 0) : ∃ l ∈ Qs ε θ L c0, l ≠ 0 := by
  obtain ⟨r, hr, hr0⟩ := hne (c + (c0 + c))
  by_contra hcon
  push Not at hcon
  apply hr0
  apply θinj
  rw [map_zero]
  ext u v
  exact hcon _ (Qs_entry ε θ L hl full c c0 deep r hr u v)

/-- elementary matrices over `Fin 3 × ι` with entry in `Q * Q` come from `H` -/
lemma elem_mem (ε : R →+* ZMod 2) (θ : R →+* Matrix ι ι A) (L : AddSubgroup A) (c0 : ℕ)
    (H : Subgroup (M3 R)ˣ) (hH : ∀ i j h, ∀ r ∈ Jp ε c0, el i j h r ∈ H)
    (l₁ l₂ : A) (h₁ : l₁ ∈ Qs ε θ L c0) (h₂ : l₂ ∈ Qs ε θ L c0) (p q : Fin 3 × ι) (hpq : p ≠ q) :
    ∃ k ∈ H, PhiM θ (k : (M3 R)ˣ) = 1 + Matrix.single p q (l₁ * l₂) := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  obtain ⟨r₁, hr₁, e₁⟩ := h₁.2 a a
  obtain ⟨r₂, hr₂, e₂⟩ := h₂.2 a b
  by_cases hij : i = j
  · subst hij
    have hab : a ≠ b := fun h => hpq (by rw [h])
    obtain ⟨k, hik⟩ := (by decide : ∀ i : Fin 3, ∃ k, i ≠ k) i
    refine ⟨⁅el i k hik r₁, el k i hik.symm r₂⁆, ?_, ?_⟩
    · rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem (hH _ _ _ _ hr₁) (hH _ _ _ _ hr₂))
        (inv_mem (hH _ _ _ _ hr₁))) (inv_mem (hH _ _ _ _ hr₂))
    · rw [map_comm_unit (PhiM θ) _ _ _ _ (PhiM_el θ i k hik r₁ a a l₁ e₁)
        (PhiM_el θ k i hik.symm r₂ a b l₂ e₂)]
      · rw [Matrix.single_mul_single_same]
      · exact Matrix.single_mul_single_of_ne _ _ _ _ (by simp [hik.symm]) _
      · exact Matrix.single_mul_single_of_ne _ _ _ _ (by simp [hik]) _
      · exact Matrix.single_mul_single_of_ne _ _ _ _ (by simp [hab.symm]) _
  · refine ⟨el i j hij (r₁ * r₂), hH _ _ _ _ (Jp_mul_left ε c0 _ _ hr₂), PhiM_el θ i j hij _ a b _ ?_⟩
    rw [map_mul, e₁, e₂, Matrix.single_mul_single_same]

end F2

section F3
open scoped commutatorElement
variable {R : Type} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [Ring A]

lemma lift01 {I : Type} (κ : ZMod 2 →+* A) (f : I → A) (h : ∀ q, f q = 0 ∨ f q = 1) :
    ∃ u : I → ZMod 2, ∀ q, κ (u q) = f q := by
  have : ∀ q, ∃ x, κ x = f q := by
    intro q
    rcases h q with h | h
    · exact ⟨0, by rw [h, map_zero]⟩
    · exact ⟨1, by rw [h, map_one]⟩
  choose u hu using this
  exact ⟨u, hu⟩

lemma PhiM_injective (θ : R →+* Matrix ι ι A) (θinj : Function.Injective θ) :
    Function.Injective (PhiM θ) := by
  intro M M' h
  ext i j
  apply θinj
  ext a b
  exact congrFun (congrFun h (i, a)) (j, b)

/-- the main computation: a nontrivial `g ∈ N` produces a nontrivial elementary unit in `N` -/
lemma exists_el_mem (ε : R →+* ZMod 2) (h2 : (2 : R) = 0)
    (θ : R →+* Matrix ι ι A) (θinj : Function.Injective θ)
    (L : AddSubgroup A) (hl : ∀ a, ∀ l ∈ L, a * l ∈ L)
    (full : ∀ M : Matrix ι ι A, (∀ u v, M u v ∈ L) → ∃ r, ε r = 0 ∧ θ r = M) (c c0 : ℕ)
    (deep : ∀ r ∈ Jp ε c, ∀ u v, θ r u v ∈ L)
    (hf : ∀ c x, (∀ j ∈ Jp ε c, x * j = 0) → x = 0)
    (hne : ∀ c, ∃ r ∈ Jp ε c, r ≠ 0)
    (N H : Subgroup (M3 R)ˣ) (hH : ∀ i j h, ∀ r ∈ Jp ε c0, el i j h r ∈ H)
    (hHN : ∀ k ∈ H, ∀ n ∈ N, k * n * k⁻¹ ∈ N)
    (good : Finset ι) (hgood : 8 ≤ good.card) (g : (M3 R)ˣ) (hg : g ∈ N)
    (gc : ∀ i j, ∀ v ∈ good, ∀ u, θ ((g : M3 R) i j) u v = 0 ∨ θ ((g : M3 R) i j) u v = 1)
    (gc' : ∀ i j, ∀ v ∈ good, ∀ u, θ (((g⁻¹ : (M3 R)ˣ) : M3 R) i j) u v = 0 ∨
      θ (((g⁻¹ : (M3 R)ˣ) : M3 R) i j) u v = 1)
    (nz : ∃ i j u, ∃ v ∈ good, θ (((g : M3 R) - 1) i j) u v = 1) :
    ∃ i j h x, x ≠ 0 ∧ ε x = 0 ∧ el i j h x ∈ N := by
  classical
  obtain ⟨i0, j0, u0, v0, hv0, hnz⟩ := nz
  -- membership of commutators
  have cNH : ∀ n ∈ N, ∀ k ∈ H, ⁅n, k⁆ ∈ N := by
    intro n hn k hk
    rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc k]
    exact mul_mem hn (hHN k hk _ (inv_mem hn))
  have cHN : ∀ n ∈ N, ∀ k ∈ H, ⁅k, n⁆ ∈ N := by
    intro n hn k hk
    rw [commutatorElement_def]
    exact mul_mem (hHN k hk n hn) (inv_mem hn)
  -- characteristic two
  have h1A : (1 : A) ≠ 0 := by
    intro h
    obtain ⟨r, _, hr0⟩ := hne 0
    apply hr0
    apply θinj
    ext a b
    rw [← mul_one (θ r a b), ← mul_one (θ 0 a b), h, mul_zero, mul_zero]
  have h2A : (2 : A) = 0 := by
    have h3 : θ 2 = 0 := by rw [h2, map_zero]
    have h4 : θ 2 = 1 + 1 := by rw [← one_add_one_eq_two, map_add, map_one]
    have := congrFun (congrFun (h4.symm.trans h3) v0) v0
    rw [Matrix.add_apply, Matrix.one_apply_eq, one_add_one_eq_two] at this
    exact this
  have : CharP A 2 := CharTwo.of_one_ne_zero_of_two_eq_zero h1A h2A
  let κ : ZMod 2 →+* A := ZMod.castHom (dvd_refl 2) A
  have hneg : (-1 : A) = 1 := by
    rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2A]
  -- deep scalars
  obtain ⟨q1, hq1, hq10⟩ := Qs_ne ε θ θinj L hl full c c0 deep hne
  have fa := Qs_faithful ε θ θinj L hl full c c0 deep hf v0
  obtain ⟨q2, hq2, hq20⟩ := fa q1 hq1.1 hq10
  have step : ∀ m ∈ L, m ≠ 0 → ∃ p ∈ Qs ε θ L c0, ∃ q ∈ Qs ε θ L c0, m * (p * q) ≠ 0 := by
    intro m hm hm0
    obtain ⟨p, hp, h⟩ := fa m hm hm0
    obtain ⟨q, hq, h'⟩ := fa (m * p) (hl _ _ hp.1) h
    exact ⟨p, hp, q, hq, by rwa [← mul_assoc]⟩
  obtain ⟨q3, hq3, q4, hq4, hq40⟩ := step _ (hl _ _ hq2.1) hq20
  obtain ⟨q5, hq5, q6, hq6, hq60⟩ := step _ (hl _ _ (hl _ _ hq4.1)) hq40
  obtain ⟨q7, hq7, q8, hq8, hq80⟩ := step _ (hl _ _ (hl _ _ hq6.1)) hq60
  have el1 := elem_mem ε θ L c0 H hH q1 q2 hq1 hq2
  have el3 := elem_mem ε θ L c0 H hH q3 q4 hq3 hq4
  have el5 := elem_mem ε θ L c0 H hH q5 q6 hq5 hq6
  have el7 := elem_mem ε θ L c0 H hH q7 q8 hq7 hq8
  have hLl : q1 * q2 * (q3 * q4) * (q5 * q6) * (q7 * q8) ∈ L := hl _ _ (hl _ _ hq8.1)
  generalize q1 * q2 = l1 at *
  generalize q3 * q4 = l at *
  generalize q5 * q6 = l' at *
  generalize q7 * q8 = l2 at *
  let T : Matrix (Fin 3 × ι) (Fin 3 × ι) A → Prop := fun X => ∃ k ∈ H, PhiM θ (k : (M3 R)ˣ) = X
  have T1 : T 1 := ⟨1, one_mem _, by simp⟩
  have Tmul : ∀ X Y, T X → T Y → T (X * Y) := by
    rintro _ _ ⟨k, hk, rfl⟩ ⟨k', hk', rfl⟩
    exact ⟨k * k', mul_mem hk hk', by simp⟩
  set G := PhiM θ (g : M3 R) with hG
  set G' := PhiM θ ((g⁻¹ : (M3 R)ˣ) : M3 R) with hG'
  have GG' : G * G' = 1 := by rw [hG, hG', ← map_mul, Units.mul_inv, map_one]
  have G'G : G' * G = 1 := by rw [hG, hG', ← map_mul, Units.inv_mul, map_one]
  let v : Fin 3 × ι := (j0, v0)
  let s0 : Fin 3 × ι := (i0, u0)
  have hs0 : (G - 1) s0 v = 1 := by
    have : PhiM θ ((g : M3 R) - 1) s0 v = 1 := hnz
    rwa [map_sub, map_one] at this
  obtain ⟨u, hu⟩ := lift01 κ (fun q : Fin 3 × ι => G q v) (fun q => gc q.1 j0 v0 hv0 q.2)
  obtain ⟨u', hu'⟩ := lift01 κ (fun q : Fin 3 × ι => G' q v) (fun q => gc' q.1 j0 v0 hv0 q.2)
  obtain ⟨w, ⟨p, hpG, hwp⟩, hw⟩ := lin_exists ((Finset.univ : Finset (Fin 3)) ×ˢ good)
    (by rw [Finset.card_product]; simp; omega) ![Pi.single v 1, u, u']
  have hwv : w v = 0 := by simpa [Pi.single_apply] using hw 0
  have hwu : ∑ q, κ (w q) * G q v = 0 := by
    have := congrArg κ (hw 1)
    simpa [map_sum, hu] using this
  have hwu' : ∑ q, κ (w q) * G' q v = 0 := by
    have := congrArg κ (hw 2)
    simpa [map_sum, hu'] using this
  obtain ⟨f, hff⟩ := lift01 κ (fun q : Fin 3 × ι => G' q p)
    (fun q => gc' q.1 p.1 p.2 (Finset.mem_product.1 hpG).2 q.2)
  obtain ⟨β, hβ⟩ : ∃ β, ∑ q, κ (w q) * G' q p = κ β :=
    ⟨∑ q, w q * f q, by simp [map_sum, hff]⟩
  obtain ⟨y, ⟨t, _, hyt⟩, hy⟩ := lin_exists (Finset.univ : Finset (Fin 3 × ι))
    (by
      have := Finset.card_le_univ good
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      omega) ![Pi.single v 1, Pi.single p 1, u]
  have hyv : y v = 0 := by simpa [Pi.single_apply] using hy 0
  have hyp : y p = 0 := by simpa [Pi.single_apply] using hy 1
  have hyu : ∑ q, κ (y q) * G q v = 0 := by
    have := congrArg κ (hy 2)
    simpa [map_sum, hu] using this
  have hvp : v ≠ p := by
    intro h
    rw [h, hwp] at hwv
    exact one_ne_zero hwv
  -- step two
  obtain ⟨k2, hk2, ek2⟩ := rho_mem κ T T1 Tmul v l (fun q hq => el3 v q hq.symm) w hwv
  set X2 := rho κ v l w with hX2
  have X22 : X2 * X2 = 0 := rho_mul10 κ v v l l w w hwv
  have X2G : X2 * G' * X2 = 0 := rho_mul0 κ v v l l w w G' hwu'
  have X2G2 : X2 * G * X2 = 0 := rho_mul0 κ v v l l w w G hwu
  have e2 : PhiM θ (⁅g, k2⁆ : (M3 R)ˣ) = 1 + (G * X2 * G' - X2) := by
    rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, map_mul, map_mul,
      map_mul, ek2, map_inv_unit (PhiM θ) k2 X2 ek2 X22, ← hG, ← hG']
    have e : G * (1 + X2) * G' * (1 - X2) = G * G' + G * X2 * G' - G * G' * X2
        - G * (X2 * G' * X2) := by noncomm_ring
    rw [e, GG', X2G]
    noncomm_ring
  set Y := G * X2 * G' - X2 with hY
  have YY : Y * Y = 0 := by
    have e : Y * Y = G * X2 * (G' * G) * X2 * G' - G * (X2 * G' * X2) - (X2 * G * X2) * G'
        + X2 * X2 := by rw [hY]; noncomm_ring
    rw [e, G'G, X2G, X2G2, X22, mul_one, mul_assoc G X2 X2, X22]
    simp
  have hn2 : ⁅g, k2⁆ ∈ N := cNH g hg k2 hk2
  -- step three
  obtain ⟨k3, hk3, ek3⟩ := rho_mem κ T T1 Tmul p l' (fun q hq => el5 p q hq.symm) y hyp
  set X3 := rho κ p l' y with hX3
  have X33 : X3 * X3 = 0 := rho_mul10 κ p p l' l' y y hyp
  have X3Y : X3 * Y = 0 := by
    have e : X3 * Y = X3 * G * X2 * G' - X3 * X2 := by rw [hY]; noncomm_ring
    rw [e, hX3, hX2, rho_mul0 κ p v l' l y w G hyu, rho_mul10 κ p v l' l y w hyv]
    simp
  have hn3 : ⁅⁅g, k2⁆, k3⁆ ∈ N := cNH _ hn2 k3 hk3
  have e3 := map_comm_unit (PhiM θ) _ _ Y X3 e2 ek3 YY X33 X3Y
  set X4 := rho κ v (l * l') y with hX4
  obtain ⟨M, s, hMs, hM⟩ : ∃ M : Matrix (Fin 3 × ι) (Fin 3 × ι) A, ∃ s, M s v = 1 ∧
      Y * X3 = M * X4 := by
    have a1 : X2 * X3 = X4 := by
      rw [hX2, hX3, rho_mul1, hwp, map_one, mul_one]
    have a2 := rho_mul κ v p l l' w y G' β hβ
    have a3 : Y * X3 = G * (X2 * G' * X3) - X2 * X3 := by rw [hY]; noncomm_ring
    rcases zmod2_cases β with hb | hb
    · refine ⟨-1, v, by simp [hneg], ?_⟩
      rw [a3, a1, hX2, hX3, a2, hb, map_zero, mul_zero, zero_mul, rho_zero]
      simp
    · refine ⟨G - 1, s0, hs0, ?_⟩
      rw [a3, a1, hX2, hX3, a2, hb, map_one, mul_one, ← hX4, sub_mul, one_mul]
  have ZZ : (Y * X3) * (Y * X3) = 0 := by
    have : (Y * X3) * (Y * X3) = Y * (X3 * Y) * X3 := by noncomm_ring
    rw [this, X3Y]
    simp
  -- step four
  obtain ⟨a, has, hya⟩ : ∃ a, a ≠ s ∧ y a = 0 := by
    by_cases h : v = s
    · exact ⟨p, fun h' => hvp (h.trans h'.symm), hyp⟩
    · exact ⟨v, h, hyv⟩
  obtain ⟨k4, hk4, ek4⟩ := el1 a s has
  have hn4 := cHN _ hn3 k4 hk4
  have e4 := map_comm_unit (PhiM θ) k4 _ (Matrix.single a s l1) (Y * X3) ek4 e3
    (Matrix.single_mul_single_of_ne _ _ _ _ has.symm _) ZZ (by
      rw [hM, mul_assoc, ← rho_single κ, hX4, rho_mul10 κ v a _ _ _ _ hya, mul_zero])
  have b4 : Matrix.single a s l1 * (Y * X3) = rho κ a (l1 * (l * l')) y := by
    rw [hM, ← mul_assoc, ← rho_single κ, hX4, rho_mul κ a v l1 (l * l') _ y M 1 (by
      rw [Finset.sum_eq_single s]
      · simp [hMs]
      · intro b _ hb; simp [hb]
      · simp), map_one, mul_one]
  rw [b4] at e4
  -- step five
  obtain ⟨j, hja, hjt⟩ : ∃ j : Fin 3, a.1 ≠ j ∧ t.1 ≠ j :=
    (by decide : ∀ x z : Fin 3, ∃ j, x ≠ j ∧ z ≠ j) a.1 t.1
  have hbt : t ≠ (j, a.2) := fun h => hjt (congrArg Prod.fst h)
  have hba : a ≠ (j, a.2) := fun h => hja (congrArg Prod.fst h)
  obtain ⟨k5, hk5, ek5⟩ := el7 t (j, a.2) hbt
  have hn5 := cNH _ hn4 k5 hk5
  have e5 := map_comm_unit (PhiM θ) _ k5 _ _ e4 ek5 (rho_mul10 κ a a _ _ y y hya)
    (Matrix.single_mul_single_of_ne _ _ _ _ hbt.symm _) (by
      rw [← rho_single κ]
      exact rho_mul10 κ _ _ _ _ _ _ (by simp [Pi.single_apply, hba]))
  rw [← rho_single κ, rho_mul1, hyt, map_one, mul_one, rho_single] at e5
  have hm : l1 * (l * l') * l2 = l1 * l * l' * l2 := by simp only [mul_assoc]
  rw [hm] at e5
  obtain ⟨x, hx, hθx⟩ := full (Matrix.single a.2 a.2 (l1 * l * l' * l2)) (by
    intro u v
    rw [Matrix.single_apply]
    split_ifs
    · exact hLl
    · exact zero_mem _)
  refine ⟨a.1, j, hja, x, ?_, hx, ?_⟩
  · rintro rfl
    rw [map_zero] at hθx
    have := congrFun (congrFun hθx a.2) a.2
    simp at this
    exact hq80 this.symm
  · have := PhiM_el θ a.1 j hja x a.2 a.2 _ hθx
    have h6 := PhiM_injective θ θinj (this.trans e5.symm)
    rw [Units.ext h6]
    exact hn5

end F3

section F4
open scoped commutatorElement
variable {R : Type} [Ring R] (ε : R →+* ZMod 2)

lemma pairs_connected (Q : Fin 3 → Fin 3 → Prop)
    (hl : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → Q i j → Q k j)
    (hr : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → Q i j → Q i k) (i j a b : Fin 3) (hij : i ≠ j)
    (hab : a ≠ b) (h : Q i j) : Q a b := by
  by_cases haj : a = j
  · subst haj
    obtain ⟨k, hik, hka⟩ := third i a hij
    have h1 := hr i a k hij hik.symm hka h
    have h2 := hl i k a hik hij.symm hka.symm h1
    by_cases hbk : b = k
    · rw [hbk]; exact h2
    · exact hr a k b hka.symm hab.symm hbk h2
  · have h1 : Q a j := by
      by_cases hai : a = i
      · rw [hai]; exact h
      · exact hl i j a hij hai haj h
    by_cases hbj : b = j
    · rw [hbj]; exact h1
    · exact hr a j b haj hab.symm hbj h1

lemma spread [Infinite R] (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (hL : ∀ F : Finset R, Nonempty (Level R ε F))
    (N H : Subgroup (M3 R)ˣ) (c0 : ℕ) (hH : ∀ i j h, ∀ r ∈ Jp ε c0, el i j h r ∈ H)
    (hHN : ∀ k ∈ H, ∀ n ∈ N, k * n * k⁻¹ ∈ N)
    (h0 : ∃ i j h x, x ≠ 0 ∧ el i j h x ∈ N) :
    ∃ c, 1 ≤ c ∧ ∀ i j h, ∀ r ∈ Jp ε c, el i j h r ∈ N := by
  have mvR : ∀ i j k (hij : i ≠ j) (hik : i ≠ k) (_ : j ≠ k) x, el i j hij x ∈ N → ∀ q ∈ Jp ε c0,
      el i k hik (x * q) ∈ N := by
    intro i j k hij hik hjk x hx q hq
    rw [← el_comm i j k hij hjk hik, commutatorElement_def, mul_assoc, mul_assoc,
      ← mul_assoc (el j k hjk q)]
    exact mul_mem hx (hHN _ (hH _ _ _ _ hq) _ (inv_mem hx))
  have mvL : ∀ i j k (hij : i ≠ j) (hkj : k ≠ j) (_ : k ≠ i) x, el i j hij x ∈ N → ∀ q ∈ Jp ε c0,
      el k j hkj (q * x) ∈ N := by
    intro i j k hij hkj hki x hx q hq
    rw [← el_comm k i j hki hij hkj, commutatorElement_def]
    exact mul_mem (hHN _ (hH _ _ _ _ hq) _ hx) (inv_mem hx)
  have all : ∀ a b : Fin 3, a ≠ b → ∃ h x, x ≠ 0 ∧ el a b h x ∈ N := by
    intro a b hab
    obtain ⟨i, j, hij, h⟩ := h0
    refine pairs_connected (fun i j => ∃ h x, x ≠ 0 ∧ el i j h x ∈ N) ?_ ?_ i j a b hij hab ⟨hij, h⟩
    · rintro i j k _ hki hkj ⟨h, x, hx, hxN⟩
      by_contra hcon
      push Not at hcon
      exact hx (left_faithful ε h2 hgen hL c0 x (fun q hq => by
        by_contra h0
        exact hcon hkj _ h0 (mvL i j k h hkj hki x hxN q hq)))
    · rintro i j k _ hki hkj ⟨h, x, hx, hxN⟩
      by_contra hcon
      push Not at hcon
      exact hx (right_faithful ε h2 hgen hL c0 x (fun q hq => by
        by_contra h0
        exact hcon hki.symm _ h0 (mvR i j k h hki.symm hkj.symm x hxN q hq)))
  have one : ∀ p : {q : Fin 3 × Fin 3 // q.1 ≠ q.2}, ∃ c, ∀ r ∈ Jp ε c, el p.1.1 p.1.2 p.2 r ∈ N := by
    rintro ⟨⟨a, b⟩, hab⟩
    change a ≠ b at hab
    obtain ⟨k, hak, hkb⟩ := third a b hab
    obtain ⟨h, y, hy, hyN⟩ := all b k hkb.symm
    obtain ⟨d, hd⟩ := ideal_contains ε hL y hy
    let T : AddSubgroup R :=
      { carrier := {r | el a b hab r ∈ N}
        zero_mem' := by change el a b hab 0 ∈ N; rw [el_zero]; exact one_mem _
        add_mem' := by
          intro r s hr hs
          change el a b hab (r + s) ∈ N
          rw [← el_mul]; exact mul_mem hr hs
        neg_mem' := by
          intro r hr
          change el a b hab (-r) ∈ N
          rw [← el_inv]; exact inv_mem hr }
    let S : AddSubgroup R :=
      { carrier := {r | ∀ p ∈ Jp ε c0, ∀ q ∈ Jp ε c0, p * r * q ∈ T}
        zero_mem' := by intro p _ q _; simp
        add_mem' := by
          intro r s hr hs p hp q hq
          rw [mul_add, add_mul]; exact add_mem (hr p hp q hq) (hs p hp q hq)
        neg_mem' := by
          intro r hr p hp q hq
          rw [mul_neg, neg_mul]; exact neg_mem (hr p hp q hq) }
    have hS := hd S
      (by
        intro r s hs p hp q hq
        rw [← mul_assoc]; exact hs _ (Jp_mul_right ε c0 r p hp) q hq)
      (by
        intro r s hs p hp q hq
        rw [← mul_assoc, mul_assoc]; exact hs p hp _ (Jp_mul_left ε c0 r q hq))
      (by
        intro p hp q hq
        exact mvR a k b hak hab hkb _ (mvL b k a h hak hab y hyN p hp) q hq)
    refine ⟨c0 + (d + c0), fun r hr => ?_⟩
    refine Jp_add_le ε c0 (d + c0) T ?_ hr
    intro p hp z hz
    refine Jp_add_le ε d c0 (T.comap (AddMonoidHom.mulLeft p)) ?_ hz
    intro s hs q hq
    change p * (s * q) ∈ T
    rw [← mul_assoc]
    exact hS hs p hp q hq
  choose C hC using one
  refine ⟨∑ p, C p + 1, by omega, fun i j h r hr => hC ⟨(i, j), h⟩ r (Jp_antitone ε ?_ hr)⟩
  have := Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨(i, j), h⟩)
  omega

/-- **F**: a nontrivial subgroup normalised by a finite-index subgroup of `Kel ε` contains all
`el i j r`, `r ∈ Jp c`. -/
theorem normalised_contains [Infinite R] (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (hL : ∀ F : Finset R, Nonempty (Level R ε F))
    (N K0 : Subgroup (M3 R)ˣ) (hN : N ≠ ⊥) (hK : K0.relIndex (Kel ε) ≠ 0)
    (hKN : ∀ k ∈ K0, ∀ n ∈ N, k * n * k⁻¹ ∈ N) :
    ∃ c, 1 ≤ c ∧ ∀ i j h, ∀ r ∈ Jp ε c, el i j h r ∈ N := by
  classical
  obtain ⟨c0, _, hc0⟩ := finite_index_contains ε h2 hgen hL K0 hK
  refine spread ε h2 hgen hL N K0 c0 hc0 hKN ?_
  obtain ⟨g, hg, hg1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.1 hN).elim
    (fun g hg => (⟨g, g.2, fun h => hg (Subtype.ext h)⟩ : ∃ g : (M3 R)ˣ, g ∈ N ∧ g ≠ 1))
  obtain ⟨i, j, hij⟩ : ∃ i j, ((g : M3 R) - 1) i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hg1
    apply Units.ext
    rw [Units.val_one, ← sub_eq_zero]
    ext i j
    exact hcon i j
  let F : Finset R :=
    (Finset.univ.image fun p : Fin 3 × Fin 3 => (g : M3 R) p.1 p.2) ∪
    (Finset.univ.image fun p : Fin 3 × Fin 3 => ((g⁻¹ : (M3 R)ˣ) : M3 R) p.1 p.2) ∪
    {((g : M3 R) - 1) i j}
  obtain ⟨ℓ⟩ := hL F
  letI := ℓ.fι
  letI := ℓ.dι
  letI := ℓ.rA
  have F1 : ∀ i j, (g : M3 R) i j ∈ F := fun i j => Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
  have F2 : ∀ i j, ((g⁻¹ : (M3 R)ˣ) : M3 R) i j ∈ F := fun i j => Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
  have F3 : ((g : M3 R) - 1) i j ∈ F := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  obtain ⟨u, v, hv, huv⟩ := ℓ.nonzero _ F3 hij
  obtain ⟨a, b, hab, x, hx, _, hxN⟩ := exists_el_mem ε h2 ℓ.θ ℓ.θinj ℓ.L ℓ.Lmul_left ℓ.full ℓ.c c0
    ℓ.deep (right_faithful ε h2 hgen hL) (Jp_ne_bot ε h2 hgen) N K0 hc0 hKN ℓ.good ℓ.good_card g hg
    (fun i j v hv u => ℓ.good_col _ (F1 i j) v hv u)
    (fun i j v hv u => ℓ.good_col _ (F2 i j) v hv u) ⟨i, j, u, v, hv, huv⟩
  exact ⟨a, b, hab, x, hx, hxN⟩

end F4

section G1
variable {R : Type} [Ring R]

/-- a group generated by elements satisfying the Steinberg relations of rank 3 -/
structure St (G : Type) [Group G] (e : Fin 3 → Fin 3 → R → G) : Prop where
  add : ∀ i j, i ≠ j → ∀ r s, e i j (r + s) = e i j r * e i j s
  com : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ r s,
    e i j r * e j k s = e i k (r * s) * (e j k s * e i j r)
  row : ∀ i j k, i ≠ j → i ≠ k → ∀ r s, e i j r * e i k s = e i k s * e i j r
  col : ∀ i j k, i ≠ k → j ≠ k → ∀ r s, e i k r * e j k s = e j k s * e i k r
  gen : ∀ S : Subgroup G, (∀ i j r, i ≠ j → e i j r ∈ S) → ∀ x, x ∈ S

variable {G : Type} [Group G] {e : Fin 3 → Fin 3 → R → G}

lemma St.zero (h : St G e) (i j : Fin 3) (hij : i ≠ j) : e i j 0 = 1 := by
  have := h.add i j hij 0 0
  rw [add_zero] at this
  exact (mul_eq_left.1 this.symm)

lemma St.neg (h : St G e) (i j : Fin 3) (hij : i ≠ j) (r : R) : e i j (-r) = (e i j r)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.add i j hij, neg_add_cancel, h.zero i j hij]

/-- `e i j r` acting on `e j k s` -/
lemma St.conjL (h : St G e) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    e i j r * e j k s * (e i j r)⁻¹ = e i k (r * s) * e j k s := by
  rw [h.com i j k hij hjk hik]; group

/-- `e j k s` acting on `e i j r` -/
lemma St.conjR (h : St G e) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    e j k s * e i j r * (e j k s)⁻¹ = (e i k (r * s))⁻¹ * e i j r := by
  have := h.com i j k hij hjk hik r s
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, this]; group

/-- `x_ij(r) = [x_ik(r), x_kj(1)]`, general product form -/
lemma St.as_comm (h : St G e) (i k j : Fin 3) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (r s : R) :
    e i j (r * s) = e i k r * e k j s * (e i k r)⁻¹ * (e k j s)⁻¹ := by
  rw [h.com i k j hik hkj hij]; group

lemma St.map {G₂ : Type} [Group G₂] (h : St G e) (π : G →* G₂) (hπ : Function.Surjective π) :
    St G₂ (fun i j r => π (e i j r)) where
  add := by intro i j hij r s; rw [h.add i j hij, map_mul]
  com := by
    intro i j k h1 h2 h3 r s
    simp only [← map_mul]; rw [h.com i j k h1 h2 h3]
  row := by intro i j k h1 h2 r s; simp only [← map_mul]; rw [h.row i j k h1 h2]
  col := by intro i j k h1 h2 r s; simp only [← map_mul]; rw [h.col i j k h1 h2]
  gen := by
    intro S hS x
    obtain ⟨y, rfl⟩ := hπ x
    exact h.gen (S.comap π) (fun i j r hij => hS i j r hij) y

/-- the group generated by the `e j i r * e i j a * (e j i r)⁻¹`, `a ∈ I` -/
def VV (e : Fin 3 → Fin 3 → R → G) (I : AddSubgroup R) : Subgroup G :=
  Subgroup.closure {x | ∃ i j a r, i ≠ j ∧ a ∈ I ∧ x = e j i r * e i j a * (e j i r)⁻¹}

lemma VV_z (e : Fin 3 → Fin 3 → R → G) (I : AddSubgroup R) (i j : Fin 3) (hij : i ≠ j) (a r : R)
    (ha : a ∈ I) : e j i r * e i j a * (e j i r)⁻¹ ∈ VV e I :=
  Subgroup.subset_closure ⟨i, j, a, r, hij, ha, rfl⟩

lemma VV_e (h : St G e) (I : AddSubgroup R) (i j : Fin 3) (hij : i ≠ j) (a : R)
    (ha : a ∈ I) : e i j a ∈ VV e I := by
  have := VV_z e I i j hij a 0 ha
  rwa [h.zero j i hij.symm, one_mul, inv_one, mul_one] at this

/-- conjugating a deep generator by any generator stays in `VV` -/
lemma VV_conj_e (h : St G e) (I : AddSubgroup R) (hl : ∀ r, ∀ a ∈ I, r * a ∈ I)
    (hr : ∀ r, ∀ a ∈ I, a * r ∈ I) (p q i j : Fin 3) (hpq : p ≠ q) (hij : i ≠ j) (t a : R)
    (ha : a ∈ I) : e p q t * e i j a * (e p q t)⁻¹ ∈ VV e I := by
  by_cases h1 : q = i
  · subst h1
    by_cases h2 : p = j
    · subst h2; exact VV_z e I _ _ hij a t ha
    · rw [h.conjL p q j hpq hij h2]
      exact mul_mem (VV_e h I _ _ h2 _ (hl _ _ ha)) (VV_e h I _ _ hij _ ha)
  · by_cases h2 : p = j
    · subst h2
      rw [h.conjR i p q hij hpq (Ne.symm h1)]
      exact mul_mem (inv_mem (VV_e h I _ _ (Ne.symm h1) _ (hr _ _ ha))) (VV_e h I _ _ hij _ ha)
    · have : e p q t * e i j a = e i j a * e p q t := by
        by_cases h3 : p = i
        · subst h3; exact h.row p q j hpq hij t a
        · have h4 : q = j := by
            revert p q i j; decide +revert
          subst h4
          exact h.col p i q hpq hij t a
      rw [this, mul_inv_cancel_right]
      exact VV_e h I _ _ hij _ ha

lemma conj_mul_mem (V : Subgroup G) (g x y : G) (hx : g * x * g⁻¹ ∈ V) (hy : g * y * g⁻¹ ∈ V) :
    g * (x * y) * g⁻¹ ∈ V := by
  have := mul_mem hx hy
  convert this using 1
  group

lemma conj_inv_mem (V : Subgroup G) (g x : G) (hx : g * x * g⁻¹ ∈ V) :
    g * x⁻¹ * g⁻¹ ∈ V := by
  have := inv_mem hx
  convert this using 1
  group

end G1

section G2
variable {R : Type} [Ring R] {G : Type} [Group G] {e : Fin 3 → Fin 3 → R → G}

lemma six (i j k p q : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hpq : p ≠ q) :
    (p = j ∧ q = i) ∨ (p = i ∧ q = j) ∨ (p = i ∧ q = k) ∨ (p = j ∧ q = k) ∨
      (p = k ∧ q = i) ∨ (p = k ∧ q = j) := by
  revert i j k p q; decide

lemma VV_conj_hard (h : St G e) (I : AddSubgroup R) (hl : ∀ r, ∀ a ∈ I, r * a ∈ I)
    (hr : ∀ r, ∀ a ∈ I, a * r ∈ I) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b b' c : R) (hc : c ∈ I) :
    (e k i b * e k j b') * e j k c * (e k i b * e k j b')⁻¹ ∈ VV e I ∧
    (e k i b * e k j b') * e i k c * (e k i b * e k j b')⁻¹ ∈ VV e I := by
  constructor
  · have h1 := h.conjR j k i hjk hik.symm hij.symm c b
    have h2 := h.row k i j hik.symm hjk.symm b b'
    have : (e k i b * e k j b') * e j k c * (e k i b * e k j b')⁻¹ =
        e k j b' * (e k i b * e j k c * (e k i b)⁻¹) * (e k j b')⁻¹ := by
      rw [h2]; group
    rw [this, h1]
    exact conj_mul_mem _ _ _ _
      (conj_inv_mem _ _ _ (VV_conj_e h I hl hr k j j i hjk.symm hij.symm _ _ (hr _ _ hc)))
      (VV_conj_e h I hl hr k j j k hjk.symm hjk _ _ hc)
  · have h1 := h.conjR i k j hik hjk.symm hij c b'
    have : (e k i b * e k j b') * e i k c * (e k i b * e k j b')⁻¹ =
        e k i b * (e k j b' * e i k c * (e k j b')⁻¹) * (e k i b)⁻¹ := by
      group
    rw [this, h1]
    exact conj_mul_mem _ _ _ _
      (conj_inv_mem _ _ _ (VV_conj_e h I hl hr k i i j hik.symm hij _ _ (hr _ _ hc)))
      (VV_conj_e h I hl hr k i i k hik.symm hik _ _ hc)

/-- explicit form of the two factors of `x_ji(r) x_ij(a) x_ji(-r)` -/
lemma z_factors (h : St G e) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a d r : R) :
    e j i r * e i j (a * d) * (e j i r)⁻¹ =
      (e j k (r * a) * e i k a) * ((e k i (d * r))⁻¹ * e k j d) *
        (e j k (r * a) * e i k a)⁻¹ * ((e k i (d * r))⁻¹ * e k j d)⁻¹ := by
  rw [h.as_comm i k j hik hjk.symm hij a d, ← h.conjL j i k hij.symm hik hjk r a,
    ← h.conjR k j i hjk.symm hij.symm hik.symm d r]
  group

lemma VV_conj (h : St G e) (I : AddSubgroup R) (hl : ∀ r, ∀ a ∈ I, r * a ∈ I)
    (hr : ∀ r, ∀ a ∈ I, a * r ∈ I) (p q : Fin 3) (hpq : p ≠ q) (t : R) :
    ∀ x ∈ VV e I, e p q t * x * (e p q t)⁻¹ ∈ VV e I := by
  intro x hx
  refine Subgroup.closure_induction (p := fun x _ => e p q t * x * (e p q t)⁻¹ ∈ VV e I)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, j, a, r, hij, ha, rfl⟩
    obtain ⟨k, hik, hkj⟩ := third i j hij
    have hjk := hkj.symm
    rcases six i j k p q hij hik hjk hpq with h1 | h1 | h1 | h1 | h1 | h1 <;> obtain ⟨rfl, rfl⟩ := h1
    · have : e p q t * (e p q r * e q p a * (e p q r)⁻¹) * (e p q t)⁻¹ =
          e p q (t + r) * e q p a * (e p q (t + r))⁻¹ := by
        rw [h.add p q hpq]; group
      rw [this]
      exact VV_z e I _ _ hij _ _ ha
    · -- the hard case
      have hz := z_factors h p q k hij hik hjk a 1 r
      rw [mul_one, one_mul] at hz
      rw [hz]
      set A := e q k (r * a) * e p k a with hA
      set B := (e k p r)⁻¹ * e k q 1 with hB
      have hA' : e p q t * A * (e p q t)⁻¹ = e p k (t * (r * a)) * e q k (r * a) * e p k a := by
        have h1 := h.conjL p q k hpq hjk hik t (r * a)
        have h2 := h.row p q k hpq hik t a
        have : e p q t * A * (e p q t)⁻¹ = (e p q t * e q k (r * a) * (e p q t)⁻¹) *
            (e p q t * e p k a * (e p q t)⁻¹) := by rw [hA]; group
        rw [this, h1, h2, mul_inv_cancel_right]
      have hB' : e p q t * B * (e p q t)⁻¹ = e k p (-r) * e k q (r * t + 1) := by
        have h1 := h.conjR k p q hik.symm hpq hjk.symm r t
        have h2 := h.col p k q hpq hjk.symm t 1
        have : e p q t * B * (e p q t)⁻¹ = (e p q t * e k p r * (e p q t)⁻¹)⁻¹ *
            (e p q t * e k q 1 * (e p q t)⁻¹) := by rw [hB]; group
        rw [this, h1, h2, h.neg k p hik.symm, h.add k q hjk.symm]
        group
      have e0 : e p q t * (A * B * A⁻¹ * B⁻¹) * (e p q t)⁻¹ =
          (e p q t * A * (e p q t)⁻¹) * ((e p q t * B * (e p q t)⁻¹) * (e p q t * A * (e p q t)⁻¹)⁻¹ *
            (e p q t * B * (e p q t)⁻¹)⁻¹) := by group
      rw [e0, hA', hB']
      have ha1 : r * a ∈ I := hl _ _ ha
      have ha2 : t * (r * a) ∈ I := hl _ _ ha1
      refine mul_mem (mul_mem (mul_mem (VV_e h I _ _ hik _ ha2) (VV_e h I _ _ hjk _ ha1))
        (VV_e h I _ _ hik _ ha)) (conj_inv_mem _ _ _ ?_)
      exact conj_mul_mem _ _ _ _ (conj_mul_mem _ _ _ _
        (VV_conj_hard h I hl hr p q k hij hik hjk _ _ _ ha2).2
        (VV_conj_hard h I hl hr p q k hij hik hjk _ _ _ ha1).1)
        (VV_conj_hard h I hl hr p q k hij hik hjk _ _ _ ha).2
    · -- (i,k)
      have h1 := h.com j p q hij.symm hpq hjk r t
      have h2 := h.row j p q hij.symm hjk r (r * t)
      have h3 := h.row p q j hpq hij t a
      have h4 := h.conjR p j q hij hjk hpq a (-(r * t))
      have : e p q t * (e j p r * e p j a * (e j p r)⁻¹) * (e p q t)⁻¹ =
          e j p r * (e j q (-(r * t)) * e p j a * (e j q (-(r * t)))⁻¹) * (e j p r)⁻¹ := by
        have h5 : e p q t * e j p r = e j p r * (e j q (r * t))⁻¹ * e p q t := by
          have : e j p r * (e j q (r * t))⁻¹ = (e j q (r * t))⁻¹ * e j p r := by
            rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h2, mul_inv_cancel_right]
          rw [this, mul_assoc, h1]; group
        rw [h.neg j q hjk]
        calc e p q t * (e j p r * e p j a * (e j p r)⁻¹) * (e p q t)⁻¹
            = (e p q t * e j p r) * e p j a * (e p q t * e j p r)⁻¹ := by group
          _ = e j p r * (e j q (r * t))⁻¹ * (e p q t * e p j a) * (e p q t)⁻¹ * e j q (r * t)
              * (e j p r)⁻¹ := by rw [h5]; group
          _ = _ := by rw [h3]; group
      rw [this, h4]
      exact conj_mul_mem _ _ _ _
        (conj_inv_mem _ _ _ (VV_conj_e h I hl hr j p p q hij.symm hpq _ _ (hr _ _ ha)))
        (VV_conj_e h I hl hr j p p j hij.symm hij _ _ ha)
    · -- (j,k)
      have h2 := h.row p i q hij.symm hpq r t
      have h4 := h.conjR i p q hij hpq hik a t
      have : e p q t * (e p i r * e i p a * (e p i r)⁻¹) * (e p q t)⁻¹ =
          e p i r * (e p q t * e i p a * (e p q t)⁻¹) * (e p i r)⁻¹ := by
        calc e p q t * (e p i r * e i p a * (e p i r)⁻¹) * (e p q t)⁻¹
            = (e p q t * e p i r) * e i p a * (e p q t * e p i r)⁻¹ := by group
          _ = _ := by rw [← h2]; group
      rw [this, h4]
      exact conj_mul_mem _ _ _ _
        (conj_inv_mem _ _ _ (VV_conj_e h I hl hr p i i q hij.symm hik _ _ (hr _ _ ha)))
        (VV_conj_e h I hl hr p i i p hij.symm hij _ _ ha)
    · -- (k,i)
      have h2 := h.col j p q hij.symm hpq r t
      have h4 := h.conjL p q j hpq hij hkj t a
      have : e p q t * (e j q r * e q j a * (e j q r)⁻¹) * (e p q t)⁻¹ =
          e j q r * (e p q t * e q j a * (e p q t)⁻¹) * (e j q r)⁻¹ := by
        calc e p q t * (e j q r * e q j a * (e j q r)⁻¹) * (e p q t)⁻¹
            = (e p q t * e j q r) * e q j a * (e p q t * e j q r)⁻¹ := by group
          _ = _ := by rw [← h2]; group
      rw [this, h4]
      exact conj_mul_mem _ _ _ _
        (VV_conj_e h I hl hr j q p j hij.symm hkj _ _ (hl _ _ ha))
        (VV_conj_e h I hl hr j q q j hij.symm hij _ _ ha)
    · -- (k,j)
      have h1 := h.com p q i hpq hij.symm hik.symm t r
      have h2 := h.col q p i hij.symm hik.symm r (t * r)
      have h3 := h.col p i q hpq hij t a
      have h4 := h.conjL p i q hik.symm hij hpq (t * r) a
      have : e p q t * (e q i r * e i q a * (e q i r)⁻¹) * (e p q t)⁻¹ =
          e q i r * (e p i (t * r) * e i q a * (e p i (t * r))⁻¹) * (e q i r)⁻¹ := by
        have h5 : e p q t * e q i r = e q i r * e p i (t * r) * e p q t := by
          rw [h2, h1, mul_assoc]
        calc e p q t * (e q i r * e i q a * (e q i r)⁻¹) * (e p q t)⁻¹
            = (e p q t * e q i r) * e i q a * (e p q t * e q i r)⁻¹ := by group
          _ = e q i r * e p i (t * r) * (e p q t * e i q a) * (e p q t)⁻¹ * (e p i (t * r))⁻¹
              * (e q i r)⁻¹ := by rw [h5]; group
          _ = _ := by rw [h3]; group
      rw [this, h4]
      exact conj_mul_mem _ _ _ _
        (VV_conj_e h I hl hr q i p q hij.symm hpq _ _ (hl _ _ ha))
        (VV_conj_e h I hl hr q i i q hij.symm hij _ _ ha)
  · rw [mul_one, mul_inv_cancel]; exact one_mem _
  · intro x y _ _ hx hy; exact conj_mul_mem _ _ _ _ hx hy
  · intro x _ hx; exact conj_inv_mem _ _ _ hx

lemma VV_normal (h : St G e) (I : AddSubgroup R) (hl : ∀ r, ∀ a ∈ I, r * a ∈ I)
    (hr : ∀ r, ∀ a ∈ I, a * r ∈ I) : (VV e I).Normal := by
  let S : Subgroup G :=
    { carrier := {g | (∀ x ∈ VV e I, g * x * g⁻¹ ∈ VV e I) ∧ ∀ x ∈ VV e I, g⁻¹ * x * g ∈ VV e I}
      one_mem' := by constructor <;> intro x hx <;> simpa using hx
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        constructor
        · intro x hx
          have := ha _ (hb x hx)
          convert this using 1; group
        · intro x hx
          have := hb' _ (ha' x hx)
          convert this using 1; group
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        exact ⟨by simpa using ha', by simpa using ha⟩ }
  have key := h.gen S (by
    intro i j r hij
    refine ⟨VV_conj h I hl hr i j hij r, ?_⟩
    have := VV_conj h I hl hr i j hij (-r)
    rw [h.neg i j hij, inv_inv] at this
    exact this)
  exact ⟨fun n hn g => (key g).1 n hn⟩

end G2

section G3
variable {R : Type} [Ring R] {G : Type} [Group G] {e : Fin 3 → Fin 3 → R → G}

lemma comm_pure (X Y Z P : G) (h1 : X * Z = Z * X) (h2 : Y⁻¹ * Z * Y = P) (h3 : X * P = P * X) :
    (X * Y * X⁻¹ * Y⁻¹) * Z = Z * (X * Y * X⁻¹ * Y⁻¹) := by
  have h4 : X⁻¹ * P = P * X⁻¹ := (Commute.inv_left (show Commute X P from h3)).eq
  calc (X * Y * X⁻¹ * Y⁻¹) * Z = X * Y * (X⁻¹ * (Y⁻¹ * Z * Y)) * Y⁻¹ := by group
    _ = X * Y * ((Y⁻¹ * Z * Y) * X⁻¹) * Y⁻¹ := by rw [h2, h4]
    _ = (X * Z) * Y * X⁻¹ * Y⁻¹ := by group
    _ = _ := by rw [h1]; group

/-- half of the commutation of `h_ij(a,b)` with the generators -/
lemma h_comm_half (h : St G e) (I : AddSubgroup R) (hl : ∀ r, ∀ a ∈ I, r * a ∈ I)
    (hr : ∀ r, ∀ a ∈ I, a * r ∈ I) (h1 : ∀ i j, i ≠ j → ∀ c ∈ I, e i j c = 1)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : R) (hab : a * b ∈ I)
    (hba : b * a ∈ I) (s : R) :
    (e i j a * e j i b * (e i j a)⁻¹ * (e j i b)⁻¹) * e i k s =
      e i k s * (e i j a * e j i b * (e i j a)⁻¹ * (e j i b)⁻¹) ∧
    (e i j a * e j i b * (e i j a)⁻¹ * (e j i b)⁻¹) * e k j s =
      e k j s * (e i j a * e j i b * (e i j a)⁻¹ * (e j i b)⁻¹) := by
  constructor
  · refine comm_pure _ _ _ (e j k (-b * s) * e i k s) (h.row i j k hij hik a s) ?_ ?_
    · have := h.conjL j i k hij.symm hik hjk (-b) s
      rwa [h.neg j i hij.symm, inv_inv] at this
    · have h2 := h.com i j k hij hjk hik a (-b * s)
      have h3 : a * (-b * s) ∈ I := by
        have := neg_mem (hr s _ hab)
        convert this using 1; noncomm_ring
      rw [h1 i k hik _ h3, one_mul] at h2
      rw [← mul_assoc, h2, mul_assoc, h.row i j k hij hik a s, mul_assoc]
  · refine comm_pure _ _ _ ((e k i (s * -b))⁻¹ * e k j s) (h.col i k j hij hjk.symm a s) ?_ ?_
    · have := h.conjR k j i hjk.symm hij.symm hik.symm s (-b)
      rwa [h.neg j i hij.symm, inv_inv] at this
    · have h2 := h.com k i j hik.symm hij hjk.symm (s * -b) a
      have h3 : s * -b * a ∈ I := by
        have := neg_mem (hl s _ hba)
        convert this using 1; noncomm_ring
      rw [h1 k j hjk.symm _ h3, one_mul] at h2
      have h4 : e i j a * (e k i (s * -b))⁻¹ = (e k i (s * -b))⁻¹ * e i j a :=
        (Commute.inv_right (show Commute (e i j a) (e k i (s * -b)) from h2.symm)).eq
      rw [← mul_assoc, h4, mul_assoc, h.col i k j hij hjk.symm a s, mul_assoc]

lemma h_central (h : St G e) (I : AddSubgroup R) (hl : ∀ r, ∀ a ∈ I, r * a ∈ I)
    (hr : ∀ r, ∀ a ∈ I, a * r ∈ I) (h1 : ∀ i j, i ≠ j → ∀ c ∈ I, e i j c = 1)
    (i j : Fin 3) (hij : i ≠ j) (a b : R) (hab : a * b ∈ I) (hba : b * a ∈ I) :
    e i j a * e j i b * (e i j a)⁻¹ * (e j i b)⁻¹ ∈ Subgroup.center G := by
  obtain ⟨k, hik, hkj⟩ := third i j hij
  have hjk := hkj.symm
  have H1 := h_comm_half h I hl hr h1 i j k hij hik hjk a b hab hba
  have H2 := h_comm_half h I hl hr h1 j i k hij.symm hjk hik b a hba hab
  set x := e i j a * e j i b * (e i j a)⁻¹ * (e j i b)⁻¹ with hx
  have hx' : e j i b * e i j a * (e j i b)⁻¹ * (e i j a)⁻¹ = x⁻¹ := by rw [hx]; group
  rw [hx'] at H2
  let S : Subgroup G := Subgroup.centralizer {x}
  have mem : ∀ g, x * g = g * x → g ∈ S := fun g hg =>
    Subgroup.mem_centralizer_singleton_iff.2 hg.symm
  have mem' : ∀ g, x⁻¹ * g = g * x⁻¹ → g ∈ S := fun g hg => mem g (by
    have := (Commute.inv_left (show Commute x⁻¹ g from hg)).eq
    rwa [inv_inv] at this)
  have a1 : ∀ s, e i k s ∈ S := fun s => mem _ (H1 s).1
  have a2 : ∀ s, e k j s ∈ S := fun s => mem _ (H1 s).2
  have a3 : ∀ s, e j k s ∈ S := fun s => mem' _ (H2 s).1
  have a4 : ∀ s, e k i s ∈ S := fun s => mem' _ (H2 s).2
  have a5 : ∀ s, e i j s ∈ S := fun s => by
    rw [← mul_one s, h.as_comm i k j hik hkj hij s 1]
    exact mul_mem (mul_mem (mul_mem (a1 _) (a2 _)) (inv_mem (a1 _))) (inv_mem (a2 _))
  have a6 : ∀ s, e j i s ∈ S := fun s => by
    rw [← mul_one s, h.as_comm j k i hjk hik.symm hij.symm s 1]
    exact mul_mem (mul_mem (mul_mem (a3 _) (a4 _)) (inv_mem (a3 _))) (inv_mem (a4 _))
  have key := h.gen S (by
    intro p q s hpq
    rcases six i j k p q hij hik hjk hpq with h1 | h1 | h1 | h1 | h1 | h1 <;>
      obtain ⟨rfl, rfl⟩ := h1
    · exact a6 s
    · exact a5 s
    · exact a1 s
    · exact a3 s
    · exact a4 s
    · exact a2 s)
  rw [Subgroup.mem_center_iff]
  intro g
  exact Subgroup.mem_centralizer_singleton_iff.1 (key g)

lemma pure2 (g x W y : G) (h1 : g * x = x * W * g) (h2 : W * y = y * W) (h3 : g * y = y * g) :
    g * (x * y * x⁻¹) = (x * y * x⁻¹) * g := by
  calc g * (x * y * x⁻¹) = (g * x) * y * x⁻¹ := by group
    _ = x * W * (g * y) * x⁻¹ := by rw [h1]; group
    _ = x * (W * y) * g * x⁻¹ := by rw [h3]; group
    _ = x * y * x⁻¹ * (x * W * g) * x⁻¹ := by rw [h2]; group
    _ = _ := by rw [← h1]; group

lemma pure3 (g D A B : G) (h1 : g * A = A * g) (h2 : g * B = D * B * g) (h3 : D * A = A * D)
    (h4 : D * (A * B * A⁻¹ * B⁻¹) = (A * B * A⁻¹ * B⁻¹) * D) :
    g * (A * B * A⁻¹ * B⁻¹) = (A * B * A⁻¹ * B⁻¹) * g := by
  have e1 : g * A * g⁻¹ = A := by rw [h1]; group
  have e2 : g * B * g⁻¹ = D * B := by rw [h2]; group
  have e3 : D⁻¹ * A * D = A := by rw [mul_assoc, ← h3]; group
  rw [← mul_inv_eq_iff_eq_mul]
  calc g * (A * B * A⁻¹ * B⁻¹) * g⁻¹
      = (g * A * g⁻¹) * (g * B * g⁻¹) * (g * A * g⁻¹)⁻¹ * (g * B * g⁻¹)⁻¹ := by group
    _ = D * (D⁻¹ * A * D) * B * A⁻¹ * B⁻¹ * D⁻¹ := by rw [e1, e2]; group
    _ = (D * (A * B * A⁻¹ * B⁻¹)) * D⁻¹ := by rw [e3]; group
    _ = _ := by rw [h4]; group

/-- `x_pq(s)`, `s ∈ J`, commutes with all of `VV e I` if all commutators of depth `I J` vanish -/
lemma VV_comm (h : St G e) (I J : AddSubgroup R) (hIl : ∀ r, ∀ a ∈ I, r * a ∈ I)
    (hJl : ∀ r, ∀ a ∈ J, r * a ∈ J)
    (hJr : ∀ r, ∀ a ∈ J, a * r ∈ J)
    (T1 : ∀ i j, i ≠ j → ∀ a ∈ I, ∀ b ∈ J, e i j (a * b) = 1)
    (T2 : ∀ i j, i ≠ j → ∀ a ∈ I, ∀ b ∈ J, e i j (b * a) = 1)
    (H : ∀ i j, i ≠ j → ∀ a ∈ I, ∀ b ∈ J, e j i b * e i j a = e i j a * e j i b)
    (p q : Fin 3) (hpq : p ≠ q) (s : R) (hs : s ∈ J) :
    ∀ x ∈ VV e I, e p q s * x = x * e p q s := by
  have f1 : ∀ p q i j, p ≠ q → i ≠ j → ∀ s ∈ J, ∀ a ∈ I,
      e p q s * e i j a = e i j a * e p q s := by
    intro p q i j hpq hij s hs a ha
    by_cases h1 : q = i
    · subst h1
      by_cases h2 : p = j
      · subst h2; exact H _ _ hij a ha s hs
      · rw [h.com p q j hpq hij h2, T2 _ _ h2 a ha s hs, one_mul]
    · by_cases h2 : p = j
      · subst h2
        rw [h.com i p q hij hpq (Ne.symm h1), T1 _ _ (Ne.symm h1) a ha s hs, one_mul]
      · by_cases h3 : p = i
        · subst h3; exact h.row p q j hpq hij s a
        · have h4 : q = j := by
            revert p q i j; decide +revert
          subst h4
          exact h.col p i q hpq hij s a
  have kj : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ s ∈ J, ∀ a ∈ I, ∀ r,
      e k j s * (e j i r * e i j a * (e j i r)⁻¹) = (e j i r * e i j a * (e j i r)⁻¹) * e k j s := by
    intro i j k hij hik hjk s hs a ha r
    refine pure2 _ _ (e k i (s * r)) _ ?_ (f1 _ _ _ _ hik.symm hij _ (hJr _ _ hs) _ ha)
      (f1 _ _ _ _ hjk.symm hij _ hs _ ha)
    rw [h.com k j i hjk.symm hij.symm hik.symm s r, ← mul_assoc,
      h.col k j i hik.symm hij.symm (s * r) r]
  intro x hx
  refine Subgroup.closure_induction (p := fun x _ => e p q s * x = x * e p q s) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, j, a, r, hij, ha, rfl⟩
    obtain ⟨k, hik, hkj⟩ := third i j hij
    have hjk := hkj.symm
    rcases six i j k p q hij hik hjk hpq with h1 | h1 | h1 | h1 | h1 | h1 <;> obtain ⟨rfl, rfl⟩ := h1
    · refine pure2 _ _ 1 _ ?_ (by simp) (f1 _ _ _ _ hpq hij _ hs _ ha)
      rw [mul_one, ← h.add p q hpq, ← h.add p q hpq, add_comm]
    · have hz := z_factors h p q k hij hik hjk a 1 r
      rw [mul_one, one_mul] at hz
      rw [hz]
      refine pure3 _ (e k q (r * s)) _ _ ?_ ?_ ?_ ?_
      · rw [← mul_assoc, f1 _ _ _ _ hpq hjk _ hs _ (hIl _ _ ha), mul_assoc,
          f1 _ _ _ _ hpq hik _ hs _ ha, mul_assoc]
      · have h1 := h.conjR k p q hik.symm hpq hjk.symm r s
        have h2 := h.col p k q hpq hjk.symm s 1
        have h3 := h.row k p q hik.symm hjk.symm r (r * s)
        have h4 : e p q s * (e k p r)⁻¹ = e k q (r * s) * (e k p r)⁻¹ * e p q s := by
          have h5 := congrArg (fun z => z⁻¹ * e p q s) h1
          have h6 : (e k p r)⁻¹ * e k q (r * s) = e k q (r * s) * (e k p r)⁻¹ := by
            rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h3, mul_inv_cancel_right]
          rw [← h6]
          simp only [mul_inv_rev, inv_inv] at h5
          rw [← h5]; group
        rw [← mul_assoc, h4, mul_assoc, h2]
        simp only [mul_assoc]
      · have hrs := hJl r s hs
        rw [← mul_assoc, f1 _ _ _ _ hjk.symm hjk _ hrs _ (hIl _ _ ha), mul_assoc,
          f1 _ _ _ _ hjk.symm hik _ hrs _ ha, mul_assoc]
      · rw [← hz]
        exact kj p q k hij hik hjk _ (hJl _ _ hs) a ha r
    · refine pure2 _ _ (e j q (-(r * s))) _ ?_
        (f1 _ _ _ _ hjk hij _ (neg_mem (hJl _ _ hs)) _ ha) (f1 _ _ _ _ hpq hij _ hs _ ha)
      rw [h.row j p q hij.symm hjk r, mul_assoc, h.com j p q hij.symm hpq hjk r s,
        h.neg j q hjk, inv_mul_cancel_left]
    · refine pure2 _ _ 1 _ ?_ (by simp) (f1 _ _ _ _ hpq hij _ hs _ ha)
      rw [mul_one]
      exact h.row p q i hpq hij.symm s r
    · refine pure2 _ _ 1 _ ?_ (by simp) (f1 _ _ _ _ hpq hij _ hs _ ha)
      rw [mul_one]
      exact h.col p j q hpq hij.symm s r
    · exact kj i q p hij hik hjk s hs a ha r
  · simp
  · intro x y _ _ hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  · intro x _ hx
    exact (Commute.inv_right (show Commute (e p q s) x from hx)).eq

lemma VV_map {G₂ : Type} [Group G₂] (π : G →* G₂) (I : AddSubgroup R) (x : G) (hx : x ∈ VV e I) :
    π x ∈ VV (fun i j r => π (e i j r)) I := by
  refine Subgroup.closure_induction (p := fun x _ => π x ∈ VV (fun i j r => π (e i j r)) I)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, j, a, r, hij, ha, rfl⟩
    rw [map_mul, map_mul, map_inv]
    exact VV_z (fun i j r => π (e i j r)) I i j hij a r ha
  · rw [map_one]; exact one_mem _
  · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy
  · intro x _ hx; rw [map_inv]; exact inv_mem hx

end G3

section G4
open scoped commutatorElement
variable {R : Type} [Ring R] {G : Type} [Group G] {e : Fin 3 → Fin 3 → R → G}

/-- subgroup generated by the `e i j r`, `r ∈ I` -/
def EE (e : Fin 3 → Fin 3 → R → G) (I : AddSubgroup R) : Subgroup G :=
  Subgroup.closure {x | ∃ i j r, i ≠ j ∧ r ∈ I ∧ x = e i j r}

lemma EE_e (e : Fin 3 → Fin 3 → R → G) (I : AddSubgroup R) (i j : Fin 3) (hij : i ≠ j) (r : R)
    (hr : r ∈ I) : e i j r ∈ EE e I := Subgroup.subset_closure ⟨i, j, r, hij, hr, rfl⟩

lemma chain_step (h : St G e) (I J I' : AddSubgroup R) (hIl : ∀ r, ∀ a ∈ I, r * a ∈ I)
    (hJl : ∀ r, ∀ a ∈ J, r * a ∈ J) (hJr : ∀ r, ∀ a ∈ J, a * r ∈ J)
    (hl' : ∀ r, ∀ a ∈ I', r * a ∈ I') (hr' : ∀ r, ∀ a ∈ I', a * r ∈ I')
    (hIJ : ∀ a ∈ I, ∀ b ∈ J, a * b ∈ I') (hJI : ∀ a ∈ I, ∀ b ∈ J, b * a ∈ I') :
    ⁅⁅VV e I, EE e J⁆, EE e J⁆ ≤ VV e I' := by
  have hn := VV_normal h I' hl' hr'
  let π1 := QuotientGroup.mk' (VV e I')
  have h1 := h.map π1 (QuotientGroup.mk'_surjective _)
  have triv : ∀ i j, i ≠ j → ∀ c ∈ I', π1 (e i j c) = 1 := fun i j hij c hc =>
    (QuotientGroup.eq_one_iff _).2 (VV_e h I' i j hij c hc)
  let π2 := QuotientGroup.mk' (Subgroup.center (G ⧸ VV e I'))
  have h2 := h1.map π2 (QuotientGroup.mk'_surjective _)
  have comm : ∀ x ∈ VV e I, ∀ k ∈ EE e J, π2 (π1 k) * π2 (π1 x) = π2 (π1 x) * π2 (π1 k) := by
    intro x hx k hk
    have hx2 := VV_map (e := fun i j r => π1 (e i j r)) π2 I _ (VV_map π1 I x hx)
    refine Subgroup.closure_induction
      (p := fun k _ => π2 (π1 k) * π2 (π1 x) = π2 (π1 x) * π2 (π1 k)) ?_ ?_ ?_ ?_ hk
    · rintro _ ⟨i, j, s, hij, hs, rfl⟩
      refine VV_comm h2 I J hIl hJl hJr ?_ ?_ ?_ i j hij s hs _ hx2
      · intro i j hij a ha b hb
        change π2 (π1 (e i j (a * b))) = 1
        rw [triv i j hij _ (hIJ a ha b hb), map_one]
      · intro i j hij a ha b hb
        change π2 (π1 (e i j (b * a))) = 1
        rw [triv i j hij _ (hJI a ha b hb), map_one]
      · intro i j hij a ha b hb
        have hc := h_central h1 I' hl' hr' triv i j hij a b (hIJ a ha b hb) (hJI a ha b hb)
        have hc' := (QuotientGroup.eq_one_iff _).2 hc
        change π2 _ = 1 at hc'
        simp only [map_mul, map_inv] at hc'
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hc'
        exact hc'.symm
    · simp
    · intro a b _ _ ha hb
      simp only [map_mul]
      rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    · intro a _ ha
      simp only [map_inv]
      exact (Commute.inv_left (show Commute (π2 (π1 a)) (π2 (π1 x)) from ha)).eq
  have first : ⁅VV e I, EE e J⁆ ≤ (Subgroup.center (G ⧸ VV e I')).comap π1 := by
    rw [Subgroup.commutator_le]
    intro x hx k hk
    rw [Subgroup.mem_comap]
    refine (QuotientGroup.eq_one_iff _).1 ?_
    change π2 _ = 1
    rw [commutatorElement_def]
    simp only [map_mul, map_inv]
    rw [← comm x hx k hk]
    group
  rw [Subgroup.commutator_le]
  intro y hy k _
  have hy' := Subgroup.mem_center_iff.1 (Subgroup.mem_comap.1 (first hy)) (π1 k)
  refine (QuotientGroup.eq_one_iff _).1 ?_
  change π1 _ = 1
  rw [commutatorElement_def]
  simp only [map_mul, map_inv]
  rw [← hy']
  group

lemma lcs_le_VV (ε : R →+* ZMod 2) (h : St G e) (m : ℕ) :
    (EE e (Jp ε 1)).lowerCentralSeries (2 * m) ≤ VV e (Jp ε (m + 1)) := by
  induction m with
  | zero =>
    unfold EE
    rw [mul_zero, Subgroup.lowerCentralSeries_zero, Subgroup.closure_le]
    rintro _ ⟨i, j, r, hij, hr, rfl⟩
    exact VV_e h _ i j hij r hr
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_succ]
    refine le_trans (Subgroup.commutator_mono (Subgroup.commutator_mono ih le_rfl) le_rfl)
      (chain_step h _ _ _ (Jp_mul_left ε _) (Jp_mul_left ε _) (Jp_mul_right ε _)
        (Jp_mul_left ε _) (Jp_mul_right ε _) (Jp_mul ε (m + 1) 1) ?_)
    intro a ha b hb
    have := Jp_mul ε 1 (m + 1) b hb a ha
    rwa [add_comm] at this

/-- `VV (Jp (c+c))` lies in the group generated by the `e i j r`, `r ∈ Jp c` -/
lemma VV_le_EE (ε : R →+* ZMod 2) (h : St G e) (c : ℕ) :
    VV e (Jp ε (c + c)) ≤ EE e (Jp ε c) := by
  unfold VV
  rw [Subgroup.closure_le]
  rintro _ ⟨i, j, a, r, hij, ha, rfl⟩
  obtain ⟨k, hik, hkj⟩ := third i j hij
  have hjk := hkj.symm
  let S : AddSubgroup R :=
    { carrier := {a | e j i r * e i j a * (e j i r)⁻¹ ∈ EE e (Jp ε c)}
      zero_mem' := by
        change e j i r * e i j 0 * (e j i r)⁻¹ ∈ EE e (Jp ε c)
        rw [h.zero i j hij, mul_one, mul_inv_cancel]; exact one_mem _
      add_mem' := by
        intro x y hx hy
        change e j i r * e i j (x + y) * (e j i r)⁻¹ ∈ EE e (Jp ε c)
        rw [h.add i j hij]
        exact conj_mul_mem _ _ _ _ hx hy
      neg_mem' := by
        intro x hx
        change e j i r * e i j (-x) * (e j i r)⁻¹ ∈ EE e (Jp ε c)
        rw [h.neg i j hij]
        exact conj_inv_mem _ _ _ hx }
  refine Jp_add_le ε c c S ?_ ha
  intro x hx y hy
  change e j i r * e i j (x * y) * (e j i r)⁻¹ ∈ EE e (Jp ε c)
  rw [z_factors h i j k hij hik hjk x y r]
  have m1 := mul_mem (EE_e e _ j k hjk _ (Jp_mul_left ε c r x hx)) (EE_e e _ i k hik _ hx)
  have m2 := mul_mem (inv_mem (EE_e e _ k i hik.symm _ (Jp_mul_right ε c r y hy)))
    (EE_e e _ k j hkj _ hy)
  exact mul_mem (mul_mem (mul_mem m1 m2) (inv_mem m1)) (inv_mem m2)

end G4

section G5
variable {R : Type} [Ring R]

/-- `E_3(R)` -/
def Efull (R : Type) [Ring R] : Subgroup (M3 R)ˣ :=
  Subgroup.closure {g | ∃ (i j : Fin 3) (h : i ≠ j) (r : R), g = el i j h r}

def eF (i j : Fin 3) (r : R) : Efull R :=
  if h : i ≠ j then ⟨el i j h r, Subgroup.subset_closure ⟨i, j, h, r, rfl⟩⟩ else 1

lemma eF_val (i j : Fin 3) (h : i ≠ j) (r : R) : (eF i j r : (M3 R)ˣ) = el i j h r := by
  unfold eF; rw [dif_pos h]

lemma St_eF : St (Efull R) (eF (R := R)) where
  add := by
    intro i j hij r s
    apply Subtype.ext
    rw [Subgroup.coe_mul, eF_val i j hij, eF_val i j hij, eF_val i j hij, el_mul]
  com := by
    intro i j k hij hjk hik r s
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [eF_val i j hij, eF_val j k hjk, eF_val i k hik]
    exact el_comm_aux i j k hij hjk hik r s
  row := by
    intro i j k hij hik r s
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [eF_val i j hij, eF_val i k hik]
    apply Units.ext
    simp [el_val, mul_add, add_mul, Matrix.single_mul_single_of_ne, hij.symm, hik.symm]
    abel
  col := by
    intro i j k hik hjk r s
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [eF_val i k hik, eF_val j k hjk]
    apply Units.ext
    simp [el_val, mul_add, add_mul, Matrix.single_mul_single_of_ne, hjk.symm, hik.symm]
    abel
  gen := by
    intro S hS x
    have key : ∀ y (hy : y ∈ Efull R), (⟨y, hy⟩ : Efull R) ∈ S := by
      intro y hy
      refine Subgroup.closure_induction (p := fun y hy => (⟨y, hy⟩ : Efull R) ∈ S) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, j, h, r, rfl⟩
        have := hS i j r h
        convert this using 1
        exact Subtype.ext (eF_val i j h r).symm
      · exact one_mem S
      · intro a b ha hb h1 h2
        exact mul_mem h1 h2
      · intro a ha h1
        exact inv_mem h1
    exact key x.1 x.2

/-- the lower central series of `Kel ε` gets inside every group containing deep elementaries -/
lemma Kel_lcs_le (ε : R →+* ZMod 2) (N : Subgroup (M3 R)ˣ) (c : ℕ) (hc : 1 ≤ c)
    (hN : ∀ i j h, ∀ r ∈ Jp ε c, el i j h r ∈ N) :
    (Kel ε).lowerCentralSeries (2 * (c + c - 1)) ≤ N := by
  have h1 : Kel ε ≤ (EE (eF (R := R)) (Jp ε 1)).map (Efull R).subtype := by
    unfold Kel
    rw [Subgroup.closure_le]
    rintro _ ⟨i, j, h, r, hr, rfl⟩
    exact ⟨eF i j r, EE_e _ _ i j h r ((mem_Jp_one ε r).2 hr), eF_val i j h r⟩
  have h2 : EE (eF (R := R)) (Jp ε c) ≤ N.comap (Efull R).subtype := by
    unfold EE
    rw [Subgroup.closure_le]
    rintro _ ⟨i, j, r, h, hr, rfl⟩
    change (eF i j r : (M3 R)ˣ) ∈ N
    rw [eF_val i j h]
    exact hN i j h r hr
  have h3 := lcs_le_VV ε (St_eF (R := R)) (c + c - 1)
  rw [show c + c - 1 + 1 = c + c by omega] at h3
  have h4 := (h3.trans (VV_le_EE ε St_eF c)).trans h2
  refine (Subgroup.lowerCentralSeries_mono _ h1).trans ?_
  change ((EE (eF (R := R)) (Jp ε 1)).map (Efull R).subtype).lowerCentralSeries _ ≤ N
  rw [← Subgroup.map_lowerCentralSeries]
  exact Subgroup.map_le_iff_le_comap.2 h4

/-- **G**: a subgroup containing deep elementaries has finite index in `Kel ε` -/
theorem contains_finite_index (ε : R →+* ZMod 2) (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (N : Subgroup (M3 R)ˣ) (c : ℕ) (hc : 1 ≤ c)
    (hN : ∀ i j h, ∀ r ∈ Jp ε c, el i j h r ∈ N) :
    (N ⊓ Kel ε).relIndex (Kel ε) ≠ 0 := by
  rw [Subgroup.inf_relIndex_right]
  have h1 := Kel_lcs_le ε N c hc hN
  have h3 := Kel_lcs ε h2 hgen (2 * (c + c - 1))
  have h4 : (⊤ : Subgroup (Kel ε)).lowerCentralSeries (2 * (c + c - 1)) ≤ N.subgroupOf (Kel ε) := by
    intro x hx
    rw [Subgroup.mem_subgroupOf]
    apply h1
    rw [← Subgroup.top_subtype_lowerCentralSeries]
    exact Subgroup.mem_map_of_mem _ hx
  have := Subgroup.finiteIndex_of_le h4
  exact this.index_ne_zero

/-- **F + G** -/
theorem normalised_finite_index [Infinite R] (ε : R →+* ZMod 2) (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (hL : ∀ F : Finset R, Nonempty (Level R ε F))
    (N K0 : Subgroup (M3 R)ˣ) (hN : N ≠ ⊥) (hK : K0.relIndex (Kel ε) ≠ 0)
    (hKN : ∀ k ∈ K0, ∀ n ∈ N, k * n * k⁻¹ ∈ N) :
    (N ⊓ Kel ε).relIndex (Kel ε) ≠ 0 := by
  obtain ⟨c, hc, h⟩ := normalised_contains ε h2 hgen hL N K0 hN hK hKN
  exact contains_finite_index ε h2 hgen N c hc h

end G5


end part2

namespace Tw



/-! ## Module M3: the tower ring -/

noncomputable section

inductive Lt | t | X | Y | p | q | s1 | s2 | r | x | y1 | y2 | z1 | z2
  deriving DecidableEq

instance : Fintype Lt := ⟨{.t, .X, .Y, .p, .q, .s1, .s2, .r, .x, .y1, .y2, .z1, .z2}, by intro a; cases a <;> decide⟩

abbrev Gam := FreeGroup Lt
abbrev F2 := ZMod 2
abbrev Aw := MonoidAlgebra F2 (Monoid.Coprod Gam Gam)
abbrev C := AddMonoidAlgebra F2 (ℤ × ℤ × ℤ)
abbrev M2C := Matrix (Fin 2) (Fin 2) C
abbrev Gn (n : ℕ) := ZMod (2 ^ (n + 1)) × ZMod (2 ^ (n + 1)) × ZMod (2 ^ (n + 1))
abbrev B (n : ℕ) := Fin 3 ⊕ (Fin 2 × Gn n)

/-- letters of the first copy, `D(g)` -/
def Dg (g : Gam) : Aw := MonoidAlgebra.of F2 _ (Monoid.Coprod.inl g)
/-- letters of the second copy, `beta(g)` -/
def Bg (g : Gam) : Aw := MonoidAlgebra.of F2 _ (Monoid.Coprod.inr g)

lemma Dg_mul (g h : Gam) : Dg (g * h) = Dg g * Dg h := by simp only [Dg, map_mul]
lemma Bg_mul (g h : Gam) : Bg (g * h) = Bg g * Bg h := by simp only [Bg, map_mul]
lemma Dg_one : Dg 1 = 1 := by simp only [Dg, map_one]
lemma Bg_one : Bg 1 = 1 := by simp only [Bg, map_one]

def DgH : Gam →* Aw := (MonoidAlgebra.of F2 _).comp Monoid.Coprod.inl
def BgH : Gam →* Aw := (MonoidAlgebra.of F2 _).comp Monoid.Coprod.inr

section Lift
variable {S S' : Type} [Ring S] [Algebra F2 S] [Ring S'] [Algebra F2 S']

def hm (f g : Gam →* S) : Aw →ₐ[F2] S := MonoidAlgebra.lift F2 S _ (Monoid.Coprod.lift f g)

lemma hm_D (f g : Gam →* S) (x : Gam) : hm f g (Dg x) = f x := by
  unfold hm Dg; rw [MonoidAlgebra.lift_of]; simp
lemma hm_B (f g : Gam →* S) (x : Gam) : hm f g (Bg x) = g x := by
  unfold hm Bg; rw [MonoidAlgebra.lift_of]; simp

/-- induction on `Aw` -/
lemma Aw_ind {P : Aw → Prop} (h0 : P 0) (h1 : P 1) (ha : ∀ x y, P x → P y → P (x + y))
    (hD : ∀ g x, P x → P (Dg g * x)) (hB : ∀ g x, P x → P (Bg g * x)) (x : Aw) : P x := by
  have key : ∀ w : Monoid.Coprod Gam Gam, P (MonoidAlgebra.of F2 _ w) := by
    intro w
    induction w using Monoid.Coprod.induction_on' with
    | one => rw [map_one]; exact h1
    | inl_mul m x ih => rw [map_mul]; exact hD _ _ ih
    | inr_mul n x ih => rw [map_mul]; exact hB _ _ ih
  induction x using MonoidAlgebra.induction_on with
  | of g => exact key g
  | add f g hf hg => exact ha _ _ hf hg
  | smul r f hf =>
    have : r = 0 ∨ r = 1 := by revert r; decide
    rcases this with h | h
    · subst h; simpa using h0
    · subst h; simpa using hf

lemma hm_ext {f g : Aw →ₐ[F2] S} (hD : ∀ x, f (Dg x) = g (Dg x)) (hB : ∀ x, f (Bg x) = g (Bg x)) (x : Aw) :
    f x = g x := by
  induction x using Aw_ind with
  | h0 => simp
  | h1 => simp
  | ha x y hx hy => simp [hx, hy]
  | hD g x hx => simp [hx, hD]
  | hB g x hx => simp [hx, hB]

end Lift

/-! ### One step -/
section Step
variable {W : Type} [Fintype W] [DecidableEq W]

lemma sm {S : Type} [Ring S] (i j k l : W) (a b : S) :
    Matrix.single i j a * Matrix.single k l b = if j = k then Matrix.single i l (a * b) else 0 := by
  split_ifs with h
  · subst h; simp
  · exact Matrix.single_mul_single_of_ne _ _ _ _ h _

variable {S S' : Type} [Ring S] [Algebra F2 S] [Ring S'] [Algebra F2 S']

variable (W S) in
def inc : Matrix W W F2 →+* Matrix W W S := (algebraMap F2 S).mapMatrix

lemma inc_apply (M : Matrix W W F2) (u v : W) : inc W S M u v = algebraMap F2 S (M u v) := rfl

lemma inc_dia (M : Matrix W W F2) (s : S) :
    Matrix.scalar W s * inc W S M = inc W S M * Matrix.scalar W s := by
  ext u v
  simp [inc_apply, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Algebra.commutes]

/-- `1 + aa ⊗ (f g - 1) + bb ⊗ (h g - 1)` -/
def stepD (aa bb : Matrix W W F2) (haa : aa * aa = aa) (hbb : bb * bb = bb) (hab : aa * bb = 0)
    (hba : bb * aa = 0) (f h : Gam →* S) : Gam →* Matrix W W S where
  toFun g := 1 + inc W S aa * Matrix.scalar W (f g - 1) + inc W S bb * Matrix.scalar W (h g - 1)
  map_one' := by simp
  map_mul' g k := by
    have e1 : inc W S aa * inc W S aa = inc W S aa := by rw [← map_mul, haa]
    have e2 : inc W S bb * inc W S bb = inc W S bb := by rw [← map_mul, hbb]
    have e3 : inc W S aa * inc W S bb = 0 := by rw [← map_mul, hab, map_zero]
    have e4 : inc W S bb * inc W S aa = 0 := by rw [← map_mul, hba, map_zero]
    have key : ∀ (M N : Matrix W W F2) (s t : S), inc W S M * Matrix.scalar W s * (inc W S N * Matrix.scalar W t)
        = (inc W S M * inc W S N) * Matrix.scalar W (s * t) := by
      intro M N s t
      rw [map_mul, mul_assoc, ← mul_assoc (Matrix.scalar W s), inc_dia]; simp only [mul_assoc]
    have h1 : f (g * k) - 1 = (f g - 1) + (f k - 1) + (f g - 1) * (f k - 1) := by rw [map_mul]; noncomm_ring
    have h2 : h (g * k) - 1 = (h g - 1) + (h k - 1) + (h g - 1) * (h k - 1) := by rw [map_mul]; noncomm_ring
    rw [h1, h2]
    simp only [mul_add, add_mul, key, e1, e2, e3, e4, map_add, one_mul, mul_one, zero_mul]
    abel

end Step

/-! ### The matrices over the Laurent ring -/

def ms (u : ℤ × ℤ × ℤ) : C := AddMonoidAlgebra.single u 1

lemma ms_mul (u v : ℤ × ℤ × ℤ) : ms u * ms v = ms (u + v) := by
  simp [ms, AddMonoidAlgebra.single_mul_single]
lemma ms_zero : ms 0 = 1 := rfl

/-- diagonal monomial matrix -/
def dgU (u v : ℤ × ℤ × ℤ) : M2Cˣ where
  val := Matrix.diagonal ![ms u, ms v]
  inv := Matrix.diagonal ![ms (-u), ms (-v)]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    fin_cases i <;> simp [ms_mul, ms_zero]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    fin_cases i <;> simp [ms_mul, ms_zero]

def trU {W S : Type} [Fintype W] [DecidableEq W] [Ring S] (i j : W) (h : i ≠ j) (s : S) : (Matrix W W S)ˣ where
  val := 1 + Matrix.single i j s
  inv := 1 - Matrix.single i j s
  val_inv := by simp [mul_sub, add_mul, Matrix.single_mul_single_of_ne, h.symm]
  inv_val := by simp [mul_add, sub_mul, Matrix.single_mul_single_of_ne, h.symm]

def rho0 : Lt → M2Cˣ
  | .t => dgU (1, 0, 0) (0, 1, 0)
  | .X => trU 0 1 (by decide) (ms (0, 0, 1) - 1)
  | .Y => trU 1 0 (by decide) (ms (0, 0, 1) - 1)
  | .p => dgU (0, 0, 2) 0
  | .q => dgU 0 (0, 0, 2)
  | .s1 => dgU (1, 0, 0) (1, 0, 0)
  | .s2 => dgU (0, 1, 0) (0, 1, 0)
  | .r => dgU (0, 0, 1) (0, 0, 1)
  | _ => 1

def rho : Gam →* M2C := (Units.coeHom _).comp (FreeGroup.lift rho0)

/-! ### The finite matrices -/

def red (n : ℕ) : ℤ × ℤ × ℤ →+ Gn n where
  toFun u := (u.1, u.2.1, u.2.2)
  map_zero' := by simp
  map_add' u v := by simp

/-- regular representation of `Gn n` pulled back to the Laurent ring -/
def reg (n : ℕ) : C →ₐ[F2] Matrix (Gn n) (Gn n) F2 :=
  AddMonoidAlgebra.lift F2 _ _
    { toFun := fun u => Matrix.of fun g h => if g = red n u.toAdd + h then 1 else 0
      map_one' := by ext g h; simp [Matrix.one_apply]
      map_mul' := fun u v => by
        ext g h
        simp [Matrix.mul_apply, add_assoc] }

def vpart (n : ℕ) : M2C →+* Matrix (Fin 2 × Gn n) (Fin 2 × Gn n) F2 :=
  (Matrix.compRingEquiv (Fin 2) (Gn n) F2).toRingHom.comp (reg n).toRingHom.mapMatrix

lemma vpart_apply (n : ℕ) (M : M2C) (i j : Fin 2) (g h : Gn n) :
    vpart n M (i, g) (j, h) = reg n (M i j) g h := rfl

lemma reg_ms (n : ℕ) (u : ℤ × ℤ × ℤ) (g h : Gn n) :
    reg n (ms u) g h = if g = red n u + h then 1 else 0 := by
  unfold reg ms; rw [AddMonoidAlgebra.lift_single]; simp

def blk (V : Type) [Fintype V] [DecidableEq V] : Matrix V V F2 →* Matrix (Fin 3 ⊕ V) (Fin 3 ⊕ V) F2 where
  toFun M := Matrix.fromBlocks 1 0 0 M
  map_one' := Matrix.fromBlocks_one
  map_mul' M N := by simp [Matrix.fromBlocks_multiply]

abbrev e1 (n : ℕ) : B n := Sum.inl 0
abbrev e2 (n : ℕ) : B n := Sum.inl 1
abbrev e3 (n : ℕ) : B n := Sum.inl 2
abbrev d1 (n : ℕ) : B n := Sum.inr (0, 0)
abbrev d2 (n : ℕ) : B n := Sum.inr (1, 0)

def bet0 (n : ℕ) : Lt → (Matrix (B n) (B n) F2)ˣ
  | .x => trU (e2 n) (e1 n) (by simp) 1
  | .y1 => trU (d1 n) (e2 n) (by simp) 1
  | .y2 => trU (d2 n) (e2 n) (by simp) 1
  | .z1 => trU (e3 n) (d1 n) (by simp) 1
  | .z2 => trU (e3 n) (d2 n) (by simp) 1
  | l => Units.map ((blk _).comp (vpart n : M2C →* _)) (rho0 l)

def bet (n : ℕ) : Gam →* Matrix (B n) (B n) F2 := (Units.coeHom _).comp (FreeGroup.lift (bet0 n))

/-- `|a><a*|`, `a = e1`, `a* = e1 + e2 + e3 + d1` -/
def aa (n : ℕ) : Matrix (B n) (B n) F2 :=
  Matrix.single (e1 n) (e1 n) 1 + Matrix.single (e1 n) (e2 n) 1 + Matrix.single (e1 n) (e3 n) 1
    + Matrix.single (e1 n) (d1 n) 1
/-- `|b><b*|`, `b = e1 + e2`, `b* = e2 + e3` -/
def bb (n : ℕ) : Matrix (B n) (B n) F2 :=
  Matrix.single (e1 n) (e2 n) 1 + Matrix.single (e1 n) (e3 n) 1 + Matrix.single (e2 n) (e2 n) 1
    + Matrix.single (e2 n) (e3 n) 1

lemma two0 {M : Type} [AddCommGroup M] [Module F2 M] (x : M) : x + x = 0 := by
  rw [← two_smul F2 x]; exact (by rw [show (2 : F2) = 0 from rfl, zero_smul])

lemma aa_aa (n : ℕ) : aa n * aa n = aa n := by
  simp [aa, mul_add, add_mul]
lemma bb_bb (n : ℕ) : bb n * bb n = bb n := by
  simp [bb, mul_add, add_mul]
  abel
lemma aa_bb (n : ℕ) : aa n * bb n = 0 := by
  simp only [aa, bb, mul_add, add_mul, sm]
  simp
  have h := two0 (Matrix.single (e1 n) (e2 n) (1 : F2) + Matrix.single (e1 n) (e3 n) (1 : F2))
  rw [← h]; abel
lemma bb_aa (n : ℕ) : bb n * aa n = 0 := by
  simp [aa, bb, mul_add, add_mul]

/-- the step `D ↦ 1 + aa ⊗ (D-1) + bb ⊗ (beta-1)`, `beta ↦ bet n` for images `f, h` of the two copies one level down -/
def stp (n : ℕ) {S : Type} [Ring S] [Algebra F2 S] (f h : Gam →* S) : Aw →ₐ[F2] Matrix (B n) (B n) S :=
  hm (stepD (aa n) (bb n) (aa_aa n) (bb_bb n) (aa_bb n) (bb_aa n) f h) ((inc (B n) S : _ →* _).comp (bet n))

def Th (n : ℕ) : Aw →ₐ[F2] Matrix (B n) (B n) Aw := stp n DgH BgH

lemma Th_D (n : ℕ) (g : Gam) : Th n (Dg g) =
    1 + inc _ Aw (aa n) * Matrix.scalar _ (Dg g - 1) + inc _ Aw (bb n) * Matrix.scalar _ (Bg g - 1) := by
  unfold Th stp; rw [hm_D]; rfl
lemma Th_B (n : ℕ) (g : Gam) : Th n (Bg g) = inc _ Aw (bet n g) := by
  unfold Th stp; rw [hm_B]; rfl

/-- the end map: `D(g) ↦ rho g`, `beta(g) ↦ 1` -/
def ter : Aw →ₐ[F2] M2C := hm rho 1



/-! ### Vanishing at depth `l`, the ideals and the rings -/

def Z : ℕ → ℕ → Aw → Prop
  | 0, _, x => ter x = 0
  | l + 1, m, x => ∀ u v, Z l (m + 1) (Th m x u v)

lemma Z_zero (l m : ℕ) : Z l m 0 := by
  induction l generalizing m with
  | zero => simp [Z]
  | succ l ih => intro u v; simpa using ih (m + 1)

lemma Z_add (l m : ℕ) {x y : Aw} (hx : Z l m x) (hy : Z l m y) : Z l m (x + y) := by
  induction l generalizing m x y with
  | zero => simp only [Z] at *; rw [map_add, hx, hy, add_zero]
  | succ l ih => intro u v; rw [map_add]; exact ih _ (hx u v) (hy u v)

lemma Z_sum (l m : ℕ) {ι : Type} (s : Finset ι) (f : ι → Aw) (h : ∀ i ∈ s, Z l m (f i)) :
    Z l m (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Z l m) (fun _ _ => Z_add l m) (Z_zero l m) h

lemma Z_left (l m : ℕ) (a : Aw) {x : Aw} (hx : Z l m x) : Z l m (a * x) := by
  induction l generalizing m a x with
  | zero => simp only [Z] at *; rw [map_mul, hx, mul_zero]
  | succ l ih =>
    intro u v; rw [map_mul, Matrix.mul_apply]
    exact Z_sum _ _ _ _ (fun i _ => ih _ _ (hx i v))

lemma Z_right (l m : ℕ) (a : Aw) {x : Aw} (hx : Z l m x) : Z l m (x * a) := by
  induction l generalizing m a x with
  | zero => simp only [Z] at *; rw [map_mul, hx, zero_mul]
  | succ l ih =>
    intro u v; rw [map_mul, Matrix.mul_apply]
    exact Z_sum _ _ _ _ (fun i _ => ih _ _ (hx u i))

/-- the kernel ideal at level `m`: vanishing at all large depths -/
def Im (m : ℕ) : Ideal Aw where
  carrier := {x | ∃ N, ∀ l ≥ N, Z l m x}
  zero_mem' := ⟨0, fun l _ => Z_zero l m⟩
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨N', hN'⟩
    exact ⟨max N N', fun l hl => Z_add l m (hN l (le_trans (le_max_left _ _) hl)) (hN' l (le_trans (le_max_right _ _) hl))⟩
  smul_mem' := by
    rintro a x ⟨N, hN⟩
    exact ⟨N, fun l hl => Z_left l m a (hN l hl)⟩

instance (m : ℕ) : (Im m).IsTwoSided := ⟨by
  rintro x a ⟨N, hN⟩
  exact ⟨N, fun l hl => Z_right l m a (hN l hl)⟩⟩

lemma mem_Im_iff (m : ℕ) (x : Aw) : x ∈ Im m ↔ ∀ u v, Th m x u v ∈ Im (m + 1) := by
  constructor
  · rintro ⟨N, hN⟩ u v
    exact ⟨N, fun l hl => hN (l + 1) (by omega) u v⟩
  · intro h
    choose N hN using h
    refine ⟨(Finset.univ.sup fun p : B m × B m => N p.1 p.2) + 1, fun l hl => ?_⟩
    obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    intro u v
    refine hN u v l ?_
    have := Finset.le_sup (f := fun p : B m × B m => N p.1 p.2) (Finset.mem_univ (u, v))
    simp only at this
    omega

abbrev R (m : ℕ) := Aw ⧸ Im m
abbrev mk (m : ℕ) : Aw →+* R m := Ideal.Quotient.mk (Im m)

lemma mk_eq_zero (m : ℕ) (x : Aw) : mk m x = 0 ↔ x ∈ Im m := Ideal.Quotient.eq_zero_iff_mem

/-- the step map -/
def th (m : ℕ) : R m →+* Matrix (B m) (B m) (R (m + 1)) :=
  Ideal.Quotient.lift (Im m) ((mk (m + 1)).mapMatrix.comp (Th m).toRingHom) (by
    intro x hx
    ext u v
    exact (mk_eq_zero _ _).2 ((mem_Im_iff m x).1 hx u v))

lemma th_mk (m : ℕ) (x : Aw) (u v : B m) : th m (mk m x) u v = mk (m + 1) (Th m x u v) := rfl

lemma th_inj (m : ℕ) : Function.Injective (th m) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine (mk_eq_zero m x).2 ((mem_Im_iff m x).2 fun u v => (mk_eq_zero _ _).1 ?_)
  have := congrFun (congrFun hr u) v
  exact this

/-! ### The augmentation -/

lemma fix_left {M : Type} [Monoid M] (f : Gam →* M) (s : M) (h : ∀ a, f (FreeGroup.of a) * s = s) (g : Gam) :
    f g * s = s := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of a => exact h a
  | inv_of a _ => 
    conv_lhs => rw [← h a, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, hx]

def aug0 : C →ₐ[F2] F2 := AddMonoidAlgebra.lift F2 _ _ 1
def aug : Aw →ₐ[F2] F2 := hm 1 1

lemma aug_D (g : Gam) : aug (Dg g) = 1 := hm_D _ _ _
lemma aug_B (g : Gam) : aug (Bg g) = 1 := hm_B _ _ _

lemma aug0_ms (u : ℤ × ℤ × ℤ) : aug0 (ms u) = 1 := by
  unfold aug0 ms; rw [AddMonoidAlgebra.lift_single]; simp

lemma aug0_dgU (u v : ℤ × ℤ × ℤ) : aug0.mapMatrix (dgU u v : M2C) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dgU, aug0_ms]

lemma aug0_trU (i j : Fin 2) (h : i ≠ j) (u : ℤ × ℤ × ℤ) :
    aug0.mapMatrix (trU i j h (ms u - 1) : M2C) = 1 := by
  have h1 : aug0 (ms u - 1) = 0 := by rw [map_sub, aug0_ms, map_one, sub_self]
  show aug0.mapMatrix (1 + Matrix.single i j (ms u - 1)) = 1
  rw [map_add, map_one (aug0.mapMatrix (m := Fin 2))]
  ext a b
  simp [h1]

lemma aug0_rho0 (a : Lt) : aug0.mapMatrix (rho0 a : M2C) = 1 := by
  cases a with
  | t => exact aug0_dgU _ _
  | X => exact aug0_trU 0 1 (by decide) _
  | Y => exact aug0_trU 1 0 (by decide) _
  | p => exact aug0_dgU _ _
  | q => exact aug0_dgU _ _
  | s1 => exact aug0_dgU _ _
  | s2 => exact aug0_dgU _ _
  | r => exact aug0_dgU _ _
  | _ => exact map_one (aug0.mapMatrix (m := Fin 2))

lemma aug0_rho (g : Gam) : aug0.mapMatrix (rho g) = 1 := by
  have := fix_left (((aug0.mapMatrix : M2C →ₐ[F2] Matrix (Fin 2) (Fin 2) F2) : M2C →* Matrix (Fin 2) (Fin 2) F2).comp rho) 1 (fun a => by
    rw [mul_one]
    show aug0.mapMatrix ((FreeGroup.lift rho0 (FreeGroup.of a) : M2Cˣ) : M2C) = 1
    rw [FreeGroup.lift_apply_of]
    exact aug0_rho0 a) g
  rw [mul_one] at this; exact this

lemma aug_ter (x : Aw) : aug0.mapMatrix (ter x) = algebraMap F2 _ (aug x) := by
  refine hm_ext (f := aug0.mapMatrix.comp ter) (g := (Algebra.ofId F2 _).comp aug) ?_ ?_ x
  · intro g
    show aug0.mapMatrix (hm rho 1 (Dg g)) = algebraMap F2 _ (aug (Dg g))
    rw [hm_D, aug_D, map_one, aug0_rho]
  · intro g
    show aug0.mapMatrix (hm rho 1 (Bg g)) = algebraMap F2 _ (aug (Bg g))
    rw [hm_B, aug_B, map_one, MonoidHom.one_apply, map_one]

lemma augM_one (W : Type) [Fintype W] [DecidableEq W] : aug.mapMatrix (1 : Matrix W W Aw) = 1 :=
  map_one (aug.mapMatrix (m := W))

lemma aug_Th_D (m : ℕ) (g : Gam) : aug.mapMatrix (Th m (Dg g)) = 1 := by
  have h : ∀ M : Matrix (B m) (B m) F2, ∀ s : Aw, aug s = 0 → aug.mapMatrix (inc _ Aw M * Matrix.scalar _ s) = 0 := by
    intro M s hs
    ext u v
    simp [Matrix.scalar_apply, Matrix.mul_diagonal, hs]
  rw [Th_D, map_add, map_add, augM_one, h _ _ (by rw [map_sub, aug_D, map_one, sub_self]),
    h _ _ (by rw [map_sub, aug_B, map_one, sub_self]), add_zero, add_zero]

lemma aug_Th_B (m : ℕ) (g : Gam) : aug.mapMatrix (Th m (Bg g)) = bet m g := by
  rw [Th_B]; ext u v
  show aug (algebraMap F2 Aw (bet m g u v)) = _
  rw [AlgHom.commutes]; rfl

lemma bet_of (m : ℕ) (a : Lt) : bet m (FreeGroup.of a) = (bet0 m a : Matrix (B m) (B m) F2) := by
  show ((FreeGroup.lift (bet0 m) (FreeGroup.of a) : (Matrix (B m) (B m) F2)ˣ) : Matrix (B m) (B m) F2) = _
  rw [FreeGroup.lift_apply_of]

lemma blk_single {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V F2) (i : Fin 3) (w : Fin 3 ⊕ V) :
    blk V M * Matrix.single (Sum.inl i) w 1 = Matrix.single (Sum.inl i) w 1 := by
  ext u v
  by_cases h : v = w
  · subst h
    rw [Matrix.mul_single_apply_same]
    rcases u with u | u <;> simp [blk, Matrix.one_apply, Matrix.single_apply, eq_comm]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, Matrix.single_apply_of_col_ne _ _ (Ne.symm h)]

lemma trU_single {W : Type} [Fintype W] [DecidableEq W] (i j k w : W) (h : i ≠ j) (s : F2) (hk : j ≠ k) :
    (trU i j h s : Matrix W W F2) * Matrix.single k w 1 = Matrix.single k w 1 := by
  show (1 + Matrix.single i j s) * Matrix.single k w 1 = _
  rw [add_mul, one_mul, Matrix.single_mul_single_of_ne _ _ _ _ hk, add_zero]

lemma bet0_e3 (m : ℕ) (a : Lt) (w : B m) :
    (bet0 m a : Matrix (B m) (B m) F2) * Matrix.single (e3 m) w 1 = Matrix.single (e3 m) w 1 := by
  cases a with
  | x => exact trU_single (e2 m) (e1 m) _ _ (by simp) _ (by simp)
  | y1 => exact trU_single (d1 m) (e2 m) _ _ (by simp) _ (by simp)
  | y2 => exact trU_single (d2 m) (e2 m) _ _ (by simp) _ (by simp)
  | z1 => exact trU_single (e3 m) (d1 m) _ _ (by simp) _ (by simp)
  | z2 => exact trU_single (e3 m) (d2 m) _ _ (by simp) _ (by simp)
  | _ => exact blk_single _ _ _

lemma bet_e3 (m : ℕ) (g : Gam) (w : B m) :
    bet m g * Matrix.single (e3 m) w 1 = Matrix.single (e3 m) w 1 := by
  refine fix_left (bet m) _ (fun a => ?_) g
  rw [bet_of]
  exact bet0_e3 m a w

lemma aug_Th_e3 (m : ℕ) (x : Aw) :
    aug.mapMatrix (Th m x) * Matrix.single (e3 m) (e3 m) 1 = Matrix.single (e3 m) (e3 m) (aug x) := by
  induction x using Aw_ind with
  | h0 => simp
  | h1 => simp
  | ha x y hx hy => rw [map_add, map_add, add_mul, hx, hy, map_add, Matrix.single_add]
  | hD g x hx => rw [map_mul, map_mul, mul_assoc, hx, aug_Th_D, one_mul, map_mul, aug_D, one_mul]
  | hB g x hx => 
    rw [map_mul, map_mul, mul_assoc, hx, aug_Th_B, map_mul, aug_B, one_mul]
    have h2 : Matrix.single (e3 m) (e3 m) (aug x) = aug x • Matrix.single (e3 m) (e3 m) (1 : F2) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h2, mul_smul_comm, bet_e3]

lemma aug_Th_33 (m : ℕ) (x : Aw) : aug (Th m x (e3 m) (e3 m)) = aug x := by
  have := congrFun (congrFun (aug_Th_e3 m x) (e3 m)) (e3 m)
  simpa using this

lemma aug_of_Z (l m : ℕ) (x : Aw) (h : Z l m x) : aug x = 0 := by
  induction l generalizing m x with
  | zero =>
    have h1 := aug_ter x
    rw [show ter x = 0 from h, map_zero] at h1
    have := congrFun (congrFun h1 0) 0
    simpa [Matrix.algebraMap_matrix_apply] using this.symm
  | succ l ih => rw [← aug_Th_33 m x]; exact ih _ _ (h _ _)

def eps (m : ℕ) : R m →+* F2 := Ideal.Quotient.lift (Im m) aug.toRingHom (by
  rintro x ⟨N, hN⟩
  exact aug_of_Z N m x (hN N le_rfl))

lemma eps_mk (m : ℕ) (x : Aw) : eps m (mk m x) = aug x := rfl

lemma eps_th (m : ℕ) (x : R m) : eps (m + 1) (th m x (e3 m) (e3 m)) = eps m x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact aug_Th_33 m x


/-! ### Contraction -/

/-- span of the two groups -/
def En : Submodule F2 Aw := Submodule.span F2 (Set.range Dg ∪ Set.range Bg)

lemma Dg_mem (g : Gam) : Dg g ∈ En := Submodule.subset_span (Or.inl ⟨g, rfl⟩)
lemma Bg_mem (g : Gam) : Bg g ∈ En := Submodule.subset_span (Or.inr ⟨g, rfl⟩)
lemma one_mem_En : (1 : Aw) ∈ En := by rw [← Dg_one]; exact Dg_mem 1

lemma En_sc (c : F2) : algebraMap F2 Aw c ∈ En := by
  rw [Algebra.algebraMap_eq_smul_one]; exact En.smul_mem _ one_mem_En
lemma En_sc_mul (c : F2) {x : Aw} (h : x ∈ En) : algebraMap F2 Aw c * x ∈ En := by
  rw [← Algebra.smul_def]; exact En.smul_mem _ h
lemma En_mul_sc (c : F2) {x : Aw} (h : x ∈ En) : x * algebraMap F2 Aw c ∈ En := by
  rw [← Algebra.commutes]; exact En_sc_mul c h

lemma inc_scalar_apply {W S : Type} [Fintype W] [DecidableEq W] [Ring S] [Algebra F2 S]
    (M : Matrix W W F2) (s : S) (u v : W) :
    (inc W S M * Matrix.scalar W s) u v = algebraMap F2 S (M u v) * s := by
  simp [Matrix.scalar_apply, Matrix.mul_diagonal, inc_apply]

lemma Th_D_apply (m : ℕ) (g : Gam) (u v : B m) : Th m (Dg g) u v =
    (1 : Matrix (B m) (B m) Aw) u v + algebraMap F2 Aw (aa m u v) * (Dg g - 1)
      + algebraMap F2 Aw (bb m u v) * (Bg g - 1) := by
  rw [Th_D, Matrix.add_apply, Matrix.add_apply, inc_scalar_apply, inc_scalar_apply]

lemma Th_B_apply (m : ℕ) (g : Gam) (u v : B m) : Th m (Bg g) u v = algebraMap F2 Aw (bet m g u v) := by
  rw [Th_B]; rfl

lemma Th_D_En (m : ℕ) (g : Gam) (u v : B m) : Th m (Dg g) u v ∈ En := by
  rw [Th_D_apply]
  refine En.add_mem (En.add_mem ?_ (En_sc_mul _ (En.sub_mem (Dg_mem g) one_mem_En)))
    (En_sc_mul _ (En.sub_mem (Bg_mem g) one_mem_En))
  rw [Matrix.one_apply]; split_ifs
  · exact one_mem_En
  · exact En.zero_mem

/-- products of two elements of `En` have entries in `En` one level down -/
lemma Th_mul_En (m : ℕ) {x y : Aw} (hx : x ∈ En) (hy : y ∈ En) (u v : B m) : Th m (x * y) u v ∈ En := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul, map_zero]; exact En.zero_mem
  | add a b _ _ ha hb => rw [add_mul, map_add]; exact En.add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc, map_smul]; exact En.smul_mem c ha
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero, map_zero]; exact En.zero_mem
    | add a b _ _ ha hb => rw [mul_add, map_add]; exact En.add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm, map_smul]; exact En.smul_mem c ha
    | mem b hb =>
      rcases ha with ⟨g, rfl⟩ | ⟨g, rfl⟩ <;> rcases hb with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rw [← Dg_mul]; exact Th_D_En _ _ _ _
      · rw [map_mul, Matrix.mul_apply]
        refine En.sum_mem fun i _ => ?_
        rw [Th_B_apply]; exact En_mul_sc _ (Th_D_En _ _ _ _)
      · rw [map_mul, Matrix.mul_apply]
        refine En.sum_mem fun i _ => ?_
        rw [Th_B_apply]; exact En_sc_mul _ (Th_D_En _ _ _ _)
      · rw [← Bg_mul, Th_B_apply]; exact En_sc _

lemma Th_En (m : ℕ) {x : Aw} (hx : x ∈ En) (u v : B m) : Th m x u v ∈ En := by
  have := Th_mul_En m hx one_mem_En u v
  rwa [mul_one] at this

lemma Th_pow (m k : ℕ) : ∀ x ∈ (En * En) ^ k, ∀ u v, Th m x u v ∈ En ^ k := by
  induction k with
  | zero =>
    intro x hx u v
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [AlgHom.commutes, pow_zero, Matrix.algebraMap_matrix_apply]
    split_ifs
    · exact Submodule.mem_one.2 ⟨c, rfl⟩
    · exact Submodule.zero_mem _
  | succ k ih =>
    intro x hx u v
    rw [pow_succ] at hx ⊢
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [map_mul, Matrix.mul_apply]
      refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (ih a ha u i) ?_
      induction hb using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb => exact Th_mul_En m ha hb _ _
      | add a _ b _ ha hb => rw [map_add]; exact En.add_mem ha hb
    | add a _ b _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

/-- all entries at depth `l` lie in `En` -/
def Con : ℕ → ℕ → Aw → Prop
  | 0, _, x => x ∈ En
  | l + 1, m, x => ∀ u v, Con l (m + 1) (Th m x u v)

lemma Con_succ (l m : ℕ) (x : Aw) (h : Con l m x) : Con (l + 1) m x := by
  induction l generalizing m x with
  | zero => exact fun u v => Th_En m h u v
  | succ l ih => exact fun u v => ih _ _ (h u v)

lemma Con_mono {l l' m : ℕ} (h : l ≤ l') {x : Aw} (hx : Con l m x) : Con l' m x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact Con_succ _ _ _ ih

lemma Con_pow (l : ℕ) : ∀ m, ∀ x ∈ En ^ (2 ^ l), Con l m x := by
  induction l with
  | zero => intro m x hx; simpa [Con] using hx
  | succ l ih =>
    intro m x hx u v
    refine ih _ _ (Th_pow m _ x ?_ u v)
    rw [← sq, ← pow_mul, mul_comm, ← pow_succ]; exact hx

lemma En_pow_le {k k' : ℕ} (h : k ≤ k') : En ^ k ≤ En ^ k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans fun x hx => ?_
    rw [pow_succ]; simpa using Submodule.mul_mem_mul hx one_mem_En

lemma exists_pow (x : Aw) : ∃ k, x ∈ En ^ k := by
  induction x using Aw_ind with
  | h0 => exact ⟨0, Submodule.zero_mem _⟩
  | h1 => exact ⟨1, by rw [pow_one]; exact one_mem_En⟩
  | ha x y hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨k', hk'⟩ := hy
    exact ⟨max k k', Submodule.add_mem _ (En_pow_le (le_max_left _ _) hk) (En_pow_le (le_max_right _ _) hk')⟩
  | hD g x hx =>
    obtain ⟨k, hk⟩ := hx
    exact ⟨k + 1, by rw [pow_succ']; exact Submodule.mul_mem_mul (Dg_mem g) hk⟩
  | hB g x hx =>
    obtain ⟨k, hk⟩ := hx
    exact ⟨k + 1, by rw [pow_succ']; exact Submodule.mul_mem_mul (Bg_mem g) hk⟩

/-- contraction -/
theorem contraction (m : ℕ) (x : Aw) : ∃ l, Con l m x := by
  obtain ⟨k, hk⟩ := exists_pow x
  exact ⟨k, Con_pow k m x (En_pow_le (Nat.lt_two_pow_self).le hk)⟩

/-! ### Isolation -/

/-- a matrix in the range of the step map -/
def Pm (m : ℕ) : Subring (Matrix (B m) (B m) (R (m + 1))) := (th m).range

/-- scalar matrices in the range -/
def Bs (m : ℕ) : Subring (Matrix (B m) (B m) F2) := (Pm m).comap (inc (B m) (R (m + 1)))

lemma bet_mem (m : ℕ) (g : Gam) : bet m g ∈ Bs m := by
  refine ⟨mk m (Bg g), ?_⟩
  ext u v
  rw [th_mk, Th_B_apply]; rfl

lemma trU_mem (m : ℕ) (a : Lt) (i j : B m) (h : i ≠ j) (e : bet0 m a = trU i j h 1) :
    Matrix.single i j 1 ∈ Bs m := by
  have h1 := (Bs m).sub_mem (bet_mem m (FreeGroup.of a)) (Bs m).one_mem
  rw [bet_of, e] at h1
  have h2 : ((trU i j h 1 : (Matrix (B m) (B m) F2)ˣ) : Matrix (B m) (B m) F2) - 1 = Matrix.single i j 1 := by
    show 1 + Matrix.single i j 1 - 1 = _
    abel
  rwa [h2] at h1

lemma Bs_trans (m : ℕ) {i j k : B m} (h : Matrix.single i j 1 ∈ Bs m) (h' : Matrix.single j k 1 ∈ Bs m) :
    Matrix.single i k 1 ∈ Bs m := by
  have := (Bs m).mul_mem h h'
  rwa [Matrix.single_mul_single_same, one_mul] at this

lemma Bs21 (m : ℕ) : Matrix.single (e2 m) (e1 m) 1 ∈ Bs m := trU_mem m .x _ _ (by simp) rfl
lemma Bsd12 (m : ℕ) : Matrix.single (d1 m) (e2 m) 1 ∈ Bs m := trU_mem m .y1 _ _ (by simp) rfl
lemma Bsd22 (m : ℕ) : Matrix.single (d2 m) (e2 m) 1 ∈ Bs m := trU_mem m .y2 _ _ (by simp) rfl
lemma Bs3d1 (m : ℕ) : Matrix.single (e3 m) (d1 m) 1 ∈ Bs m := trU_mem m .z1 _ _ (by simp) rfl
lemma Bs3d2 (m : ℕ) : Matrix.single (e3 m) (d2 m) 1 ∈ Bs m := trU_mem m .z2 _ _ (by simp) rfl
lemma Bs32 (m : ℕ) : Matrix.single (e3 m) (e2 m) 1 ∈ Bs m := Bs_trans m (Bs3d1 m) (Bsd12 m)
lemma Bs31 (m : ℕ) : Matrix.single (e3 m) (e1 m) 1 ∈ Bs m := Bs_trans m (Bs32 m) (Bs21 m)

lemma dgB_left (m : ℕ) (u : ℤ × ℤ × ℤ) (i : Fin 2) (h : Gn m) (w : B m) :
    blk _ (vpart m (dgU u u : M2C)) * Matrix.single (Sum.inr (i, h)) w 1
      = Matrix.single (Sum.inr (i, red m u + h)) w 1 := by
  ext a b
  by_cases hb : b = w
  · subst hb
    rw [Matrix.mul_single_apply_same]
    rcases a with a | ⟨j, g⟩
    · simp [blk]
    · simp only [blk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.fromBlocks_apply₂₂, vpart_apply, mul_one]
      have : (dgU u u : M2C) j i = if j = i then ms u else 0 := by
        fin_cases j <;> fin_cases i <;> simp [dgU]
      rw [this, Matrix.single_apply]
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, reg_ms]
        by_cases hg : g = red m u + h
        · rw [if_pos hg, if_pos ⟨by rw [hg], rfl⟩]
        · rw [if_neg hg, if_neg]
          rintro ⟨h1, _⟩
          exact hg (by simpa using h1.symm)
      · rw [if_neg hj, map_zero, if_neg]
        · rfl
        · rintro ⟨h1, _⟩
          exact hj (by have := congrArg Prod.fst (Sum.inr.inj h1); exact this.symm)
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, Matrix.single_apply_of_col_ne _ _ (Ne.symm hb)]

lemma dgB_right (m : ℕ) (u : ℤ × ℤ × ℤ) (i : Fin 2) (h : Gn m) (w : B m) :
    Matrix.single w (Sum.inr (i, red m u + h)) 1 * blk _ (vpart m (dgU u u : M2C))
      = Matrix.single w (Sum.inr (i, h)) 1 := by
  ext a b
  by_cases ha : a = w
  · subst ha
    rw [Matrix.single_mul_apply_same]
    rcases b with b | ⟨j, g⟩
    · simp [blk]
    · simp only [blk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.fromBlocks_apply₂₂, vpart_apply, one_mul]
      have : (dgU u u : M2C) i j = if i = j then ms u else 0 := by
        fin_cases j <;> fin_cases i <;> simp [dgU]
      rw [this, Matrix.single_apply]
      by_cases hj : i = j
      · subst hj
        rw [if_pos rfl, reg_ms]
        by_cases hg : g = h
        · rw [if_pos (by rw [hg]), if_pos ⟨rfl, by rw [hg]⟩]
        · rw [if_neg (fun h2 => hg (add_left_cancel h2).symm), if_neg]
          rintro ⟨_, h1⟩
          exact hg (by simpa using h1.symm)
      · rw [if_neg hj, map_zero, if_neg]
        · rfl
        · rintro ⟨_, h1⟩
          exact hj (by have := congrArg Prod.fst (Sum.inr.inj h1); exact this)
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha, Matrix.single_apply_of_row_ne (Ne.symm ha)]

lemma dg_mem (m : ℕ) (l : Lt) (u : ℤ × ℤ × ℤ) (hl : bet0 m l = Units.map ((blk _).comp (vpart m : M2C →* _)) (dgU u u)) :
    blk _ (vpart m (dgU u u : M2C)) ∈ Bs m := by
  have := bet_mem m (FreeGroup.of l)
  rw [bet_of, hl] at this
  exact this

lemma Bs_shift1 (m : ℕ) (u : ℤ × ℤ × ℤ) (hu : blk _ (vpart m (dgU u u : M2C)) ∈ Bs m) (i : Fin 2) (h : Gn m) (w : B m)
    (hh : Matrix.single (Sum.inr (i, h)) w 1 ∈ Bs m) (k : ℕ) :
    Matrix.single (Sum.inr (i, k • red m u + h)) w 1 ∈ Bs m := by
  induction k with
  | zero => simpa using hh
  | succ k ih =>
    have := (Bs m).mul_mem hu ih
    rw [dgB_left] at this
    rwa [succ_nsmul', add_assoc]

lemma Bs_shift2 (m : ℕ) (u : ℤ × ℤ × ℤ) (hu : blk _ (vpart m (dgU u u : M2C)) ∈ Bs m) (i : Fin 2) (h : Gn m) (w : B m)
    (k : ℕ) (hh : Matrix.single w (Sum.inr (i, k • red m u + h)) 1 ∈ Bs m) :
    Matrix.single w (Sum.inr (i, h)) 1 ∈ Bs m := by
  induction k with
  | zero => simpa using hh
  | succ k ih =>
    refine ih ?_
    have := (Bs m).mul_mem hh hu
    rwa [succ_nsmul', add_assoc, dgB_right] at this

lemma Gn_dec (m : ℕ) (g : Gn m) : g = g.1.val • red m (1, 0, 0) + (g.2.1.val • red m (0, 1, 0) + (g.2.2.val • red m (0, 0, 1) + 0)) := by
  obtain ⟨a, b, c⟩ := g
  simp [red]

lemma Bs_V1 (m : ℕ) (i : Fin 2) (g : Gn m) (w : B m) (h : Matrix.single (Sum.inr (i, 0)) w 1 ∈ Bs m) :
    Matrix.single (Sum.inr (i, g)) w 1 ∈ Bs m := by
  rw [Gn_dec m g]
  exact Bs_shift1 m _ (dg_mem m .s1 _ rfl) _ _ _ (Bs_shift1 m _ (dg_mem m .s2 _ rfl) _ _ _
    (Bs_shift1 m _ (dg_mem m .r _ rfl) _ _ _ h _) _) _

lemma Bs_V2 (m : ℕ) (i : Fin 2) (g : Gn m) (w : B m) (h : Matrix.single w (Sum.inr (i, 0)) 1 ∈ Bs m) :
    Matrix.single w (Sum.inr (i, g)) 1 ∈ Bs m := by
  have h1 := Gn_dec m (-g)
  refine Bs_shift2 m _ (dg_mem m .s1 _ rfl) _ _ _ (-g).1.val (Bs_shift2 m _ (dg_mem m .s2 _ rfl) _ _ _ (-g).2.1.val
    (Bs_shift2 m _ (dg_mem m .r _ rfl) _ _ _ (-g).2.2.val ?_))
  have h2 : (-g).2.2.val • red m (0, 0, 1) + ((-g).2.1.val • red m (0, 1, 0) + ((-g).1.val • red m (1, 0, 0) + g)) = 0 := by
    rw [add_zero] at h1
    calc _ = ((-g).1.val • red m (1, 0, 0) + ((-g).2.1.val • red m (0, 1, 0) + (-g).2.2.val • red m (0, 0, 1))) + g := by abel
      _ = -g + g := by rw [← h1]
      _ = 0 := neg_add_cancel g
  rw [h2]; exact h

lemma Bs_col1 (m : ℕ) (u : B m) (hu : u ≠ e1 m) : Matrix.single u (e1 m) 1 ∈ Bs m := by
  rcases u with u | ⟨i, g⟩
  · fin_cases u
    · exact absurd rfl hu
    · exact Bs21 m
    · exact Bs31 m
  · refine Bs_V1 m i g _ ?_
    fin_cases i
    · exact Bs_trans m (Bsd12 m) (Bs21 m)
    · exact Bs_trans m (Bsd22 m) (Bs21 m)

lemma Bs_row3 (m : ℕ) (v : B m) (hv : v ≠ e3 m) : Matrix.single (e3 m) v 1 ∈ Bs m := by
  rcases v with u | ⟨i, g⟩
  · fin_cases u
    · exact Bs31 m
    · exact Bs32 m
    · exact absurd rfl hv
  · refine Bs_V2 m i g _ ?_
    fin_cases i
    · exact Bs3d1 m
    · exact Bs3d2 m

section Iso
variable (m : ℕ)

/-- `|u><v| s` lies in the range -/
def T (u v : B m) (s : R (m + 1)) : Prop := Matrix.single u v s ∈ Pm m

lemma T_add {u v : B m} {s t : R (m + 1)} (h : T m u v s) (h' : T m u v t) : T m u v (s + t) := by
  unfold T; rw [Matrix.single_add]; exact (Pm m).add_mem h h'
lemma T_zero (u v : B m) : T m u v 0 := by
  unfold T; rw [Matrix.single_zero]; exact (Pm m).zero_mem

lemma inc_single (S : Type) [Ring S] [Algebra F2 S] (u v : B m) :
    inc (B m) S (Matrix.single u v 1) = Matrix.single u v 1 := by
  unfold inc; rw [RingHom.mapMatrix_apply, Matrix.map_single]
  · rw [map_one]

lemma Bs_P {u v : B m} (h : Matrix.single u v 1 ∈ Bs m) : Matrix.single u v (1 : R (m + 1)) ∈ Pm m := by
  have : inc (B m) (R (m + 1)) (Matrix.single u v 1) ∈ Pm m := h
  rwa [inc_single] at this

lemma T_right {u v w : B m} {s : R (m + 1)} (h : T m u v s) (h' : Matrix.single v w 1 ∈ Bs m) : T m u w s := by
  have := (Pm m).mul_mem h (Bs_P m h')
  rwa [Matrix.single_mul_single_same, mul_one] at this
lemma T_left {u v w : B m} {s : R (m + 1)} (h : T m u v s) (h' : Matrix.single w u 1 ∈ Bs m) : T m w v s := by
  have := (Pm m).mul_mem (Bs_P m h') h
  rwa [Matrix.single_mul_single_same, one_mul] at this

/-- `aa r + bb r'` -/
def EE (r r' : R (m + 1)) : Matrix (B m) (B m) (R (m + 1)) :=
  (Matrix.single (e1 m) (e1 m) r + Matrix.single (e1 m) (e2 m) r + Matrix.single (e1 m) (e3 m) r
    + Matrix.single (e1 m) (d1 m) r) +
  (Matrix.single (e1 m) (e2 m) r' + Matrix.single (e1 m) (e3 m) r' + Matrix.single (e2 m) (e2 m) r'
    + Matrix.single (e2 m) (e3 m) r')

lemma single_scalar (S : Type) [Ring S] (u v : B m) (r : S) :
    Matrix.single u v 1 * Matrix.scalar (B m) r = Matrix.single u v r := by
  ext a b
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- the generators one level down -/
def dr (g : Gam) : R (m + 1) := mk (m + 1) (Dg g) - 1
def br (g : Gam) : R (m + 1) := mk (m + 1) (Bg g) - 1

lemma th_D (g : Gam) : th m (mk m (Dg g)) - 1 = EE m (dr m g) (br m g) := by
  have h1 : th m (mk m (Dg g)) = 1 + inc _ _ (aa m) * Matrix.scalar _ (dr m g) + inc _ _ (bb m) * Matrix.scalar _ (br m g) := by
    ext u v
    rw [th_mk, Th_D_apply, Matrix.add_apply, Matrix.add_apply, inc_scalar_apply, inc_scalar_apply]
    simp only [map_add, map_mul, dr, br, map_sub, map_one]
    congr 2
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [h1]
  unfold aa bb EE
  simp only [map_add, inc_single, add_mul, single_scalar]
  abel

lemma EE_mem (g : Gam) : EE m (dr m g) (br m g) ∈ Pm m := by
  rw [← th_D]; exact (Pm m).sub_mem ⟨_, rfl⟩ (Pm m).one_mem

lemma T_of_add {M N : Matrix (B m) (B m) (R (m + 1))} (h : M + N ∈ Pm m) (h' : N ∈ Pm m) : M ∈ Pm m := by
  have := (Pm m).sub_mem h h'
  rwa [add_sub_cancel_right] at this

lemma mul2E (s r r' : R (m + 1)) (u : B m) : Matrix.single u (e2 m) s * EE m r r' =
    Matrix.single u (e2 m) (s * r') + Matrix.single u (e3 m) (s * r') := by
  simp [EE, mul_add]
lemma mul1E (s r r' : R (m + 1)) (u : B m) : Matrix.single u (e1 m) s * EE m r r' =
    Matrix.single u (e1 m) (s * r) + Matrix.single u (e2 m) (s * r) + Matrix.single u (e3 m) (s * r)
      + Matrix.single u (d1 m) (s * r) + (Matrix.single u (e2 m) (s * r') + Matrix.single u (e3 m) (s * r')) := by
  simp [EE, mul_add]
lemma Emul3 (s r r' : R (m + 1)) (v : B m) : EE m r r' * Matrix.single (e3 m) v s =
    Matrix.single (e1 m) v (r * s) + (Matrix.single (e1 m) v (r' * s) + Matrix.single (e2 m) v (r' * s)) := by
  simp [EE, add_mul]
lemma Emuld (s r r' : R (m + 1)) (v : B m) : EE m r r' * Matrix.single (d1 m) v s =
    Matrix.single (e1 m) v (r * s) := by
  simp [EE, add_mul]

variable {m}

lemma T32_step {s : R (m + 1)} (h : T m (e3 m) (e2 m) s) (g : Gam) :
    T m (e3 m) (e2 m) (dr m g * s) ∧ T m (e3 m) (e2 m) (br m g * s) := by
  have hb : T m (e3 m) (e2 m) (br m g * s) := by
    have h1 := (Pm m).mul_mem ((Pm m).mul_mem (Bs_P m (Bs32 m)) (EE_mem m g)) h
    rw [mul2E] at h1
    unfold T
    simpa [add_mul] using h1
  refine ⟨?_, hb⟩
  have h1 := (Pm m).mul_mem ((Pm m).mul_mem (Bs_P m (Bs31 m)) (EE_mem m g)) h
  rw [mul1E] at h1
  refine T_of_add m ?_ hb
  simpa [add_mul] using h1

/-- (i) -/
lemma T32 (s : R (m + 1)) : T m (e3 m) (e2 m) s := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective s
  induction x using Aw_ind with
  | h0 => rw [map_zero]; exact T_zero m _ _
  | h1 => rw [map_one]; exact Bs_P m (Bs32 m)
  | ha x y hx hy => rw [map_add]; exact T_add m hx hy
  | hD g x hx =>
    have : mk (m + 1) (Dg g * x) = dr m g * mk (m + 1) x + mk (m + 1) x := by
      rw [map_mul, dr, sub_mul, one_mul, sub_add_cancel]
    exact this ▸ T_add m (T32_step hx g).1 hx
  | hB g x hx =>
    have : mk (m + 1) (Bg g * x) = br m g * mk (m + 1) x + mk (m + 1) x := by
      rw [map_mul, br, sub_mul, one_mul, sub_add_cancel]
    exact this ▸ T_add m (T32_step hx g).2 hx

lemma T31 (s : R (m + 1)) : T m (e3 m) (e1 m) s := T_right m (T32 s) (Bs21 m)

lemma T33_b (s : R (m + 1)) (g : Gam) : T m (e3 m) (e3 m) (s * br m g) := by
  have h1 := (Pm m).mul_mem (T32 s) (EE_mem m g)
  rw [mul2E, add_comm (Matrix.single (e3 m) (e2 m) (s * br m g))] at h1
  exact T_of_add m h1 (T32 _)

lemma T33_d (s : R (m + 1)) (g : Gam) : T m (e3 m) (e3 m) (s * dr m g) := by
  have h1 := (Pm m).mul_mem (T31 s) (EE_mem m g)
  rw [mul1E] at h1
  have h2 := T_of_add m h1 ((Pm m).add_mem (T32 _) (T33_b s g))
  have h3 : Matrix.single (e3 m) (e3 m) (s * dr m g) + Matrix.single (e3 m) (d1 m) (s * dr m g) ∈ Pm m := by
    refine T_of_add m (N := Matrix.single (e3 m) (e1 m) (s * dr m g) + Matrix.single (e3 m) (e2 m) (s * dr m g)) ?_
      ((Pm m).add_mem (T31 _) (T32 _))
    convert h2 using 1
    abel
  have h4 := (Pm m).mul_mem h3 (Bs_P m (Bs3d1 m))
  refine T_of_add m h3 ?_
  simpa [add_mul] using h4

lemma T3_all {s : R (m + 1)} (h : T m (e3 m) (e3 m) s) (v : B m) : T m (e3 m) v s := by
  by_cases hv : v = e3 m
  · rw [hv]; exact h
  · exact T_right m h (Bs_row3 m v hv)

end Iso

/-! ### The augmentation ideal -/

lemma eps_dr (m : ℕ) (g : Gam) : eps (m + 1) (dr m g) = 0 := by
  rw [dr, map_sub, eps_mk, aug_D, map_one, sub_self]
lemma eps_br (m : ℕ) (g : Gam) : eps (m + 1) (br m g) = 0 := by
  rw [br, map_sub, eps_mk, aug_B, map_one, sub_self]

lemma ker_ind_left {m : ℕ} {P : R (m + 1) → Prop} (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hd : ∀ g s, P (dr m g * s)) (hb : ∀ g s, P (br m g * s)) (s : R (m + 1)) (hs : eps (m + 1) s = 0) : P s := by
  have key : ∀ x : Aw, P (mk (m + 1) x - algebraMap F2 _ (aug x)) := by
    intro x
    induction x using Aw_ind with
    | h0 => simpa using h0
    | h1 => simpa using h0
    | ha x y hx hy =>
      have := ha _ _ hx hy
      rw [map_add, map_add, map_add]; convert this using 1; abel
    | hD g x hx =>
      have := ha _ _ (hd g (mk (m + 1) x)) hx
      rw [map_mul, map_mul, aug_D, one_mul]; convert this using 1
      rw [dr]; noncomm_ring
    | hB g x hx =>
      have := ha _ _ (hb g (mk (m + 1) x)) hx
      rw [map_mul, map_mul, aug_B, one_mul]; convert this using 1
      rw [br]; noncomm_ring
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective s
  have := key x
  rw [show aug x = 0 from hs, map_zero, sub_zero] at this
  exact this

lemma ker_ind_right {m : ℕ} {P : R (m + 1) → Prop} (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hd : ∀ g s, P (s * dr m g)) (hb : ∀ g s, P (s * br m g)) (s : R (m + 1)) (hs : eps (m + 1) s = 0) : P s := by
  have hl : ∀ x : R (m + 1), (∃ y c, (∀ t, P (t * y)) ∧ eps (m + 1) y = 0 ∧ x = y + algebraMap F2 _ c) := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction x using Aw_ind with
    | h0 => exact ⟨0, 0, fun t => by simpa using h0, map_zero _, by simp⟩
    | h1 => exact ⟨0, 1, fun t => by simpa using h0, map_zero _, by simp⟩
    | ha x y hx hy =>
      obtain ⟨a, c, h2, he, h3⟩ := hx
      obtain ⟨a', c', h2', he', h3'⟩ := hy
      exact ⟨a + a', c + c', fun t => by rw [mul_add]; exact ha _ _ (h2 t) (h2' t), by
        rw [map_add, he, he', add_zero], by
        rw [map_add, h3, h3', map_add]; abel⟩
    | hD g x hx =>
      obtain ⟨a, c, h2, he, h3⟩ := hx
      refine ⟨mk (m + 1) (Dg g) * a + algebraMap F2 _ c * dr m g, c, fun t => ?_, ?_, ?_⟩
      · rw [mul_add, ← mul_assoc, ← mul_assoc]; exact ha _ _ (h2 _) (hd _ _)
      · rw [map_add, map_mul, map_mul, he, eps_dr, mul_zero, mul_zero, add_zero]
      · rw [map_mul, h3, dr, mul_add, mul_sub, mul_one, ← Algebra.commutes c (mk (m + 1) (Dg g))]; abel
    | hB g x hx =>
      obtain ⟨a, c, h2, he, h3⟩ := hx
      refine ⟨mk (m + 1) (Bg g) * a + algebraMap F2 _ c * br m g, c, fun t => ?_, ?_, ?_⟩
      · rw [mul_add, ← mul_assoc, ← mul_assoc]; exact ha _ _ (h2 _) (hb _ _)
      · rw [map_add, map_mul, map_mul, he, eps_br, mul_zero, mul_zero, add_zero]
      · rw [map_mul, h3, br, mul_add, mul_sub, mul_one, ← Algebra.commutes c (mk (m + 1) (Bg g))]; abel
  obtain ⟨y, c, h1, h2, rfl⟩ := hl s
  have hc : c = 0 := by
    have h4 : eps (m + 1) (algebraMap F2 _ c) = c := by
      show aug (algebraMap F2 _ c) = c
      rw [AlgHom.commutes]; rfl
    rw [map_add, h2, zero_add, h4] at hs
    exact hs
  rw [hc, map_zero, add_zero]
  simpa using h1 1

/-! ### Powers of the augmentation ideal -/
section Jpow
variable {A : Type} [Ring A] (ε : A →+* F2)

lemma Jp_left (c : ℕ) (s : A) {b : A} (hb : b ∈ Jp ε c) : s * b ∈ Jp ε c := by
  cases c with
  | zero => exact AddSubgroup.mem_top _
  | succ c =>
    induction hb using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨s * a, b, by rw [map_mul, ha, mul_zero], hb, (mul_assoc _ _ _).symm⟩
    | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact AddSubgroup.add_mem _ hx hy
    | neg x _ hx => rw [mul_neg]; exact AddSubgroup.neg_mem _ hx

lemma Jp_right (c : ℕ) (s : A) {b : A} (hb : b ∈ Jp ε c) : b * s ∈ Jp ε c := by
  induction c generalizing b with
  | zero => exact AddSubgroup.mem_top _
  | succ c ih =>
    induction hb using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨a, b * s, ha, ih hb, mul_assoc _ _ _⟩
    | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact AddSubgroup.add_mem _ hx hy
    | neg x _ hx => rw [neg_mul]; exact AddSubgroup.neg_mem _ hx

lemma Jp_mul {c : ℕ} {a b : A} (ha : ε a = 0) (hb : b ∈ Jp ε c) : a * b ∈ Jp ε (c + 1) :=
  AddSubgroup.subset_closure ⟨a, b, ha, hb, rfl⟩

lemma Jp_ker {c : ℕ} {a : A} (ha : a ∈ Jp ε (c + 1)) : ε a = 0 := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    rw [map_mul, ha, zero_mul]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]

lemma Jp_one {a : A} (ha : ε a = 0) : a ∈ Jp ε 1 := by
  have h1 : (1 : A) ∈ Jp ε 0 := AddSubgroup.mem_top _
  have h2 := Jp_mul ε ha h1
  rwa [mul_one] at h2

/-- `J^(c+d)` is spanned by products -/
lemma Jp_split (c d : ℕ) {P : A → Prop} (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y)) (hn : ∀ x, P x → P (-x))
    (h : ∀ a ∈ Jp ε c, ∀ b ∈ Jp ε d, P (a * b)) : ∀ x ∈ Jp ε (c + d), P x := by
  induction c generalizing P with
  | zero =>
    intro x hx
    rw [zero_add] at hx
    simpa using h 1 (AddSubgroup.mem_top _) x hx
  | succ c ih =>
    intro x hx
    rw [show c + 1 + d = (c + d) + 1 by omega] at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, ha', hb, rfl⟩ := hx
      refine ih (P := fun b => P (a * b)) (by rwa [mul_zero]) (fun x y hx hy => by rw [mul_add]; exact ha _ _ hx hy)
        (fun x hx => by rw [mul_neg]; exact hn _ hx) (fun x hx y hy => ?_) b hb
      rw [← mul_assoc]; exact h _ (Jp_mul ε ha' hx) _ hy
    | zero => exact h0
    | add x y _ _ hx hy => exact ha _ _ hx hy
    | neg x _ hx => exact hn _ hx

end Jpow

/-! ### Isolation, conclusion -/
section Iso2
variable {m : ℕ}

lemma T3J (s : R (m + 1)) (hs : eps (m + 1) s = 0) : ∀ v : B m, T m (e3 m) v s := by
  refine ker_ind_right (P := fun s => ∀ v : B m, T m (e3 m) v s) (fun v => T_zero m _ _) (fun x y hx hy v => T_add m (hx v) (hy v))
    (fun g s v => T3_all (T33_d s g) v) (fun g s v => T3_all (T33_b s g) v) s hs

lemma Jp_dec {c : ℕ} {P : R (m + 1) → Prop} (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y)) (hn : ∀ x, P x → P (-x))
    (h : ∀ g, ∀ t ∈ Jp (eps (m + 1)) c, P (dr m g * t) ∧ P (br m g * t)) : ∀ x ∈ Jp (eps (m + 1)) (c + 1), P x := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, ha', hb, rfl⟩ := hx
    refine ker_ind_left (P := fun a => P (a * b)) (by rwa [zero_mul]) (fun x y hx hy => by rw [add_mul]; exact ha _ _ hx hy)
      (fun g s => ?_) (fun g s => ?_) a ha'
    · rw [mul_assoc]; exact (h g _ (Jp_left _ _ s hb)).1
    · rw [mul_assoc]; exact (h g _ (Jp_left _ _ s hb)).2
  | zero => exact h0
  | add x y _ _ hx hy => exact ha _ _ hx hy
  | neg x _ hx => exact hn _ hx

lemma T_neg {u v : B m} {s : R (m + 1)} (h : T m u v s) : T m u v (-s) := by
  unfold T; rw [← Matrix.single_neg]; exact (Pm m).neg_mem h

lemma Td1 (v : B m) (s : R (m + 1)) (hs : s ∈ Jp (eps (m + 1)) 2) : T m (d1 m) v s := by
  refine Jp_dec (c := 1) (P := fun s => T m (d1 m) v s) (T_zero m _ _) (fun x y => T_add m) (fun x => T_neg) (fun g t ht => ?_) s hs
  have h0 := T3J t (Jp_ker _ ht) v
  have h1 := (Pm m).mul_mem (EE_mem m g) h0
  rw [Emul3] at h1
  have hb : T m (d1 m) v (br m g * t) := by
    have h2 := (Pm m).mul_mem (Bs_P m (Bsd12 m)) h1
    unfold T
    simpa [mul_add] using h2
  refine ⟨T_of_add m ?_ hb, hb⟩
  have h2 := (Pm m).mul_mem (Bs_P m (Bs_trans m (Bsd12 m) (Bs21 m))) h1
  simpa [mul_add] using h2

lemma T1_all {v : B m} {s : R (m + 1)} (h : T m (e1 m) v s) (u : B m) : T m u v s := by
  by_cases hu : u = e1 m
  · rw [hu]; exact h
  · exact T_left m h (Bs_col1 m u hu)

lemma T_full (u v : B m) (s : R (m + 1)) (hs : s ∈ Jp (eps (m + 1)) 3) : T m u v s := by
  refine Jp_dec (c := 2) (P := fun s => T m u v s) (T_zero m _ _) (fun x y => T_add m) (fun x => T_neg) (fun g t ht => ?_) s hs
  have hd : T m (e1 m) v (dr m g * t) := by
    have h1 := (Pm m).mul_mem (EE_mem m g) (Td1 v t ht)
    rwa [Emuld] at h1
  have h1 := (Pm m).mul_mem (EE_mem m g) (T3J t (Jp_ker _ ht) v)
  rw [Emul3, add_comm (Matrix.single (e1 m) v (dr m g * t))] at h1
  have h2 := T_of_add m h1 hd
  have h3 : T m (e2 m) v (br m g * t) := by
    have h3 := (Pm m).mul_mem (Bs_P m (Bs21 m)) h2
    unfold T
    simpa [mul_add] using h3
  exact ⟨T1_all hd u, T1_all (T_of_add m h2 h3) u⟩

/-- isolation: matrices over `J^3` come from `J` -/
theorem isolation (M : Matrix (B m) (B m) (R (m + 1))) (hM : ∀ u v, M u v ∈ Jp (eps (m + 1)) 3) :
    ∃ r, eps m r = 0 ∧ th m r = M := by
  have : M ∈ Pm m := by
    rw [Matrix.matrix_eq_sum_single M]
    exact (Pm m).sum_mem fun i _ => (Pm m).sum_mem fun j _ => T_full i j _ (hM i j)
  obtain ⟨r, hr⟩ := this
  refine ⟨r, ?_, hr⟩
  rw [← eps_th m r, hr]
  exact Jp_ker _ (hM _ _)

end Iso2

/-! ### Nilpotency of the finite image -/

/-- block triangular shape, `K` acting on `V`, all other diagonal entries `c` -/
structure Tri (n : ℕ) (M : Matrix (B n) (B n) F2) (K : M2C) (c : F2) : Prop where
  h11 : M (e1 n) (e1 n) = c
  h22 : M (e2 n) (e2 n) = c
  h33 : M (e3 n) (e3 n) = c
  h12 : M (e1 n) (e2 n) = 0
  h13 : M (e1 n) (e3 n) = 0
  h23 : M (e2 n) (e3 n) = 0
  h1V : ∀ q, M (e1 n) (Sum.inr q) = 0
  h2V : ∀ q, M (e2 n) (Sum.inr q) = 0
  hV3 : ∀ p, M (Sum.inr p) (e3 n) = 0
  hVV : ∀ p q, M (Sum.inr p) (Sum.inr q) = vpart n K p q

lemma Tri.add {n : ℕ} {M M' : Matrix (B n) (B n) F2} {K K' : M2C} {c c' : F2} (h : Tri n M K c) (h' : Tri n M' K' c') :
    Tri n (M + M') (K + K') (c + c') := by
  constructor <;> intros <;> simp only [Matrix.add_apply, map_add, h.h11, h.h22, h.h33, h.h12, h.h13, h.h23, h.h1V, h.h2V, h.hV3, h.hVV,
    h'.h11, h'.h22, h'.h33, h'.h12, h'.h13, h'.h23, h'.h1V, h'.h2V, h'.hV3, h'.hVV, add_zero]

lemma Tri.mul {n : ℕ} {M M' : Matrix (B n) (B n) F2} {K K' : M2C} {c c' : F2} (h : Tri n M K c) (h' : Tri n M' K' c') :
    Tri n (M * M') (K * K') (c * c') := by
  constructor <;> intros <;> simp only [Matrix.mul_apply, map_mul, Fintype.sum_sum_type, Fin.sum_univ_three, h.h11, h.h22, h.h33, h.h12, h.h13, h.h23, h.h1V, h.h2V, h.hV3, h.hVV,
    h'.h11, h'.h22, h'.h33, h'.h12, h'.h13, h'.h23, h'.h1V, h'.h2V, h'.hV3, h'.hVV, add_zero, zero_add, mul_zero, zero_mul, Finset.sum_const_zero]

lemma Tri.one (n : ℕ) : Tri n 1 1 1 := by
  constructor <;> intros <;> simp [Matrix.one_apply]

lemma Tri.zero (n : ℕ) : Tri n 0 0 0 := by
  constructor <;> intros <;> simp

lemma Tri.blk (n : ℕ) (K : M2C) : Tri n (blk _ (vpart n K)) K 1 := by
  constructor <;> intros <;> simp [MO.Tw.blk]

lemma Tri.x (n : ℕ) : Tri n (1 + Matrix.single (e2 n) (e1 n) 1) 1 1 := by
  constructor <;> intros <;> simp [Matrix.one_apply]
lemma Tri.y (n : ℕ) (i : Fin 2) : Tri n (1 + Matrix.single (Sum.inr (i, 0)) (e2 n) 1) 1 1 := by
  constructor <;> intros <;> simp [Matrix.one_apply]
lemma Tri.z (n : ℕ) (i : Fin 2) : Tri n (1 + Matrix.single (e3 n) (Sum.inr (i, 0)) 1) 1 1 := by
  constructor <;> intros <;> simp [Matrix.one_apply]

lemma trU_inv {W : Type} [Fintype W] [DecidableEq W] (i j : W) (h : i ≠ j) :
    (((trU i j h 1 : (Matrix W W F2)ˣ)⁻¹ : (Matrix W W F2)ˣ) : Matrix W W F2) = 1 + Matrix.single i j 1 := by
  show 1 - Matrix.single i j 1 = _
  rw [sub_eq_iff_eq_add, add_assoc, two0, add_zero]

lemma Tri.bet0 (n : ℕ) (a : Lt) : Tri n (MO.Tw.bet0 n a : Matrix (B n) (B n) F2) (rho0 a : M2C) 1 := by
  cases a with
  | x => exact Tri.x n
  | y1 => exact Tri.y n 0
  | y2 => exact Tri.y n 1
  | z1 => exact Tri.z n 0
  | z2 => exact Tri.z n 1
  | _ => exact Tri.blk n _

lemma Tri.bet0_inv (n : ℕ) (a : Lt) : Tri n (((MO.Tw.bet0 n a)⁻¹ : (Matrix (B n) (B n) F2)ˣ) : Matrix (B n) (B n) F2)
    (((rho0 a)⁻¹ : M2Cˣ) : M2C) 1 := by
  cases a with
  | x => 
    have := Tri.x n
    rw [← trU_inv (e2 n) (e1 n) (by simp)] at this; exact this
  | y1 =>
    have := Tri.y n 0
    rw [← trU_inv (Sum.inr (0, 0)) (e2 n) (by simp)] at this; exact this
  | y2 =>
    have := Tri.y n 1
    rw [← trU_inv (Sum.inr (1, 0)) (e2 n) (by simp)] at this; exact this
  | z1 =>
    have := Tri.z n 0
    rw [← trU_inv (e3 n) (Sum.inr (0, 0)) (by simp)] at this; exact this
  | z2 =>
    have := Tri.z n 1
    rw [← trU_inv (e3 n) (Sum.inr (1, 0)) (by simp)] at this; exact this
  | _ => exact Tri.blk n _

lemma Tri.bet (n : ℕ) (g : Gam) : Tri n (MO.Tw.bet n g) (rho g) 1 := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [map_one, map_one]; exact Tri.one n
  | of a =>
    rw [bet_of]
    have : rho (FreeGroup.of a) = (rho0 a : M2C) := by
      show ((FreeGroup.lift rho0 (FreeGroup.of a) : M2Cˣ) : M2C) = _
      rw [FreeGroup.lift_apply_of]
    rw [this]; exact Tri.bet0 n a
  | inv_of a _ =>
    have h1 : rho (FreeGroup.of a)⁻¹ = (((rho0 a)⁻¹ : M2Cˣ) : M2C) := by
      show ((FreeGroup.lift rho0 (FreeGroup.of a)⁻¹ : M2Cˣ) : M2C) = _
      rw [map_inv, FreeGroup.lift_apply_of]
    have h2 : MO.Tw.bet n (FreeGroup.of a)⁻¹ = (((MO.Tw.bet0 n a)⁻¹ : (Matrix (B n) (B n) F2)ˣ) : Matrix (B n) (B n) F2) := by
      show ((FreeGroup.lift (MO.Tw.bet0 n) (FreeGroup.of a)⁻¹ : (Matrix (B n) (B n) F2)ˣ) : Matrix (B n) (B n) F2) = _
      rw [map_inv, FreeGroup.lift_apply_of]
    rw [h1, h2]; exact Tri.bet0_inv n a
  | mul x y hx hy =>
    rw [map_mul, map_mul]
    simpa using hx.mul hy

/-- `D ↦ 1`, `beta ↦ rho` -/
def Kx : Aw →ₐ[F2] M2C := hm 1 rho

/-- the finite matrix of `x` with entries augmented -/
def Bm (m : ℕ) (x : Aw) : Matrix (B m) (B m) F2 := aug.mapMatrix (Th m x)

lemma Bm_mul (m : ℕ) (x y : Aw) : Bm m (x * y) = Bm m x * Bm m y := by
  unfold Bm; rw [map_mul]; exact map_mul (aug.mapMatrix (m := B m)) _ _
lemma Bm_add (m : ℕ) (x y : Aw) : Bm m (x + y) = Bm m x + Bm m y := by
  unfold Bm; rw [map_add]; exact map_add (aug.mapMatrix (m := B m)) _ _

lemma Tri_all (m : ℕ) (x : Aw) : Tri m (Bm m x) (Kx x) (aug x) := by
  induction x using Aw_ind with
  | h0 =>
    have : Bm m 0 = 0 := by unfold Bm; rw [map_zero]; exact map_zero (aug.mapMatrix (m := B m))
    rw [this, map_zero, map_zero]; exact Tri.zero m
  | h1 =>
    have : Bm m 1 = 1 := by unfold Bm; rw [map_one]; exact augM_one (B m)
    rw [this, map_one, map_one]; exact Tri.one m
  | ha x y hx hy => rw [Bm_add, map_add, map_add]; exact hx.add hy
  | hD g x hx =>
    rw [Bm_mul, map_mul, map_mul]
    refine Tri.mul ?_ hx
    rw [show Bm m (Dg g) = 1 from aug_Th_D m g, show Kx (Dg g) = 1 from hm_D _ _ _, aug_D]
    exact Tri.one m
  | hB g x hx =>
    rw [Bm_mul, map_mul, map_mul]
    refine Tri.mul ?_ hx
    rw [show Bm m (Bg g) = bet m g from aug_Th_B m g, show Kx (Bg g) = rho g from hm_B _ _ _, aug_B]
    exact Tri.bet m g

lemma aug_Kx (x : Aw) : aug0.mapMatrix (Kx x) = algebraMap F2 _ (aug x) := by
  refine hm_ext (f := aug0.mapMatrix.comp Kx) (g := (Algebra.ofId F2 _).comp aug) ?_ ?_ x
  · intro g
    show aug0.mapMatrix (hm 1 rho (Dg g)) = algebraMap F2 _ (aug (Dg g))
    rw [hm_D, aug_D, map_one, MonoidHom.one_apply, map_one]
  · intro g
    show aug0.mapMatrix (hm 1 rho (Bg g)) = algebraMap F2 _ (aug (Bg g))
    rw [hm_B, aug_B, map_one, aug0_rho]

lemma C_two : (2 : C) = 0 := by
  rw [← one_add_one_eq_two]; exact two0 (1 : C)

lemma C_frob (k : ℕ) (x y : C) : (x + y) ^ 2 ^ k = x ^ 2 ^ k + y ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    linear_combination (x ^ 2 ^ k * y ^ 2 ^ k) * C_two

lemma ms_pow (u : ℤ × ℤ × ℤ) (k : ℕ) : ms u ^ k = ms (k • u) := by
  induction k with
  | zero => rw [pow_zero, zero_smul, ms_zero]
  | succ k ih => rw [pow_succ, ih, ms_mul, succ_nsmul]

lemma reg_pow_ms (n : ℕ) (g : ℤ × ℤ × ℤ) : reg n (ms g ^ 2 ^ (n + 1)) = 1 := by
  rw [ms_pow]
  ext a b
  have h2 : ∀ z : ZMod (2 ^ (n + 1)), (2 ^ (n + 1)) • z = 0 := fun z => by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h0 : red n (2 ^ (n + 1) • g) = 0 := by
    rw [map_nsmul]
    exact Prod.ext (h2 _) (Prod.ext (h2 _) (h2 _))
  rw [reg_ms, h0, zero_add, Matrix.one_apply]

lemma reg_pow (n : ℕ) (x : C) : reg n (x ^ 2 ^ (n + 1)) = algebraMap F2 _ (aug0 x) := by
  induction x using AddMonoidAlgebra.induction_on with
  | of g =>
    have h1 := reg_pow_ms n g
    have h2 := aug0_ms g
    have h3 : algebraMap F2 (Matrix (Gn n) (Gn n) F2) (aug0 (ms g)) = 1 := by rw [h2, map_one]
    exact h1.trans h3.symm
  | add x y hx hy => rw [C_frob, map_add, hx, hy, map_add, map_add]
  | smul r x hx =>
    have : r = 0 ∨ r = 1 := by revert r; decide
    rcases this with h | h
    · subst h; rw [zero_smul, zero_pow (by positivity), map_zero, map_zero, map_zero]
    · subst h; rw [one_smul]; exact hx

instance : IsNoetherianRing C := by
  have : Algebra.FiniteType F2 C := inferInstance
  exact Algebra.FiniteType.isNoetherianRing F2 C

def I0 : Ideal C := RingHom.ker aug0.toRingHom

lemma I0_pow (n : ℕ) : ∃ k, ∀ x ∈ I0 ^ k, reg n x = 0 := by
  have h : I0 ≤ (RingHom.ker (reg n).toRingHom).radical := by
    intro x hx
    refine ⟨2 ^ (n + 1), ?_⟩
    show reg n (x ^ 2 ^ (n + 1)) = 0
    rw [reg_pow, show aug0 x = 0 from hx, map_zero]
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian I0)
  exact ⟨k, fun x hx => hk hx⟩

lemma Kx_Jp (k : ℕ) : ∀ x ∈ Jp aug.toRingHom k, ∀ i j, Kx x i j ∈ I0 ^ k := by
  induction k with
  | zero => intro x _ i j; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ k ih =>
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hx
      intro i j
      rw [map_mul, Matrix.mul_apply, pow_succ']
      refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul ?_ (ih b hb l j)
      have h1 := aug_Kx a
      rw [show aug a = 0 from ha, map_zero] at h1
      exact congrFun (congrFun h1 i) l
    | zero => intro i j; rw [map_zero]; exact Ideal.zero_mem _
    | add x y _ _ hx hy => intro i j; rw [map_add]; exact Ideal.add_mem _ (hx i j) (hy i j)
    | neg x _ hx => intro i j; rw [map_neg]; exact (Ideal.neg_mem_iff _).2 (hx i j)

/-- height of a basis vector -/
def rk (n : ℕ) : B n → ℕ
  | Sum.inl 0 => 0
  | Sum.inl 1 => 1
  | Sum.inl 2 => 3
  | Sum.inr _ => 2

def Nj (n j : ℕ) (M : Matrix (B n) (B n) F2) : Prop := ∀ u v, rk n u < rk n v + j → M u v = 0

lemma Nj_mul {n i j : ℕ} {M N : Matrix (B n) (B n) F2} (hM : Nj n i M) (hN : Nj n j N) : Nj n (i + j) (M * N) := by
  intro u v h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h1 : rk n u < rk n w + i
  · rw [hM u w h1, zero_mul]
  · rw [hN w v (by omega), mul_zero]

lemma Nj_one_of {m k : ℕ} (hk : ∀ x ∈ I0 ^ (k + 1), reg m x = 0) : ∀ x ∈ Jp aug.toRingHom (k + 1), Nj m 1 (Bm m x) := by
  intro x hx u v h
  have hT := Tri_all m x
  have h0 : aug x = 0 := Jp_ker _ hx
  rw [h0] at hT
  rcases u with u | p <;> rcases v with v | q
  · fin_cases u <;> fin_cases v <;> first | exact hT.h11 | exact hT.h22 | exact hT.h33 | exact hT.h12 | exact hT.h13 | exact hT.h23 | (simp [rk] at h)
  · fin_cases u <;> first | exact hT.h1V q | exact hT.h2V q | (simp [rk] at h)
  · fin_cases v <;> first | exact hT.hV3 p | (simp [rk] at h)
  · rw [hT.hVV]
    obtain ⟨i, g⟩ := p
    obtain ⟨j, g'⟩ := q
    rw [vpart_apply, hk _ (Kx_Jp _ x hx i j)]; rfl

lemma Nj_pow {m k : ℕ} (hk : ∀ x ∈ Jp aug.toRingHom k, Nj m 1 (Bm m x)) (j : ℕ) :
    ∀ x ∈ Jp aug.toRingHom (j * k), Nj m j (Bm m x) := by
  have hz : ∀ j, Nj m j (Bm m 0) := fun j u v _ => by
    have := Bm_add m 0 0
    rw [add_zero] at this
    have := congrFun (congrFun this u) v
    simpa using this
  have hadd : ∀ j x y, Nj m j (Bm m x) → Nj m j (Bm m y) → Nj m j (Bm m (x + y)) := by
    intro j x y hx hy u v h
    rw [Bm_add, Matrix.add_apply, hx u v h, hy u v h, add_zero]
  have hneg : ∀ j x, Nj m j (Bm m x) → Nj m j (Bm m (-x)) := by
    intro j x hx
    have : -x = x := by rw [neg_eq_iff_add_eq_zero]; exact two0 x
    rwa [this]
  induction j with
  | zero =>
    intro x _ u v h
    have hT := Tri_all m x
    rcases u with u | p <;> rcases v with v | q
    · fin_cases u <;> fin_cases v <;> first | exact hT.h12 | exact hT.h13 | exact hT.h23 | (simp [rk] at h)
    · fin_cases u <;> first | exact hT.h1V q | exact hT.h2V q | (simp [rk] at h)
    · fin_cases v <;> first | exact hT.hV3 p | (simp [rk] at h)
    · simp [rk] at h
  | succ j ih =>
    rw [add_mul, one_mul]
    refine Jp_split _ (j * k) k (hz _) (hadd _) (hneg _) fun a ha b hb => ?_
    rw [Bm_mul]; exact Nj_mul (ih a ha) (hk b hb)

lemma Jp_lift {m c : ℕ} : ∀ r ∈ Jp (eps m) c, ∃ x ∈ Jp aug.toRingHom c, mk m x = r := by
  induction c with
  | zero =>
    intro r _
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨x, AddSubgroup.mem_top _, rfl⟩
  | succ c ih =>
    intro r hr
    induction hr using AddSubgroup.closure_induction with
    | mem r hr =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hr
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, hy, rfl⟩ := ih b hb
      exact ⟨x * y, Jp_mul _ ha hy, map_mul _ _ _⟩
    | zero => exact ⟨0, AddSubgroup.zero_mem _, map_zero _⟩
    | add r s _ _ hr hs =>
      obtain ⟨x, hx, rfl⟩ := hr
      obtain ⟨y, hy, rfl⟩ := hs
      exact ⟨x + y, AddSubgroup.add_mem _ hx hy, map_add _ _ _⟩
    | neg r _ hr =>
      obtain ⟨x, hx, rfl⟩ := hr
      exact ⟨-x, AddSubgroup.neg_mem _ hx, map_neg _ _⟩

/-- a power of `J_m` has all entries in `J_{m+1}` -/
theorem deep_one (m : ℕ) : ∃ c, ∀ r ∈ Jp (eps m) c, ∀ u v, eps (m + 1) (th m r u v) = 0 := by
  obtain ⟨k, hk⟩ := I0_pow m
  refine ⟨4 * (k + 1), fun r hr u v => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Jp_lift r hr
  refine Nj_pow (Nj_one_of fun x hx => hk x (Ideal.pow_le_pow_right (Nat.le_succ k) hx)) 4 x hx u v ?_
  have : rk m u ≤ 3 := by
    rcases u with u | u
    · fin_cases u <;> simp [rk]
    · simp [rk]
  omega

/-- a power of `J_m` has all entries in a given power of `J_{m+1}` -/
theorem deep_pow (m c' : ℕ) : ∃ c, ∀ r ∈ Jp (eps m) c, ∀ u v, th m r u v ∈ Jp (eps (m + 1)) c' := by
  obtain ⟨c, hc⟩ := deep_one m
  refine ⟨c' * c, ?_⟩
  induction c' with
  | zero => intro r _ u v; exact AddSubgroup.mem_top _
  | succ c' ih =>
    rw [add_mul, one_mul, add_comm]
    refine Jp_split _ c (c' * c) (fun u v => ?_) (fun x y hx hy u v => ?_) (fun x hx u v => ?_) fun a ha b hb u v => ?_
    · rw [map_zero]; exact AddSubgroup.zero_mem _
    · rw [map_add]; exact AddSubgroup.add_mem _ (hx u v) (hy u v)
    · rw [map_neg]; exact AddSubgroup.neg_mem _ (hx u v)
    · rw [map_mul, Matrix.mul_apply]
      exact AddSubgroup.sum_mem _ fun w _ => Jp_mul _ (hc a ha u w) (ih b hb w v)

/-! ### Detection of nonzero elements -/

abbrev Gal := MonoidAlgebra F2 Gam

lemma Gal_ind {P : Gal → Prop} (h0 : P 0) (hg : ∀ g, P (MonoidAlgebra.of F2 _ g)) (ha : ∀ x y, P x → P y → P (x + y))
    (x : Gal) : P x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => exact hg g
  | add f g hf hg => exact ha _ _ hf hg
  | smul r f hf =>
    have : r = 0 ∨ r = 1 := by revert r; decide
    rcases this with h | h
    · subst h; simpa using h0
    · subst h; simpa using hf

def DA : Gal →ₐ[F2] Aw := MonoidAlgebra.lift F2 _ _ DgH
def BA : Gal →ₐ[F2] Aw := MonoidAlgebra.lift F2 _ _ BgH
def bA (n : ℕ) : Gal →ₐ[F2] Matrix (B n) (B n) F2 := MonoidAlgebra.lift F2 _ _ (bet n)
def rA : Gal →ₐ[F2] M2C := MonoidAlgebra.lift F2 _ _ rho
def eA : Gal →ₐ[F2] F2 := MonoidAlgebra.lift F2 _ _ 1

lemma DA_of (g : Gam) : DA (MonoidAlgebra.of F2 _ g) = Dg g := MonoidAlgebra.lift_of _ _
lemma BA_of (g : Gam) : BA (MonoidAlgebra.of F2 _ g) = Bg g := MonoidAlgebra.lift_of _ _
lemma bA_of (n : ℕ) (g : Gam) : bA n (MonoidAlgebra.of F2 _ g) = bet n g := MonoidAlgebra.lift_of _ _
lemma rA_of (g : Gam) : rA (MonoidAlgebra.of F2 _ g) = rho g := MonoidAlgebra.lift_of _ _
lemma eA_of (g : Gam) : eA (MonoidAlgebra.of F2 _ g) = 1 := MonoidAlgebra.lift_of _ _

lemma aug_DA (a : Gal) : aug (DA a) = eA a := by
  induction a using Gal_ind with
  | h0 => simp
  | hg g => rw [DA_of, eA_of, aug_D]
  | ha x y hx hy => simp only [map_add, hx, hy]
lemma aug_BA (a : Gal) : aug (BA a) = eA a := by
  induction a using Gal_ind with
  | h0 => simp
  | hg g => rw [BA_of, eA_of, aug_B]
  | ha x y hx hy => simp only [map_add, hx, hy]
lemma ter_DA (a : Gal) : ter (DA a) = rA a := by
  induction a using Gal_ind with
  | h0 => simp
  | hg g => rw [DA_of, rA_of]; exact hm_D _ _ _
  | ha x y hx hy => simp only [map_add, hx, hy]
lemma ter_BA (a : Gal) : ter (BA a) = algebraMap F2 _ (eA a) := by
  induction a using Gal_ind with
  | h0 => simp
  | hg g => rw [BA_of, eA_of, map_one]; exact hm_B _ _ _
  | ha x y hx hy => simp only [map_add, hx, hy]
lemma Th_BA (m : ℕ) (a : Gal) (u v : B m) : Th m (BA a) u v = algebraMap F2 Aw (bA m a u v) := by
  induction a using Gal_ind with
  | h0 => simp
  | hg g => rw [BA_of, bA_of, Th_B_apply]
  | ha x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]
lemma Th_DA (m : ℕ) (a : Gal) (u v : B m) : Th m (DA a) u v =
    algebraMap F2 Aw ((1 : Matrix (B m) (B m) F2) u v * eA a) + algebraMap F2 Aw (aa m u v) * (DA a - algebraMap F2 Aw (eA a))
      + algebraMap F2 Aw (bb m u v) * (BA a - algebraMap F2 Aw (eA a)) := by
  induction a using Gal_ind with
  | h0 => simp
  | hg g =>
    rw [DA_of, BA_of, eA_of, Th_D_apply, map_one, mul_one]
    congr 2
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs
    · rw [map_one]
    · rw [map_zero]
  | ha x y hx hy =>
    simp only [map_add, Matrix.add_apply, hx, hy, mul_add]
    noncomm_ring
lemma bA_VV (n : ℕ) (a : Gal) (p q : Fin 2 × Gn n) : bA n a (Sum.inr p) (Sum.inr q) = vpart n (rA a) p q := by
  induction a using Gal_ind with
  | h0 => simp
  | hg g => rw [bA_of, rA_of]; exact (Tri.bet n g).hVV p q
  | ha x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]

lemma En_form {x : Aw} (hx : x ∈ En) : ∃ a c : Gal, eA a = 0 ∧ x = DA a + BA c := by
  have h1 : ∃ a c : Gal, x = DA a + BA c := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨g, rfl⟩ | ⟨g, rfl⟩
      · exact ⟨MonoidAlgebra.of F2 _ g, 0, by rw [DA_of, map_zero, add_zero]⟩
      · exact ⟨0, MonoidAlgebra.of F2 _ g, by rw [BA_of, map_zero, zero_add]⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, c, rfl⟩ := hx
      obtain ⟨a', c', rfl⟩ := hy
      exact ⟨a + a', c + c', by rw [map_add, map_add]; abel⟩
    | smul r x _ hx =>
      obtain ⟨a, c, rfl⟩ := hx
      exact ⟨r • a, r • c, by rw [map_smul, map_smul, smul_add]⟩
  obtain ⟨a, c, rfl⟩ := h1
  refine ⟨a - algebraMap F2 _ (eA a), c + algebraMap F2 _ (eA a), ?_, ?_⟩
  · rw [map_sub, AlgHom.commutes]; exact sub_self _
  · rw [map_sub, map_add, AlgHom.commutes, AlgHom.commutes]; abel

/-- the good vectors of `V` -/
def good (n : ℕ) : Finset (B n) := (Finset.univ.erase (0 : Fin 2 × Gn n)).map ⟨Sum.inr, Sum.inr_injective⟩

lemma mem_good {n : ℕ} {v : B n} : v ∈ good n ↔ ∃ p : Fin 2 × Gn n, p ≠ 0 ∧ Sum.inr p = v := by
  unfold good
  rw [Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (Finset.mem_erase.1 hp).1, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩, rfl⟩

lemma good_card (n : ℕ) : 8 ≤ (good n).card := by
  unfold good
  rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_prod, ZMod.card]
  have h : 2 ≤ 2 ^ (n + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
  have h1 : 2 * (2 * 2) ≤ 2 ^ (n + 1) * (2 ^ (n + 1) * 2 ^ (n + 1)) := Nat.mul_le_mul h (Nat.mul_le_mul h h)
  omega

lemma aa_good {n : ℕ} {v : B n} (hv : v ∈ good n) (u : B n) : aa n u v = 0 := by
  obtain ⟨p, hp, rfl⟩ := mem_good.1 hv
  have : (0, 0) ≠ p := fun h => hp h.symm
  simp [aa, this]
lemma bb_good {n : ℕ} {v : B n} (hv : v ∈ good n) (u : B n) : bb n u v = 0 := by
  obtain ⟨p, hp, rfl⟩ := mem_good.1 hv
  simp [bb]
lemma aa_good' {n : ℕ} {u : B n} (hu : u ∈ good n) (v : B n) : aa n u v = 0 := by
  obtain ⟨p, hp, rfl⟩ := mem_good.1 hu
  simp [aa]
lemma bb_good' {n : ℕ} {u : B n} (hu : u ∈ good n) (v : B n) : bb n u v = 0 := by
  obtain ⟨p, hp, rfl⟩ := mem_good.1 hu
  simp [bb]

lemma En_good_col (m : ℕ) {x : Aw} (hx : x ∈ En) {v : B m} (hv : v ∈ good m) (u : B m) :
    ∃ c : F2, Th m x u v = algebraMap F2 Aw c := by
  obtain ⟨a, c, _, rfl⟩ := En_form hx
  exact ⟨(1 : Matrix (B m) (B m) F2) u v * eA a + bA m c u v, by rw [map_add, Matrix.add_apply, Th_DA, Th_BA, aa_good hv, bb_good hv, map_zero, zero_mul, zero_mul, add_zero, add_zero, ← map_add]⟩
lemma En_good_row (m : ℕ) {x : Aw} (hx : x ∈ En) {u : B m} (hu : u ∈ good m) (v : B m) :
    ∃ c : F2, Th m x u v = algebraMap F2 Aw c := by
  obtain ⟨a, c, _, rfl⟩ := En_form hx
  exact ⟨(1 : Matrix (B m) (B m) F2) u v * eA a + bA m c u v, by rw [map_add, Matrix.add_apply, Th_DA, Th_BA, aa_good' hu, bb_good' hu, map_zero, zero_mul, zero_mul, add_zero, add_zero, ← map_add]⟩

/-- a good column with an entry `1` at depth `l` -/
def Nz : ℕ → ℕ → Aw → Prop
  | 0, m, x => ∃ u, ∃ v ∈ good m, Th m x u v - 1 ∈ Im (m + 1)
  | l + 1, m, x => ∃ u v, Nz l (m + 1) (Th m x u v)

lemma Nz_congr (l m : ℕ) {x y : Aw} (h : x - y ∈ Im m) (hx : Nz l m x) : Nz l m y := by
  have h1 := (mem_Im_iff m _).1 h
  induction l generalizing m x y with
  | zero =>
    obtain ⟨u, v, hv, huv⟩ := hx
    refine ⟨u, v, hv, ?_⟩
    have := (Im (m + 1)).sub_mem huv (h1 u v)
    rw [map_sub, Matrix.sub_apply] at this
    convert this using 1; abel
  | succ l ih =>
    obtain ⟨u, v, huv⟩ := hx
    refine ⟨u, v, ih (m + 1) ?_ huv ((mem_Im_iff _ _).1 ?_)⟩ <;>
    · have := h1 u v
      rwa [map_sub, Matrix.sub_apply] at this

lemma good_ne (m : ℕ) : ∃ v, v ∈ good m := by
  have := good_card m
  exact Finset.card_pos.1 (by omega)

lemma Nz_one (m : ℕ) : Nz 0 m 1 := by
  obtain ⟨v, hv⟩ := good_ne m
  refine ⟨v, v, hv, ?_⟩
  rw [map_one, Matrix.one_apply_eq, sub_self]; exact (Im _).zero_mem

lemma Nz_one' (m : ℕ) {x : Aw} (h : x - 1 ∈ Im m) : Nz 0 m x :=
  Nz_congr 0 m (by have := (Im m).neg_mem h; rwa [neg_sub] at this) (Nz_one m)

lemma Nz_succ (l m : ℕ) {x : Aw} (hx : Nz l m x) : Nz (l + 1) m x := by
  induction l generalizing m x with
  | zero =>
    obtain ⟨u, v, _, huv⟩ := hx
    exact ⟨u, v, Nz_one' _ huv⟩
  | succ l ih =>
    obtain ⟨u, v, huv⟩ := hx
    exact ⟨u, v, ih _ huv⟩

lemma Nz_mono {l l' m : ℕ} (h : l ≤ l') {x : Aw} (hx : Nz l m x) : Nz l' m x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact Nz_succ _ _ ih

lemma aug_Im {m : ℕ} {x : Aw} (h : x ∈ Im m) : aug x = 0 := by
  obtain ⟨N, hN⟩ := h
  exact aug_of_Z N m x (hN N le_rfl)

lemma sc_Im {m : ℕ} {c : F2} (h : algebraMap F2 Aw c ∈ Im m) : c = 0 := by
  have := aug_Im h
  rwa [AlgHom.commutes] at this

lemma F2_ne {c : F2} (h : c ≠ 0) : c = 1 := by revert c; decide

lemma Nz_BA (m : ℕ) (a : Gal) (h : BA a ∉ Im m) : Nz 1 m (BA a) := by
  rw [mem_Im_iff] at h
  push Not at h
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u, v, ?_⟩
  rw [Th_BA] at huv ⊢
  have : bA m a u v ≠ 0 := fun h0 => huv (by rw [h0, map_zero]; exact (Im _).zero_mem)
  rw [F2_ne this, map_one]; exact Nz_one _

lemma red_inj (s t : ℤ × ℤ × ℤ) (n : ℕ) (h : red n s = red n t) (h1 : (s.1 - t.1).natAbs < 2 ^ (n + 1))
    (h2 : (s.2.1 - t.2.1).natAbs < 2 ^ (n + 1)) (h3 : (s.2.2 - t.2.2).natAbs < 2 ^ (n + 1)) : s = t := by
  have key : ∀ a b : ℤ, ((a : ZMod (2 ^ (n + 1))) = b) → (a - b).natAbs < 2 ^ (n + 1) → a = b := by
    intro a b hab hlt
    have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub b a (2 ^ (n + 1))).1 hab.symm
    have h5 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h4 (by simpa using hlt)
    omega
  have e1 := congrArg Prod.fst h
  have e2 := congrArg (fun p => p.2.1) h
  have e3 := congrArg (fun p => p.2.2) h
  exact Prod.ext (key _ _ e1 h1) (Prod.ext (key _ _ e2 h2) (key _ _ e3 h3))

lemma reg_faithful (c : C) (m : ℕ) (h : ∀ n, reg (m + n) c = 0) : c = 0 := by
  by_contra hc
  have hc' : c.coeff ≠ 0 := fun h0 => hc (AddMonoidAlgebra.coeff_injective h0)
  obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.2 hc'
  set N := ∑ s ∈ c.coeff.support, ((s.1 - t.1).natAbs + (s.2.1 - t.2.1).natAbs + (s.2.2 - t.2.2).natAbs) with hN
  have h1 := congrFun (congrFun (h N) (red (m + N) t)) 0
  have h2 : reg (m + N) c (red (m + N) t) 0 = c.coeff.sum fun s a => if red (m + N) t = red (m + N) s then a else 0 := by
    unfold reg
    rw [AddMonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [h2, Finsupp.sum, Finset.sum_eq_single t] at h1
  · rw [if_pos rfl] at h1
    exact Finsupp.mem_support_iff.1 ht h1
  · intro s hs hst
    rw [if_neg]
    intro hr
    refine hst (red_inj s t (m + N) hr.symm ?_ ?_ ?_) <;>
    · have h3 : (s.1 - t.1).natAbs + (s.2.1 - t.2.1).natAbs + (s.2.2 - t.2.2).natAbs ≤ N :=
        Finset.single_le_sum (f := fun s : ℤ × ℤ × ℤ => (s.1 - t.1).natAbs + (s.2.1 - t.2.1).natAbs + (s.2.2 - t.2.2).natAbs)
          (fun _ _ => Nat.zero_le _) hs
      have h4 : m + N + 1 < 2 ^ (m + N + 1) := Nat.lt_two_pow_self
      omega
  · intro h; exact absurd ht h

/-- a nonzero `D(a)`, `eps a = 0`, is seen in a good column at some depth -/
lemma Nz_DA (m : ℕ) (a : Gal) (ha : eA a = 0) (h : DA a ∉ Im m) : ∃ l, Nz l m (DA a) := by
  by_contra hno
  push Not at hno
  have h11 : ∀ n, Th n (DA a) (e1 n) (e1 n) = DA a := by
    intro n
    rw [Th_DA, ha]
    have h1 : aa n (e1 n) (e1 n) = 1 := by simp [aa]
    have h2 : bb n (e1 n) (e1 n) = 0 := by simp [bb]
    rw [h1, h2]
    simp only [map_one, map_zero, mul_zero, one_mul, zero_mul, zero_add, add_zero, sub_zero]
  have h22 : ∀ n, Th n (DA a) (e2 n) (e2 n) = BA a := by
    intro n
    rw [Th_DA, ha]
    have h1 : aa n (e2 n) (e2 n) = 0 := by simp [aa]
    have h2 : bb n (e2 n) (e2 n) = 1 := by simp [bb]
    rw [h1, h2]
    simp only [map_one, map_zero, mul_zero, one_mul, zero_mul, zero_add, add_zero, sub_zero]
  have hall : ∀ n l, ¬ Nz l (m + n) (DA a) := by
    intro n
    induction n with
    | zero => exact hno
    | succ n ih => exact fun l hl => ih (l + 1) ⟨e1 _, e1 _, by rw [h11]; exact hl⟩
  have hB : ∀ n, BA a ∈ Im (m + n + 1) := by
    intro n
    by_contra hb
    exact hall n 2 ⟨e2 _, e2 _, by rw [h22]; exact Nz_BA _ _ hb⟩
  have hb : ∀ n, bA (m + n + 1) a = 0 := by
    intro n
    ext u v
    have := (mem_Im_iff _ _).1 (hB n) u v
    rw [Th_BA] at this
    exact sc_Im this
  have hr : rA a = 0 := by
    ext1 i j
    refine reg_faithful _ (m + 1) fun n => ?_
    rw [show m + 1 + n = m + n + 1 by omega]
    ext1 g g'
    have := bA_VV (m + n + 1) a (i, g) (j, g')
    rw [hb, vpart_apply] at this
    exact this.symm
  have ZB : ∀ l n, Z l (m + n + 1) (BA a) := by
    intro l n
    cases l with
    | zero => show ter (BA a) = 0; rw [ter_BA, ha, map_zero]
    | succ l => intro u v; rw [Th_BA, hb, Matrix.zero_apply, map_zero]; exact Z_zero _ _
  have ZD : ∀ l n, Z l (m + n) (DA a) := by
    intro l
    induction l with
    | zero => intro n; show ter (DA a) = 0; rw [ter_DA, hr]
    | succ l ih =>
      intro n u v
      rw [Th_DA, ha, map_zero, sub_zero, sub_zero, mul_zero, map_zero, zero_add]
      exact Z_add _ _ (Z_left _ _ _ (ih (n + 1))) (Z_left _ _ _ (ZB l n))
  exact h ⟨0, fun l _ => ZD l 0⟩

lemma detect_En (m : ℕ) {x : Aw} (hx : x ∈ En) (h : x ∉ Im m) : ∃ l, Nz l m x := by
  obtain ⟨a, c, ha, rfl⟩ := En_form hx
  have hent : ∀ u v, Th m (DA a + BA c) u v = algebraMap F2 Aw (aa m u v) * DA a + algebraMap F2 Aw (bb m u v) * BA a
      + algebraMap F2 Aw (bA m c u v) := by
    intro u v
    rw [map_add, Matrix.add_apply, Th_DA, Th_BA, ha]
    simp only [map_zero, mul_zero, zero_add, sub_zero]
  by_cases hB : BA a ∈ Im (m + 1)
  · by_cases hD : DA a ∈ Im (m + 1)
    · rw [mem_Im_iff] at h
      push Not at h
      obtain ⟨u, v, huv⟩ := h
      rw [hent] at huv
      have h1 : algebraMap F2 Aw (aa m u v) * DA a + algebraMap F2 Aw (bb m u v) * BA a ∈ Im (m + 1) :=
        (Im (m + 1)).add_mem ((Im (m + 1)).mul_mem_left _ hD) ((Im (m + 1)).mul_mem_left _ hB)
      have h2 : bA m c u v ≠ 0 := fun h0 => huv (by rw [h0, map_zero, add_zero]; exact h1)
      refine ⟨1, u, v, Nz_one' _ ?_⟩
      rw [hent, F2_ne h2, map_one, add_sub_cancel_right]; exact h1
    · have h1 : Th m (DA a + BA c) (e1 m) (e1 m) = DA a + algebraMap F2 Aw (bA m c (e1 m) (e1 m)) := by
        rw [hent, show aa m (e1 m) (e1 m) = 1 by simp [aa], show bb m (e1 m) (e1 m) = 0 by simp [bb], map_one, map_zero,
          one_mul, zero_mul, add_zero]
      by_cases h0 : bA m c (e1 m) (e1 m) = 0
      · obtain ⟨l, hl⟩ := Nz_DA (m + 1) a ha hD
        refine ⟨l + 1, e1 m, e1 m, ?_⟩
        rw [h1, h0, map_zero, add_zero]; exact hl
      · obtain ⟨v, hv⟩ := good_ne (m + 1)
        refine ⟨1, e1 m, e1 m, v, v, hv, ?_⟩
        rw [h1, F2_ne h0, map_one, map_add, Matrix.add_apply, Th_DA, ha, aa_good hv, bb_good hv, map_one, Matrix.one_apply_eq]
        simp only [map_zero, mul_zero, zero_mul, add_zero, zero_add]
        rw [Matrix.one_apply_eq, sub_self]
        exact (Im _).zero_mem
  · have h1 : Th m (DA a + BA c) (e2 m) (e2 m) = BA (a + algebraMap F2 _ (bA m c (e2 m) (e2 m))) := by
      rw [hent, show aa m (e2 m) (e2 m) = 0 by simp [aa], show bb m (e2 m) (e2 m) = 1 by simp [bb], map_one, map_zero,
        one_mul, zero_mul, zero_add, map_add, AlgHom.commutes]
    refine ⟨2, e2 m, e2 m, ?_⟩
    rw [h1]
    refine Nz_BA _ _ fun h2 => ?_
    have h3 := aug_Im h2
    rw [aug_BA, map_add, ha, zero_add, AlgHom.commutes] at h3
    rw [show bA m c (e2 m) (e2 m) = 0 from h3, map_zero, add_zero] at h2
    exact hB h2

lemma detect_Con (l : ℕ) : ∀ m, ∀ x : Aw, Con l m x → x ∉ Im m → ∃ l', Nz l' m x := by
  induction l with
  | zero => exact fun m x hx h => detect_En m hx h
  | succ l ih =>
    intro m x hx h
    rw [mem_Im_iff] at h
    push Not at h
    obtain ⟨u, v, huv⟩ := h
    obtain ⟨l', hl'⟩ := ih _ _ (hx u v) huv
    exact ⟨l' + 1, u, v, hl'⟩

/-- detection -/
theorem detect (m : ℕ) (x : Aw) (h : x ∉ Im m) : ∃ l, Nz l m x := by
  obtain ⟨l, hl⟩ := contraction m x
  exact detect_Con l m x hl h

/-! ### Levels -/

/-- matrices over `J^(3(c+1))` come from `J^(c+1)` -/
theorem full_pow (m c : ℕ) (M : Matrix (B m) (B m) (R (m + 1))) (hM : ∀ u v, M u v ∈ Jp (eps (m + 1)) (3 * (c + 1))) :
    ∃ r ∈ Jp (eps m) (c + 1), th m r = M := by
  have hs : ∀ c, ∀ u v : B m, ∀ s ∈ Jp (eps (m + 1)) (3 * (c + 1)), ∃ r ∈ Jp (eps m) (c + 1), th m r = Matrix.single u v s := by
    intro c
    induction c with
    | zero =>
      intro u v s hs
      obtain ⟨r, hr, h⟩ := isolation (Matrix.single u v s) (fun i j => by
        rw [Matrix.single_apply]; split_ifs
        · exact hs
        · exact AddSubgroup.zero_mem _)
      exact ⟨r, Jp_one _ hr, h⟩
    | succ c ih =>
      intro u v
      rw [show 3 * (c + 1 + 1) = 3 + 3 * (c + 1) by ring]
      refine Jp_split _ 3 (3 * (c + 1)) ⟨0, AddSubgroup.zero_mem _, by rw [map_zero, Matrix.single_zero]⟩ ?_ ?_ ?_
      · rintro x y ⟨r, hr, h⟩ ⟨r', hr', h'⟩
        exact ⟨r + r', AddSubgroup.add_mem _ hr hr', by rw [map_add, h, h', Matrix.single_add]⟩
      · rintro x ⟨r, hr, h⟩
        exact ⟨-r, AddSubgroup.neg_mem _ hr, by rw [map_neg, h]; exact (map_neg (Matrix.singleAddMonoidHom u v) x).symm⟩
      · intro a ha b hb
        obtain ⟨r, hr, h⟩ := isolation (Matrix.single u u a) (fun i j => by
          rw [Matrix.single_apply]; split_ifs
          · exact ha
          · exact AddSubgroup.zero_mem _)
        obtain ⟨r', hr', h'⟩ := ih u v b hb
        exact ⟨r * r', Jp_mul _ hr hr', by rw [map_mul, h, h', Matrix.single_mul_single_same]⟩
  choose f hf hf' using fun u v => hs c u v (M u v) (hM u v)
  refine ⟨∑ u, ∑ v, f u v, AddSubgroup.sum_mem _ fun u _ => AddSubgroup.sum_mem _ fun v _ => hf u v, ?_⟩
  rw [map_sum, Matrix.matrix_eq_sum_single M]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun v _ => hf' u v

lemma Jp_succ_le {A : Type} [Ring A] (ε : A →+* F2) (c : ℕ) {x : A} (hx : x ∈ Jp ε (c + 1)) : x ∈ Jp ε c := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, _, hb, rfl⟩ := hx
    exact Jp_left ε c a hb
  | zero => exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => exact AddSubgroup.neg_mem _ hx

/-- level data of depth `l` at level `m`, `full` landing in `J^(c0+1)` -/
structure LD (l m c0 : ℕ) where
  ι : Type
  fι : Fintype ι
  dι : DecidableEq ι
  A : Type
  rA : Ring A
  θ : R m →+* Matrix ι ι A
  θinj : Function.Injective θ
  L : AddSubgroup A
  Lmul_left : ∀ a, ∀ l ∈ L, a * l ∈ L
  Lmul_right : ∀ a, ∀ l ∈ L, l * a ∈ L
  full : ∀ M : Matrix ι ι A, (∀ u v, M u v ∈ L) → ∃ r ∈ Jp (eps m) (c0 + 1), θ r = M
  c : ℕ
  deep : ∀ r ∈ Jp (eps m) c, ∀ u v, θ r u v ∈ L
  good : Finset ι
  good_card : 8 ≤ good.card
  good_col : ∀ x, Con l m x → ∀ v ∈ good, ∀ u, θ (mk m x) u v = 0 ∨ θ (mk m x) u v = 1
  good_row : ∀ x, Con l m x → ∀ u ∈ good, ∀ v, θ (mk m x) u v = 0 ∨ θ (mk m x) u v = 1
  nonzero : ∀ x, Nz l m x → ∃ u, ∃ v ∈ good, θ (mk m x) u v = 1

lemma sc_01 (m : ℕ) (c : F2) : mk m (algebraMap F2 Aw c) = 0 ∨ mk m (algebraMap F2 Aw c) = 1 := by
  by_cases h : c = 0
  · left; rw [h, map_zero, map_zero]
  · right; rw [F2_ne h, map_one, map_one]

def LD_zero (m c0 : ℕ) : LD 0 m c0 where
  ι := B m
  fι := inferInstance
  dι := inferInstance
  A := R (m + 1)
  rA := inferInstance
  θ := th m
  θinj := th_inj m
  L := Jp (eps (m + 1)) (3 * (c0 + 1))
  Lmul_left := fun a l hl => Jp_left _ _ a hl
  Lmul_right := fun a l hl => Jp_right _ _ a hl
  full := fun M hM => full_pow m c0 M hM
  c := (deep_pow m (3 * (c0 + 1))).choose
  deep := (deep_pow m (3 * (c0 + 1))).choose_spec
  good := good m
  good_card := good_card m
  good_col := fun x hx v hv u => by
    obtain ⟨c, hc⟩ := En_good_col m hx hv u
    rw [th_mk, hc]; exact sc_01 _ c
  good_row := fun x hx u hu v => by
    obtain ⟨c, hc⟩ := En_good_row m hx hu v
    rw [th_mk, hc]; exact sc_01 _ c
  nonzero := fun x ⟨u, v, hv, h⟩ => ⟨u, v, hv, by
    rw [th_mk, ← sub_eq_zero, ← map_one (mk (m + 1)), ← map_sub]; exact (mk_eq_zero _ _).2 h⟩

def LD_succ (l m c0 : ℕ) (D : LD l (m + 1) (3 * (c0 + 1))) : LD (l + 1) m c0 :=
  letI := D.fι
  letI := D.dι
  letI := D.rA
  { ι := B m × D.ι
    fι := inferInstance
    dι := inferInstance
    A := D.A
    rA := D.rA
    θ := (Matrix.compRingEquiv (B m) D.ι D.A).toRingHom.comp (D.θ.mapMatrix.comp (th m))
    θinj := by
      intro a b h
      refine th_inj m (Matrix.ext fun u v => D.θinj (Matrix.ext fun i j => ?_))
      exact congrFun (congrFun h (u, i)) (v, j)
    L := D.L
    Lmul_left := D.Lmul_left
    Lmul_right := D.Lmul_right
    full := by
      intro M hM
      choose s hs hs' using fun u v => D.full (Matrix.of fun i j => M (u, i) (v, j)) (fun i j => hM _ _)
      obtain ⟨r, hr, h⟩ := full_pow m c0 (Matrix.of s) (fun u v => Jp_succ_le _ _ (hs u v))
      refine ⟨r, hr, ?_⟩
      ext ⟨u, i⟩ ⟨v, j⟩
      show D.θ (th m r u v) i j = _
      rw [h]
      exact congrFun (congrFun (hs' u v) i) j
    c := (deep_pow m D.c).choose
    deep := fun r hr u v => D.deep _ ((deep_pow m D.c).choose_spec r hr u.1 v.1) u.2 v.2
    good := Finset.univ ×ˢ D.good
    good_card := by
      rw [Finset.card_product]
      have h1 : 0 < (Finset.univ : Finset (B m)).card := Finset.card_pos.2 ⟨e1 m, Finset.mem_univ _⟩
      exact le_trans D.good_card (Nat.le_mul_of_pos_left _ h1)
    good_col := fun x hx v hv u => D.good_col _ (hx u.1 v.1) v.2 (Finset.mem_product.1 hv).2 u.2
    good_row := fun x hx u hu v => D.good_row _ (hx u.1 v.1) u.2 (Finset.mem_product.1 hu).2 v.2
    nonzero := fun x ⟨u, v, h⟩ => by
      obtain ⟨i, j, hj, h1⟩ := D.nonzero _ h
      exact ⟨(u, i), (v, j), Finset.mem_product.2 ⟨Finset.mem_univ _, hj⟩, h1⟩ }

theorem LD_all (l : ℕ) : ∀ m c0, Nonempty (LD l m c0) := by
  induction l with
  | zero => exact fun m c0 => ⟨LD_zero m c0⟩
  | succ l ih => exact fun m c0 => (ih (m + 1) _).map (LD_succ l m c0)

/-- the level interface -/
theorem level_R (m : ℕ) (F : Finset (R m)) : Nonempty (Level (R m) (eps m) F) := by
  have h1 : ∀ r : R m, ∃ (x : Aw) (l : ℕ), mk m x = r ∧ Con l m x ∧ (r ≠ 0 → Nz l m x) := by
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨l, hl⟩ := contraction m x
    by_cases h : x ∈ Im m
    · exact ⟨x, l, rfl, hl, fun h' => absurd ((mk_eq_zero m x).2 h) h'⟩
    · obtain ⟨l', hl'⟩ := detect m x h
      exact ⟨x, max l l', rfl, Con_mono (le_max_left _ _) hl, fun _ => Nz_mono (le_max_right _ _) hl'⟩
  choose f d hf hc hn using h1
  obtain ⟨D⟩ := LD_all (F.sup d) m 0
  have hle : ∀ r ∈ F, d r ≤ F.sup d := fun r hr => Finset.le_sup hr
  exact ⟨{
    ι := D.ι
    fι := D.fι
    dι := D.dι
    A := D.A
    rA := D.rA
    θ := D.θ
    θinj := D.θinj
    L := D.L
    Lmul_left := D.Lmul_left
    Lmul_right := D.Lmul_right
    full := fun M hM => by
      obtain ⟨r, hr, h⟩ := D.full M hM
      exact ⟨r, Jp_ker _ hr, h⟩
    c := D.c
    deep := D.deep
    good := D.good
    good_card := D.good_card
    good_col := fun x hx v hv u => by
      have := D.good_col (f x) (Con_mono (hle x hx) (hc x)) v hv u
      rwa [hf] at this
    good_row := fun x hx u hu v => by
      have := D.good_row (f x) (Con_mono (hle x hx) (hc x)) u hu v
      rwa [hf] at this
    nonzero := fun x hx h0 => by
      have := D.nonzero (f x) (Nz_mono (hle x hx) (hn x h0))
      rwa [hf] at this }⟩

/-! ### Finite generation, characteristic, infinitude -/

lemma two_R (m : ℕ) (x : R m) : x + x = 0 := two0 x

/-- finite generating set of the augmentation ideal -/
theorem fin_gen (m : ℕ) : ∃ V : Finset (R m), ∀ x, eps m x = 0 → x ∈ NonUnitalSubring.closure (V : Set (R m)) := by
  classical
  let V : Finset (R m) := Finset.univ.image (fun a : Lt => mk m (Dg (FreeGroup.of a)) - 1) ∪
    Finset.univ.image (fun a : Lt => mk m (Dg (FreeGroup.of a)⁻¹) - 1) ∪
    Finset.univ.image (fun a : Lt => mk m (Bg (FreeGroup.of a)) - 1) ∪
    Finset.univ.image (fun a : Lt => mk m (Bg (FreeGroup.of a)⁻¹) - 1)
  refine ⟨V, ?_⟩
  set S := NonUnitalSubring.closure (V : Set (R m)) with hS
  have hV : ∀ x ∈ V, x ∈ S := fun x hx => NonUnitalSubring.subset_closure hx
  have hmul : ∀ a b : R m, a - 1 ∈ S → b - 1 ∈ S → a * b - 1 ∈ S := by
    intro a b ha hb
    have : a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) := by noncomm_ring
    rw [this]; exact S.add_mem (S.mul_mem ha hb) (S.add_mem ha hb)
  have hD : ∀ g, mk m (Dg g) - 1 ∈ S := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 => rw [Dg_one, map_one, sub_self]; exact S.zero_mem
    | of a => exact hV _ (by simp [V])
    | inv_of a _ => exact hV _ (by simp [V])
    | mul x y hx hy => rw [Dg_mul, map_mul]; exact hmul _ _ hx hy
  have hB : ∀ g, mk m (Bg g) - 1 ∈ S := by
    intro g
    induction g using FreeGroup.induction_on with
    | C1 => rw [Bg_one, map_one, sub_self]; exact S.zero_mem
    | of a => exact hV _ (by simp [V])
    | inv_of a _ => exact hV _ (by simp [V])
    | mul x y hx hy => rw [Bg_mul, map_mul]; exact hmul _ _ hx hy
  have hstep : ∀ (d y : R m) (c : F2), d - 1 ∈ S → y - algebraMap F2 _ c ∈ S → d * y - algebraMap F2 _ c ∈ S := by
    intro d y c hd hy
    have h1 : d * y - algebraMap F2 _ c = (d - 1) * (y - algebraMap F2 _ c) + (d - 1) * algebraMap F2 _ c + (y - algebraMap F2 _ c) := by
      noncomm_ring
    rw [h1]
    refine S.add_mem (S.add_mem (S.mul_mem hd hy) ?_) hy
    by_cases hc : c = 0
    · rw [hc, map_zero, mul_zero]; exact S.zero_mem
    · rw [F2_ne hc, map_one, mul_one]; exact hd
  have key : ∀ x : Aw, mk m x - algebraMap F2 _ (aug x) ∈ S := by
    intro x
    induction x using Aw_ind with
    | h0 => rw [map_zero, map_zero, map_zero, sub_zero]; exact S.zero_mem
    | h1 => rw [map_one, map_one, map_one, sub_self]; exact S.zero_mem
    | ha x y hx hy =>
      rw [map_add, map_add, map_add, add_sub_add_comm]; exact S.add_mem hx hy
    | hD g x hx => rw [map_mul, map_mul, aug_D, one_mul]; exact hstep _ _ _ (hD g) hx
    | hB g x hx => rw [map_mul, map_mul, aug_B, one_mul]; exact hstep _ _ _ (hB g) hx
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have := key x
  rw [show aug x = 0 from hx, map_zero, sub_zero] at this
  exact this

lemma Z_D_rho (l : ℕ) : ∀ m g h, Z l m (Dg g - Dg h) → rho g = rho h := by
  induction l with
  | zero =>
    intro m g h hz
    have h1 : ter (Dg g - Dg h) = 0 := hz
    rw [map_sub, show ter (Dg g) = rho g from hm_D _ _ _, show ter (Dg h) = rho h from hm_D _ _ _, sub_eq_zero] at h1
    exact h1
  | succ l ih =>
    intro m g h hz
    refine ih (m + 1) g h ?_
    have h1 := hz (e1 m) (e1 m)
    rw [map_sub, Matrix.sub_apply, Th_D_apply, Th_D_apply, show aa m (e1 m) (e1 m) = 1 by simp [aa],
      show bb m (e1 m) (e1 m) = 0 by simp [bb]] at h1
    convert h1 using 1
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul]
    abel

/-- the matrix `rho g` over the Laurent ring is determined by `D(g)` in `R m` -/
theorem D_rho (m : ℕ) {g h : Gam} (e : mk m (Dg g) = mk m (Dg h)) : rho g = rho h := by
  rw [← sub_eq_zero, ← map_sub] at e
  obtain ⟨N, hN⟩ := (mk_eq_zero m _).1 e
  exact Z_D_rho N m g h (hN N le_rfl)

lemma rho_of (a : Lt) : rho (FreeGroup.of a) = (rho0 a : M2C) := by
  show ((FreeGroup.lift rho0 (FreeGroup.of a) : M2Cˣ) : M2C) = _
  rw [FreeGroup.lift_apply_of]

lemma rho_t_pow (k : ℕ) : rho (FreeGroup.of .t ^ k) 0 0 = ms (k • (1, 0, 0)) := by
  rw [map_pow, rho_of]
  show (Matrix.diagonal ![ms (1, 0, 0), ms (0, 1, 0)] ^ k : M2C) 0 0 = _
  rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, ← ms_pow]; rfl

theorem R_infinite (m : ℕ) : Infinite (R m) := by
  refine Infinite.of_injective (fun k : ℕ => mk m (Dg (FreeGroup.of .t ^ k))) ?_
  intro k k' h
  have h1 := congrFun (congrFun (D_rho m h) 0) 0
  rw [rho_t_pow, rho_t_pow] at h1
  have h2 : k • ((1, 0, 0) : ℤ × ℤ × ℤ) = k' • (1, 0, 0) := AddMonoidAlgebra.single_left_injective (one_ne_zero) h1
  have h3 := congrArg Prod.fst h2
  simpa using h3

/-- the unit `D(g)` of `R m` -/
def Du (m : ℕ) (g : Gam) : (R m)ˣ where
  val := mk m (Dg g)
  inv := mk m (Dg g⁻¹)
  val_inv := by rw [← map_mul, ← Dg_mul, mul_inv_cancel, Dg_one, map_one]
  inv_val := by rw [← map_mul, ← Dg_mul, inv_mul_cancel, Dg_one, map_one]

lemma eps_Du (m : ℕ) (g : Gam) : eps m (Du m g : R m) = 1 := aug_D g

/-! ### The automorphism `phi` -/

def phi0 : Lt → Gam
  | .t => FreeGroup.of .t * FreeGroup.of .p * (FreeGroup.of .q)⁻¹
  | .s1 => FreeGroup.of .s1 * FreeGroup.of .r * FreeGroup.of .r
  | .s2 => FreeGroup.of .s2 * (FreeGroup.of .r)⁻¹ * (FreeGroup.of .r)⁻¹
  | a => FreeGroup.of a
def psi0 : Lt → Gam
  | .t => FreeGroup.of .t * FreeGroup.of .q * (FreeGroup.of .p)⁻¹
  | .s1 => FreeGroup.of .s1 * (FreeGroup.of .r)⁻¹ * (FreeGroup.of .r)⁻¹
  | .s2 => FreeGroup.of .s2 * FreeGroup.of .r * FreeGroup.of .r
  | a => FreeGroup.of a

/-- `t ↦ t p q⁻¹`, `s1 ↦ s1 r²`, `s2 ↦ s2 r⁻²` -/
def phiG : Gam ≃* Gam := MonoidHom.toMulEquiv (FreeGroup.lift phi0) (FreeGroup.lift psi0)
  (by ext a; cases a <;> simp [phi0, psi0])
  (by ext a; cases a <;> simp [phi0, psi0])

lemma phiG_of (a : Lt) : phiG (FreeGroup.of a) = phi0 a := by
  show FreeGroup.lift phi0 (FreeGroup.of a) = _
  rw [FreeGroup.lift_apply_of]

def phA : Aw →ₐ[F2] Aw := hm (DgH.comp phiG.toMonoidHom) (BgH.comp phiG.toMonoidHom)
def psA : Aw →ₐ[F2] Aw := hm (DgH.comp phiG.symm.toMonoidHom) (BgH.comp phiG.symm.toMonoidHom)
lemma phA_D (g : Gam) : phA (Dg g) = Dg (phiG g) := hm_D _ _ _
lemma phA_B (g : Gam) : phA (Bg g) = Bg (phiG g) := hm_B _ _ _
lemma psA_D (g : Gam) : psA (Dg g) = Dg (phiG.symm g) := hm_D _ _ _
lemma psA_B (g : Gam) : psA (Bg g) = Bg (phiG.symm g) := hm_B _ _ _
lemma psA_phA (x : Aw) : psA (phA x) = x := by
  refine hm_ext (f := psA.comp phA) (g := AlgHom.id F2 Aw) (fun g => ?_) (fun g => ?_) x
  · show psA (phA (Dg g)) = Dg g
    rw [phA_D, psA_D, MulEquiv.symm_apply_apply]
  · show psA (phA (Bg g)) = Bg g
    rw [phA_B, psA_B, MulEquiv.symm_apply_apply]
lemma phA_psA (x : Aw) : phA (psA x) = x := by
  refine hm_ext (f := phA.comp psA) (g := AlgHom.id F2 Aw) (fun g => ?_) (fun g => ?_) x
  · show phA (psA (Dg g)) = Dg g
    rw [psA_D, phA_D, MulEquiv.apply_symm_apply]
  · show phA (psA (Bg g)) = Bg g
    rw [psA_B, phA_B, MulEquiv.apply_symm_apply]

/-- `(a, b, c) ↦ (a, b, c + 2a - 2b)` -/
def shr (T : Type) [CommRing T] : T × T × T ≃+ T × T × T where
  toFun u := (u.1, u.2.1, u.2.2 + 2 * u.1 - 2 * u.2.1)
  invFun u := (u.1, u.2.1, u.2.2 - 2 * u.1 + 2 * u.2.1)
  left_inv u := Prod.ext rfl (Prod.ext rfl (by ring))
  right_inv u := Prod.ext rfl (Prod.ext rfl (by ring))
  map_add' u v := Prod.ext rfl (Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add]; ring))

def phC : C →ₐ[F2] C := AddMonoidAlgebra.lift F2 _ _
  { toFun := fun u => ms (shr ℤ u.toAdd)
    map_one' := by show ms (shr ℤ 0) = 1; rw [map_zero, ms_zero]
    map_mul' := fun u v => by rw [ms_mul, ← map_add]; rfl }
def psC : C →ₐ[F2] C := AddMonoidAlgebra.lift F2 _ _
  { toFun := fun u => ms ((shr ℤ).symm u.toAdd)
    map_one' := by show ms ((shr ℤ).symm 0) = 1; rw [map_zero, ms_zero]
    map_mul' := fun u v => by rw [ms_mul, ← map_add]; rfl }

lemma phC_ms (u : ℤ × ℤ × ℤ) : phC (ms u) = ms (shr ℤ u) := by
  unfold phC; rw [show ms u = AddMonoidAlgebra.single u 1 from rfl, AddMonoidAlgebra.lift_single, one_smul]; rfl
lemma psC_ms (u : ℤ × ℤ × ℤ) : psC (ms u) = ms ((shr ℤ).symm u) := by
  unfold psC; rw [show ms u = AddMonoidAlgebra.single u 1 from rfl, AddMonoidAlgebra.lift_single, one_smul]; rfl

lemma C_ind {P : C → Prop} (h0 : P 0) (hg : ∀ g, P (ms g)) (ha : ∀ x y, P x → P y → P (x + y)) (x : C) : P x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of g => exact hg g
  | add f g hf hg => exact ha _ _ hf hg
  | smul r f hf =>
    have : r = 0 ∨ r = 1 := by revert r; decide
    rcases this with h | h
    · subst h; simpa using h0
    · subst h; simpa using hf

lemma psC_phC (x : C) : psC (phC x) = x := by
  induction x using C_ind with
  | h0 => simp
  | hg g => rw [phC_ms, psC_ms, AddEquiv.symm_apply_apply]
  | ha x y hx hy => rw [map_add, map_add, hx, hy]

lemma red_shr (n : ℕ) (u : ℤ × ℤ × ℤ) : red n (shr ℤ u) = shr _ (red n u) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp [red, shr]

lemma reg_phC (n : ℕ) (c : C) (g h : Gn n) : reg n (phC c) (shr _ g) (shr _ h) = reg n c g h := by
  induction c using C_ind with
  | h0 => simp
  | hg u => 
    rw [phC_ms, reg_ms, reg_ms, red_shr, ← map_add]
    simp only [(shr (ZMod (2 ^ (n + 1)))).injective.eq_iff]
  | ha x y hx hy => rw [map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply, hx, hy]

/-- the permutation of the basis -/
def sg (n : ℕ) : B n ≃ B n := Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (shr (ZMod (2 ^ (n + 1)))).toEquiv)

lemma sg_l (n : ℕ) (i : Fin 3) : sg n (Sum.inl i) = Sum.inl i := rfl
lemma sg_r (n : ℕ) (i : Fin 2) (g : Gn n) : sg n (Sum.inr (i, g)) = Sum.inr (i, shr _ g) := rfl
lemma sg_0 (n : ℕ) (i : Fin 2) : sg n (Sum.inr (i, 0)) = Sum.inr (i, 0) := by rw [sg_r, map_zero]

lemma single_sg {n : ℕ} {i j : B n} (hi : sg n i = i) (hj : sg n j = j) :
    (Matrix.single i j (1 : F2)).submatrix (sg n) (sg n) = Matrix.single i j 1 := by
  ext u v
  rw [Matrix.submatrix_apply, Matrix.single_apply, Matrix.single_apply]
  conv_lhs => rw [← hi, ← hj]
  simp only [(sg n).injective.eq_iff]

lemma aa_sg (n : ℕ) (u v : B n) : aa n (sg n u) (sg n v) = aa n u v := by
  have : (aa n).submatrix (sg n) (sg n) = aa n := by
    unfold aa
    simp only [Matrix.submatrix_add, Pi.add_apply]
    rw [single_sg rfl rfl, single_sg rfl rfl, single_sg rfl rfl, single_sg rfl (sg_0 n 0)]
  exact congrFun (congrFun this u) v
lemma bb_sg (n : ℕ) (u v : B n) : bb n (sg n u) (sg n v) = bb n u v := by
  have : (bb n).submatrix (sg n) (sg n) = bb n := by
    unfold bb
    simp only [Matrix.submatrix_add, Pi.add_apply]
    rw [single_sg rfl rfl, single_sg rfl rfl, single_sg rfl rfl, single_sg rfl rfl]
  exact congrFun (congrFun this u) v

lemma blk_sg (n : ℕ) (K : M2C) :
    (blk _ (vpart n (phC.mapMatrix K))).submatrix (sg n) (sg n) = blk _ (vpart n K) := by
  ext u v
  rcases u with u | ⟨i, g⟩ <;> rcases v with v | ⟨j, h⟩
  · rfl
  · rfl
  · rfl
  · exact reg_phC n (K i j) g h

lemma dgU_mul (u v u' v' : ℤ × ℤ × ℤ) : (dgU u v : M2C) * (dgU u' v' : M2C) = (dgU (u + u') (v + v') : M2C) := by
  show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]; congr 1; ext1 i
  fin_cases i
  · exact ms_mul _ _
  · exact ms_mul _ _
lemma dgU_inv (u v : ℤ × ℤ × ℤ) : (((dgU u v)⁻¹ : M2Cˣ) : M2C) = (dgU (-u) (-v) : M2C) := rfl

lemma phC_dgU (u v : ℤ × ℤ × ℤ) : phC.mapMatrix (dgU u v : M2C) = (dgU (shr ℤ u) (shr ℤ v) : M2C) := by
  ext1 i j
  fin_cases i <;> fin_cases j
  · exact phC_ms u
  · exact map_zero phC
  · exact map_zero phC
  · exact phC_ms v

lemma phC_dgU' {u v : ℤ × ℤ × ℤ} (hu : shr ℤ u = u) (hv : shr ℤ v = v) :
    phC.mapMatrix (dgU u v : M2C) = (dgU u v : M2C) := by
  rw [phC_dgU, hu, hv]
lemma shr_fix (c : ℤ) : shr ℤ (0, 0, c) = (0, 0, c) := by simp [shr]

lemma phC_trU (i j : Fin 2) (h : i ≠ j) :
    phC.mapMatrix (trU i j h (ms (0, 0, 1) - 1) : M2C) = (trU i j h (ms (0, 0, 1) - 1) : M2C) := by
  have h1 : phC (ms (0, 0, 1) - 1) = ms (0, 0, 1) - 1 := by
    rw [map_sub, phC_ms, map_one]; rfl
  show phC.mapMatrix (1 + Matrix.single i j (ms (0, 0, 1) - 1)) = 1 + Matrix.single i j (ms (0, 0, 1) - 1)
  rw [map_add, map_one (phC.mapMatrix (m := Fin 2))]
  congr 1
  ext1 a b
  show phC (Matrix.single i j (ms (0, 0, 1) - 1) a b) = _
  rw [Matrix.single_apply]; split_ifs
  · exact h1
  · exact map_zero phC

lemma rho_of_inv (a : Lt) : rho (FreeGroup.of a)⁻¹ = (((rho0 a)⁻¹ : M2Cˣ) : M2C) := by
  show ((FreeGroup.lift rho0 (FreeGroup.of a)⁻¹ : M2Cˣ) : M2C) = _
  rw [map_inv, FreeGroup.lift_apply_of]
lemma bet_of_inv (n : ℕ) (a : Lt) : bet n (FreeGroup.of a)⁻¹ = (((bet0 n a)⁻¹ : (Matrix (B n) (B n) F2)ˣ) : Matrix (B n) (B n) F2) := by
  show ((FreeGroup.lift (bet0 n) (FreeGroup.of a)⁻¹ : (Matrix (B n) (B n) F2)ˣ) : Matrix (B n) (B n) F2) = _
  rw [map_inv, FreeGroup.lift_apply_of]

lemma rho_phi_t : rho (phi0 .t) = (dgU (shr ℤ (1, 0, 0)) (shr ℤ (0, 1, 0)) : M2C) := by
  show rho (FreeGroup.of .t * FreeGroup.of .p * (FreeGroup.of .q)⁻¹) = _
  rw [map_mul, map_mul, rho_of, rho_of, rho_of_inv]
  show (dgU _ _ : M2C) * (dgU _ _ : M2C) * (dgU _ _ : M2C) = _
  rw [dgU_mul, dgU_mul]; rfl
lemma rho_phi_s1 : rho (phi0 .s1) = (dgU (shr ℤ (1, 0, 0)) (shr ℤ (1, 0, 0)) : M2C) := by
  show rho (FreeGroup.of .s1 * FreeGroup.of .r * FreeGroup.of .r) = _
  rw [map_mul, map_mul, rho_of, rho_of]
  show (dgU _ _ : M2C) * (dgU _ _ : M2C) * (dgU _ _ : M2C) = _
  rw [dgU_mul, dgU_mul]; rfl
lemma rho_phi_s2 : rho (phi0 .s2) = (dgU (shr ℤ (0, 1, 0)) (shr ℤ (0, 1, 0)) : M2C) := by
  show rho (FreeGroup.of .s2 * (FreeGroup.of .r)⁻¹ * (FreeGroup.of .r)⁻¹) = _
  rw [map_mul, map_mul, rho_of, rho_of_inv]
  show (dgU _ _ : M2C) * (dgU _ _ : M2C) * (dgU _ _ : M2C) = _
  rw [dgU_mul, dgU_mul]; rfl

lemma rho_phi0 (a : Lt) : rho (phi0 a) = phC.mapMatrix (rho0 a : M2C) := by
  cases a with
  | t => rw [rho_phi_t]; exact (phC_dgU _ _).symm
  | s1 => rw [rho_phi_s1]; exact (phC_dgU _ _).symm
  | s2 => rw [rho_phi_s2]; exact (phC_dgU _ _).symm
  | X => exact (rho_of .X).trans (phC_trU 0 1 (by decide)).symm
  | Y => exact (rho_of .Y).trans (phC_trU 1 0 (by decide)).symm
  | p => exact (rho_of .p).trans (phC_dgU' (shr_fix 2) (map_zero _)).symm
  | q => exact (rho_of .q).trans (phC_dgU' (map_zero _) (shr_fix 2)).symm
  | r => exact (rho_of .r).trans (phC_dgU' (shr_fix 1) (shr_fix 1)).symm
  | x => exact (rho_of .x).trans (map_one (phC.mapMatrix (m := Fin 2))).symm
  | y1 => exact (rho_of .y1).trans (map_one (phC.mapMatrix (m := Fin 2))).symm
  | y2 => exact (rho_of .y2).trans (map_one (phC.mapMatrix (m := Fin 2))).symm
  | z1 => exact (rho_of .z1).trans (map_one (phC.mapMatrix (m := Fin 2))).symm
  | z2 => exact (rho_of .z2).trans (map_one (phC.mapMatrix (m := Fin 2))).symm

/-- `rho (phi g) = phi_C (rho g)` -/
theorem rho_phi (g : Gam) : rho (phiG g) = phC.mapMatrix (rho g) := by
  have : rho.comp phiG.toMonoidHom = ((phC.mapMatrix : M2C →ₐ[F2] M2C) : M2C →* M2C).comp rho := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    show rho (phiG (FreeGroup.of a)) = phC.mapMatrix (rho (FreeGroup.of a))
    rw [phiG_of, rho_of, rho_phi0]
  exact DFunLike.congr_fun this g

/-- letters acting through `V` only -/
lemma bet_phi_t (n : ℕ) : bet n (phi0 .t) = blk _ (vpart n (rho (phi0 .t))) := by
  show bet n (FreeGroup.of .t * FreeGroup.of .p * (FreeGroup.of .q)⁻¹) = blk _ (vpart n (rho (FreeGroup.of .t * FreeGroup.of .p * (FreeGroup.of .q)⁻¹)))
  simp only [map_mul, bet_of, bet_of_inv, rho_of, rho_of_inv]; rfl
lemma bet_phi_s1 (n : ℕ) : bet n (phi0 .s1) = blk _ (vpart n (rho (phi0 .s1))) := by
  show bet n (FreeGroup.of .s1 * FreeGroup.of .r * FreeGroup.of .r) = blk _ (vpart n (rho (FreeGroup.of .s1 * FreeGroup.of .r * FreeGroup.of .r)))
  simp only [map_mul, bet_of, rho_of]; rfl
lemma bet_phi_s2 (n : ℕ) : bet n (phi0 .s2) = blk _ (vpart n (rho (phi0 .s2))) := by
  show bet n (FreeGroup.of .s2 * (FreeGroup.of .r)⁻¹ * (FreeGroup.of .r)⁻¹) = blk _ (vpart n (rho (FreeGroup.of .s2 * (FreeGroup.of .r)⁻¹ * (FreeGroup.of .r)⁻¹)))
  simp only [map_mul, bet_of, bet_of_inv, rho_of, rho_of_inv]; rfl

lemma one_add_sg {n : ℕ} {i j : B n} (hi : sg n i = i) (hj : sg n j = j) :
    (1 + Matrix.single i j (1 : F2)).submatrix (sg n) (sg n) = 1 + Matrix.single i j 1 := by
  rw [Matrix.submatrix_add, Pi.add_apply, Pi.add_apply, single_sg hi hj, Matrix.submatrix_one_equiv]

lemma bet_phi0 (n : ℕ) (a : Lt) : (bet n (phi0 a)).submatrix (sg n) (sg n) = bet n (FreeGroup.of a) := by
  rw [bet_of]
  cases a with
  | t => rw [bet_phi_t, rho_phi0]; exact blk_sg n _
  | s1 => rw [bet_phi_s1, rho_phi0]; exact blk_sg n _
  | s2 => rw [bet_phi_s2, rho_phi0]; exact blk_sg n _
  | x => 
    rw [show phi0 .x = FreeGroup.of .x from rfl, bet_of]; exact one_add_sg (i := e2 n) (j := e1 n) rfl rfl
  | y1 =>
    rw [show phi0 .y1 = FreeGroup.of .y1 from rfl, bet_of]; exact one_add_sg (i := d1 n) (j := e2 n) (sg_0 n 0) rfl
  | y2 =>
    rw [show phi0 .y2 = FreeGroup.of .y2 from rfl, bet_of]; exact one_add_sg (i := d2 n) (j := e2 n) (sg_0 n 1) rfl
  | z1 =>
    rw [show phi0 .z1 = FreeGroup.of .z1 from rfl, bet_of]; exact one_add_sg (i := e3 n) (j := d1 n) rfl (sg_0 n 0)
  | z2 =>
    rw [show phi0 .z2 = FreeGroup.of .z2 from rfl, bet_of]; exact one_add_sg (i := e3 n) (j := d2 n) rfl (sg_0 n 1)
  | X =>
    have h := blk_sg n (rho0 .X)
    rw [← rho_phi0, show phi0 .X = FreeGroup.of .X from rfl, rho_of] at h
    rw [show phi0 .X = FreeGroup.of .X from rfl, bet_of]; exact h
  | Y =>
    have h := blk_sg n (rho0 .Y)
    rw [← rho_phi0, show phi0 .Y = FreeGroup.of .Y from rfl, rho_of] at h
    rw [show phi0 .Y = FreeGroup.of .Y from rfl, bet_of]; exact h
  | p =>
    have h := blk_sg n (rho0 .p)
    rw [← rho_phi0, show phi0 .p = FreeGroup.of .p from rfl, rho_of] at h
    rw [show phi0 .p = FreeGroup.of .p from rfl, bet_of]; exact h
  | q =>
    have h := blk_sg n (rho0 .q)
    rw [← rho_phi0, show phi0 .q = FreeGroup.of .q from rfl, rho_of] at h
    rw [show phi0 .q = FreeGroup.of .q from rfl, bet_of]; exact h
  | r =>
    have h := blk_sg n (rho0 .r)
    rw [← rho_phi0, show phi0 .r = FreeGroup.of .r from rfl, rho_of] at h
    rw [show phi0 .r = FreeGroup.of .r from rfl, bet_of]; exact h

def betS (n : ℕ) : Gam →* Matrix (B n) (B n) F2 where
  toFun g := (bet n (phiG g)).submatrix (sg n) (sg n)
  map_one' := by rw [map_one, map_one, Matrix.submatrix_one_equiv]
  map_mul' g h := by rw [map_mul, map_mul, Matrix.submatrix_mul_equiv]

lemma bet_phi (n : ℕ) (g : Gam) (u v : B n) : bet n (phiG g) (sg n u) (sg n v) = bet n g u v := by
  have : betS n = bet n := FreeGroup.ext_hom _ _ fun a => by
    show (bet n (phiG (FreeGroup.of a))).submatrix (sg n) (sg n) = _
    rw [phiG_of, bet_phi0]
  exact congrFun (congrFun (DFunLike.congr_fun this g) u) v

/-- `phi` intertwines the step map through the basis permutation -/
theorem Th_phi (n : ℕ) (x : Aw) : ∀ u v, Th n (phA x) (sg n u) (sg n v) = phA (Th n x u v) := by
  have hmul : ∀ x y : Aw, (∀ u v, Th n (phA x) (sg n u) (sg n v) = phA (Th n x u v)) →
      (∀ u v, Th n (phA y) (sg n u) (sg n v) = phA (Th n y u v)) →
      ∀ u v, Th n (phA (x * y)) (sg n u) (sg n v) = phA (Th n (x * y) u v) := by
    intro x y hx hy u v
    rw [map_mul, map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum, ← Equiv.sum_comp (sg n)]
    exact Finset.sum_congr rfl fun w _ => by rw [hx, hy, map_mul]
  have hone : ∀ u v, Th n (phA 1) (sg n u) (sg n v) = phA (Th n 1 u v) := by
    intro u v
    rw [map_one, map_one, Matrix.one_apply, Matrix.one_apply]
    simp only [(sg n).injective.eq_iff]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  induction x using Aw_ind with
  | h0 => intro u v; rw [map_zero, map_zero, Matrix.zero_apply, Matrix.zero_apply, map_zero]
  | h1 => exact hone
  | ha x y hx hy => 
    intro u v
    rw [map_add, map_add, map_add, Matrix.add_apply, Matrix.add_apply, map_add, hx, hy]
  | hD g x hx =>
    refine hmul _ _ (fun u v => ?_) hx
    rw [phA_D, Th_D_apply, Th_D_apply, aa_sg, bb_sg, map_add, map_add, map_mul, map_mul, map_sub, map_sub, phA_D, phA_B, map_one,
      AlgHom.commutes, AlgHom.commutes, Matrix.one_apply, Matrix.one_apply]
    simp only [(sg n).injective.eq_iff]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  | hB g x hx =>
    refine hmul _ _ (fun u v => ?_) hx
    rw [phA_B, Th_B_apply, Th_B_apply, bet_phi, AlgHom.commutes]

lemma ter_phi (x : Aw) : ter (phA x) = phC.mapMatrix (ter x) := by
  refine hm_ext (f := ter.comp phA) (g := phC.mapMatrix.comp ter) (fun g => ?_) (fun g => ?_) x
  · show ter (phA (Dg g)) = phC.mapMatrix (ter (Dg g))
    rw [phA_D, show ter (Dg (phiG g)) = rho (phiG g) from hm_D _ _ _, show ter (Dg g) = rho g from hm_D _ _ _, rho_phi]
  · show ter (phA (Bg g)) = phC.mapMatrix (ter (Bg g))
    rw [phA_B, show ter (Bg (phiG g)) = 1 from hm_B _ _ _, show ter (Bg g) = 1 from hm_B _ _ _]
    exact (map_one (phC.mapMatrix (m := Fin 2))).symm

lemma Z_phi (l : ℕ) : ∀ m x, Z l m (phA x) ↔ Z l m x := by
  induction l with
  | zero =>
    intro m x
    show ter (phA x) = 0 ↔ ter x = 0
    rw [ter_phi]
    constructor
    · intro h
      ext1 i j
      have h1 : phC (ter x i j) = 0 := congrFun (congrFun h i) j
      rw [← psC_phC (ter x i j), h1, map_zero]; rfl
    · intro h; rw [h, map_zero]
  | succ l ih =>
    intro m x
    constructor
    · intro h u v
      have := h (sg m u) (sg m v)
      rw [Th_phi] at this
      exact (ih _ _).1 this
    · intro h u v
      have := (ih _ _).2 (h ((sg m).symm u) ((sg m).symm v))
      rw [← Th_phi, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this

lemma Im_phi (m : ℕ) (x : Aw) : phA x ∈ Im m ↔ x ∈ Im m := by
  constructor
  · rintro ⟨N, hN⟩; exact ⟨N, fun l hl => (Z_phi l m x).1 (hN l hl)⟩
  · rintro ⟨N, hN⟩; exact ⟨N, fun l hl => (Z_phi l m x).2 (hN l hl)⟩

/-- the automorphism `phi` of `R m` -/
def phR (m : ℕ) : R m ≃+* R m :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift (Im m) ((mk m).comp phA.toRingHom) (fun x hx => (mk_eq_zero m _).2 ((Im_phi m x).2 hx)))
    (Ideal.Quotient.lift (Im m) ((mk m).comp psA.toRingHom) (fun x hx => (mk_eq_zero m _).2 ((Im_phi m _).1 (by
      show phA (psA x) ∈ Im m
      rw [phA_psA]; exact hx))))
    (RingHom.ext fun y => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact congrArg (mk m) (phA_psA y))
    (RingHom.ext fun y => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact congrArg (mk m) (psA_phA y))

lemma phR_mk (m : ℕ) (x : Aw) : phR m (mk m x) = mk m (phA x) := rfl
lemma phR_D (m : ℕ) (g : Gam) : phR m (mk m (Dg g)) = mk m (Dg (phiG g)) := by rw [phR_mk, phA_D]
lemma phR_B (m : ℕ) (g : Gam) : phR m (mk m (Bg g)) = mk m (Bg (phiG g)) := by rw [phR_mk, phA_B]

lemma eps_phR (m : ℕ) (x : R m) : eps m (phR m x) = eps m x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  show aug (phA x) = aug x
  refine hm_ext (f := aug.comp phA) (g := aug) (fun g => ?_) (fun g => ?_) x
  · show aug (phA (Dg g)) = _
    rw [phA_D, aug_D, aug_D]
  · show aug (phA (Bg g)) = _
    rw [phA_B, aug_B, aug_B]

/-! ### The relations `p = 1 + (X-1)(Y-1)`, `q = 1 + (Y-1)(X-1)` in `R m` -/

lemma ms_sq : (ms (0, 0, 1) - 1) * (ms (0, 0, 1) - 1) = ms (0, 0, 2) - 1 := by
  have h1 : ms (0, 0, 2) = ms (0, 0, 1) * ms (0, 0, 1) := by rw [ms_mul]; rfl
  rw [h1]; linear_combination (1 - ms (0, 0, 1)) * C_two

lemma rel_p : (rho0 .p : M2C) = 1 + ((rho0 .X : M2C) - 1) * ((rho0 .Y : M2C) - 1) := by
  show (Matrix.diagonal ![ms (0, 0, 2), ms 0] : M2C) = 1 + (1 + Matrix.single 0 1 (ms (0, 0, 1) - 1) - 1) * (1 + Matrix.single 1 0 (ms (0, 0, 1) - 1) - 1)
  rw [add_sub_cancel_left, add_sub_cancel_left, Matrix.single_mul_single_same, ms_sq]
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [ms_zero]
lemma rel_q : (rho0 .q : M2C) = 1 + ((rho0 .Y : M2C) - 1) * ((rho0 .X : M2C) - 1) := by
  show (Matrix.diagonal ![ms 0, ms (0, 0, 2)] : M2C) = 1 + (1 + Matrix.single 1 0 (ms (0, 0, 1) - 1) - 1) * (1 + Matrix.single 0 1 (ms (0, 0, 1) - 1) - 1)
  rw [add_sub_cancel_left, add_sub_cancel_left, Matrix.single_mul_single_same, ms_sq]
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [ms_zero]

lemma blk_rel (n : ℕ) {K K1 K2 : M2C} (h : K = 1 + (K1 - 1) * (K2 - 1)) :
    blk _ (vpart n K) - 1 = (blk _ (vpart n K1) - 1) * (blk _ (vpart n K2) - 1) := by
  have h0 : ∀ L : M2C, blk (Fin 2 × Gn n) (vpart n L) - 1 = Matrix.fromBlocks 0 0 0 (vpart n (L - 1)) := by
    intro L
    rw [map_sub, map_one, ← Matrix.fromBlocks_one]
    show Matrix.fromBlocks 1 0 0 (vpart n L) - Matrix.fromBlocks 1 0 0 1 = _
    rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp [sub_eq_add_neg]
  rw [h0, h0, h0, Matrix.fromBlocks_multiply, h, add_sub_cancel_left, map_mul]
  simp

lemma step_alg {M : Type} [Ring M] (P Q a a' b b' c c' : M) (h1 : P * P = P) (h2 : Q * Q = Q) (h3 : P * Q = 0) (h4 : Q * P = 0)
    (k1 : b * P = P * b) (k2 : b * Q = Q * b) (k3 : b' * P = P * b') (k4 : b' * Q = Q * b') :
    P * a + Q * a' - (P * b + Q * b') * (P * c + Q * c') = P * (a - b * c) + Q * (a' - b' * c') := by
  have g1 : P * b * (P * c) = P * (b * c) := by rw [mul_assoc, ← mul_assoc b, k1, mul_assoc P b, ← mul_assoc P P, h1]
  have g2 : P * b * (Q * c') = 0 := by rw [mul_assoc, ← mul_assoc b, k2, mul_assoc Q b, ← mul_assoc P Q, h3, zero_mul]
  have g3 : Q * b' * (P * c) = 0 := by rw [mul_assoc, ← mul_assoc b', k3, mul_assoc P b', ← mul_assoc Q P, h4, zero_mul]
  have g4 : Q * b' * (Q * c') = Q * (b' * c') := by rw [mul_assoc, ← mul_assoc b', k4, mul_assoc Q b', ← mul_assoc Q Q, h2]
  rw [add_mul, mul_add, mul_add, g1, g2, g3, g4, mul_sub, mul_sub]
  abel

lemma inc_one (W S : Type) [Fintype W] [DecidableEq W] [Ring S] [Algebra F2 S] : inc W S 1 = 1 := map_one _

lemma D_rel_Z (a b c : Gam) (hr : rho a - 1 = (rho b - 1) * (rho c - 1))
    (hb : ∀ n, bet n a - 1 = (bet n b - 1) * (bet n c - 1)) (l : ℕ) :
    ∀ m, Z l m ((Dg a - 1) - (Dg b - 1) * (Dg c - 1)) ∧ Z l m ((Bg a - 1) - (Bg b - 1) * (Bg c - 1)) := by
  induction l with
  | zero =>
    intro m
    constructor
    · show ter _ = 0
      simp only [map_sub, map_mul, map_one, show ∀ g, ter (Dg g) = rho g from fun g => hm_D _ _ _]
      rw [hr, sub_self]
    · show ter _ = 0
      simp only [map_sub, map_mul, map_one, show ∀ g, ter (Bg g) = 1 from fun g => hm_B _ _ _]
      simp
  | succ l ih =>
    intro m
    constructor
    · have h1 : ∀ g, Th m (Dg g - 1) = inc _ Aw (aa m) * Matrix.scalar _ (Dg g - 1) + inc _ Aw (bb m) * Matrix.scalar _ (Bg g - 1) := by
        intro g; rw [map_sub, Th_D, map_one]; abel
      have h2 : Th m ((Dg a - 1) - (Dg b - 1) * (Dg c - 1)) =
          inc _ Aw (aa m) * Matrix.scalar _ ((Dg a - 1) - (Dg b - 1) * (Dg c - 1)) +
          inc _ Aw (bb m) * Matrix.scalar _ ((Bg a - 1) - (Bg b - 1) * (Bg c - 1)) := by
        rw [map_sub, map_mul, h1, h1, h1, map_sub (Matrix.scalar (B m)) (Dg a - 1), map_sub (Matrix.scalar (B m)) (Bg a - 1),
          map_mul (Matrix.scalar (B m)) (Dg b - 1), map_mul (Matrix.scalar (B m)) (Bg b - 1)]
        exact step_alg _ _ _ _ _ _ _ _ (by rw [← map_mul, aa_aa]) (by rw [← map_mul, bb_bb]) (by rw [← map_mul, aa_bb, map_zero])
          (by rw [← map_mul, bb_aa, map_zero]) (inc_dia _ _) (inc_dia _ _) (inc_dia _ _) (inc_dia _ _)
      intro u v
      rw [h2, Matrix.add_apply, inc_scalar_apply, inc_scalar_apply]
      exact Z_add _ _ (Z_left _ _ _ (ih _).1) (Z_left _ _ _ (ih _).2)
    · have h2 : Th m ((Bg a - 1) - (Bg b - 1) * (Bg c - 1)) = 0 := by
        rw [map_sub, map_mul, map_sub, map_sub, map_sub, map_one, Th_B, Th_B, Th_B]
        have := congrArg (inc (B m) Aw) (hb m)
        rw [map_sub, map_mul, map_sub, map_sub, inc_one] at this
        rw [this, sub_self]
      intro u v
      rw [h2]; exact Z_zero _ _

lemma D_rel (m : ℕ) (a b c : Lt) (hr : (rho0 a : M2C) = 1 + ((rho0 b : M2C) - 1) * ((rho0 c : M2C) - 1))
    (ha : ∀ n, (bet0 n a : Matrix (B n) (B n) F2) = blk _ (vpart n (rho0 a)))
    (hb : ∀ n, (bet0 n b : Matrix (B n) (B n) F2) = blk _ (vpart n (rho0 b)))
    (hc : ∀ n, (bet0 n c : Matrix (B n) (B n) F2) = blk _ (vpart n (rho0 c))) :
    mk m (Dg (FreeGroup.of a)) - 1 = (mk m (Dg (FreeGroup.of b)) - 1) * (mk m (Dg (FreeGroup.of c)) - 1) := by
  have h := fun l => (D_rel_Z (FreeGroup.of a) (FreeGroup.of b) (FreeGroup.of c)
    (by rw [rho_of, rho_of, rho_of]; nth_rewrite 1 [hr]; rw [add_sub_cancel_left])
    (fun n => by rw [bet_of, bet_of, bet_of, ha, hb, hc]; exact blk_rel n hr) l m).1
  have h1 := (mk_eq_zero m _).2 ⟨0, fun l _ => h l⟩
  rw [map_sub, map_mul, map_sub, map_sub, map_sub, map_one, sub_eq_zero] at h1
  exact h1

/-- `D(p) - 1 = (D(X) - 1)(D(Y) - 1)` -/
theorem D_p (m : ℕ) : mk m (Dg (FreeGroup.of .p)) - 1 = (mk m (Dg (FreeGroup.of .X)) - 1) * (mk m (Dg (FreeGroup.of .Y)) - 1) :=
  D_rel m _ _ _ rel_p (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
/-- `D(q) - 1 = (D(Y) - 1)(D(X) - 1)` -/
theorem D_q (m : ℕ) : mk m (Dg (FreeGroup.of .q)) - 1 = (mk m (Dg (FreeGroup.of .Y)) - 1) * (mk m (Dg (FreeGroup.of .X)) - 1) :=
  D_rel m _ _ _ rel_q (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ### Terminal matrices over the Laurent ring -/

/-- words of length `l` starting at level `m` -/
def Lev : ℕ → ℕ → Type
  | 0, _ => Unit
  | l + 1, m => B m × Lev l (m + 1)

def LevF : ∀ l m, Fintype (Lev l m)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | l + 1, m => letI := LevF l (m + 1); inferInstanceAs (Fintype (B m × Lev l (m + 1)))
def LevD : ∀ l m, DecidableEq (Lev l m)
  | 0, _ => inferInstanceAs (DecidableEq Unit)
  | l + 1, m => letI := LevD l (m + 1); inferInstanceAs (DecidableEq (B m × Lev l (m + 1)))
instance (l m : ℕ) : Fintype (Lev l m) := LevF l m
instance (l m : ℕ) : DecidableEq (Lev l m) := LevD l m

/-- entries at depth `l` -/
def TmF : ∀ l m, Aw → Matrix (Lev l m) (Lev l m) M2C
  | 0, _, x => fun _ _ => ter x
  | l + 1, m, x => fun u v => TmF l (m + 1) (Th m x u.1 v.1) u.2 v.2

lemma Z_iff_TmF (l : ℕ) : ∀ m x, Z l m x ↔ TmF l m x = 0 := by
  induction l with
  | zero =>
    intro m x
    exact ⟨fun h => by ext1 u v; exact h, fun h => congrFun (congrFun h ()) ()⟩
  | succ l ih =>
    intro m x
    constructor
    · intro h; ext1 u v
      exact congrFun (congrFun ((ih _ _).1 (h u.1 v.1)) u.2) v.2
    · intro h u v
      refine (ih _ _).2 ?_
      ext1 i j
      exact congrFun (congrFun h (u, i)) (v, j)

lemma TmF_add (l : ℕ) : ∀ m x y, TmF l m (x + y) = TmF l m x + TmF l m y := by
  induction l with
  | zero => intro m x y; ext1 u v; exact map_add ter x y
  | succ l ih =>
    intro m x y; ext1 u v
    show TmF l (m + 1) (Th m (x + y) u.1 v.1) u.2 v.2 = _
    rw [map_add, Matrix.add_apply, ih]; rfl

lemma TmF_zero (l m : ℕ) : TmF l m 0 = 0 := (Z_iff_TmF l m 0).1 (Z_zero l m)

lemma TmF_sum (l m : ℕ) {ι : Type} (s : Finset ι) (f : ι → Aw) : TmF l m (∑ i ∈ s, f i) = ∑ i ∈ s, TmF l m (f i) :=
  map_sum (⟨⟨TmF l m, TmF_zero l m⟩, TmF_add l m⟩ : Aw →+ Matrix (Lev l m) (Lev l m) M2C) f s

lemma TmF_one (l : ℕ) : ∀ m, TmF l m 1 = 1 := by
  induction l with
  | zero => intro m; ext1 u v; exact (map_one ter).trans (Matrix.one_apply_eq u).symm
  | succ l ih =>
    intro m; ext1 u v
    show TmF l (m + 1) (Th m 1 u.1 v.1) u.2 v.2 = _
    obtain ⟨u, i⟩ := u
    obtain ⟨v, j⟩ := v
    rw [map_one, Matrix.one_apply]
    by_cases h : u = v
    · subst h
      rw [if_pos rfl, ih]
      by_cases h' : i = j
      · subst h'; rw [Matrix.one_apply_eq]; exact (Matrix.one_apply_eq (n := Lev (l + 1) m) (u, i)).symm
      · rw [Matrix.one_apply_ne h']; exact (Matrix.one_apply_ne (n := Lev (l + 1) m) (fun h => h' (congrArg Prod.snd h))).symm
    · rw [if_neg h, TmF_zero]; exact (Matrix.one_apply_ne (n := Lev (l + 1) m) (fun h' => h (congrArg Prod.fst h'))).symm

lemma TmF_mul (l : ℕ) : ∀ m x y, TmF l m (x * y) = TmF l m x * TmF l m y := by
  induction l with
  | zero =>
    intro m x y; ext1 u v
    rw [Matrix.mul_apply]
    refine (map_mul ter x y).trans ?_
    exact (Fintype.sum_unique (ι := Unit) (fun _ => ter x * ter y)).symm
  | succ l ih =>
    intro m x y; ext1 u v
    show TmF l (m + 1) (Th m (x * y) u.1 v.1) u.2 v.2 = _
    rw [map_mul, Matrix.mul_apply, TmF_sum, Matrix.sum_apply, Matrix.mul_apply]
    refine Eq.trans ?_ (Fintype.sum_prod_type (fun w : B m × Lev l (m + 1) => TmF (l + 1) m x u w * TmF (l + 1) m y w v)).symm
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih, Matrix.mul_apply]; rfl

/-- the depth `l` matrix representation over `M_2` of the Laurent ring -/
def Tm (l m : ℕ) : Aw →+* Matrix (Lev l m) (Lev l m) M2C where
  toFun := TmF l m
  map_one' := TmF_one l m
  map_mul' := TmF_mul l m
  map_zero' := TmF_zero l m
  map_add' := TmF_add l m

/-- an identity holds in `R m` iff it holds in all deep enough terminal matrices -/
theorem mk_eq_iff_Tm (m : ℕ) (x y : Aw) : mk m x = mk m y ↔ ∃ N, ∀ l ≥ N, Tm l m x = Tm l m y := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun l hl => ?_⟩
    rw [← sub_eq_zero, ← map_sub]; exact (Z_iff_TmF _ _ _).1 (hN l hl)
  · rintro ⟨N, hN⟩
    refine ⟨N, fun l hl => (Z_iff_TmF _ _ _).2 ?_⟩
    have := hN l hl
    rw [← sub_eq_zero, ← map_sub] at this; exact this

/-- permutation of the words -/
def sgL : ∀ l m, Lev l m ≃ Lev l m
  | 0, _ => Equiv.refl _
  | l + 1, m => Equiv.prodCongr (sg m) (sgL l (m + 1))

/-- `phi` acts on terminal matrices by a permutation and `phi_C` -/
theorem Tm_phi (l : ℕ) : ∀ m x u v, Tm l m (phA x) (sgL l m u) (sgL l m v) = phC.mapMatrix (Tm l m x u v) := by
  induction l with
  | zero => intro m x u v; exact ter_phi x
  | succ l ih =>
    intro m x u v
    show TmF l (m + 1) (Th m (phA x) (sg m u.1) (sg m v.1)) (sgL l (m + 1) u.2) (sgL l (m + 1) v.2) = _
    rw [Th_phi]
    exact ih (m + 1) _ _ _

/-! ### Terminal entries are diagonal modulo `w - 1` -/

/-- `w ↦ 1` -/
def phW : C →ₐ[F2] C := AddMonoidAlgebra.lift F2 _ _
  { toFun := fun u => ms (u.toAdd.1, u.toAdd.2.1, 0)
    map_one' := ms_zero
    map_mul' := fun u v => by rw [ms_mul]; rfl }
lemma phW_ms (u : ℤ × ℤ × ℤ) : phW (ms u) = ms (u.1, u.2.1, 0) := by
  unfold phW; rw [show ms u = AddMonoidAlgebra.single u 1 from rfl, AddMonoidAlgebra.lift_single, one_smul]; rfl

def Dgl (K : M2C) : Prop := phW (K 0 1) = 0 ∧ phW (K 1 0) = 0

lemma Dgl_mul {K K' : M2C} (h : Dgl K) (h' : Dgl K') : Dgl (K * K') := by
  constructor
  · rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul, h.1, h'.1, mul_zero, zero_mul, add_zero]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul, h.2, h'.2, mul_zero, zero_mul, add_zero]
lemma Dgl_dg (u v : ℤ × ℤ × ℤ) : Dgl (dgU u v : M2C) := ⟨map_zero phW, map_zero phW⟩
lemma Dgl_one : Dgl 1 := ⟨map_zero phW, map_zero phW⟩
lemma phW_w : phW (ms (0, 0, 1) - 1) = 0 := by
  rw [map_sub, phW_ms, map_one]; exact sub_self _
lemma phW_w1 : phW (ms (0, 0, 1)) = 1 := by rw [phW_ms]; exact ms_zero
lemma Dgl_X : Dgl (1 + Matrix.single 0 1 (ms (0, 0, 1) - 1)) := by
  constructor <;> simp [phW_w]
lemma Dgl_Y : Dgl (1 + Matrix.single 1 0 (ms (0, 0, 1) - 1)) := by
  constructor <;> simp [phW_w]
lemma Dgl_X' : Dgl (1 - Matrix.single 0 1 (ms (0, 0, 1) - 1)) := by
  constructor <;> simp [phW_w1]
lemma Dgl_Y' : Dgl (1 - Matrix.single 1 0 (ms (0, 0, 1) - 1)) := by
  constructor <;> simp [phW_w1]

lemma Dgl_rho (g : Gam) : Dgl (rho g) := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Dgl_one
  | of a =>
    rw [rho_of]
    cases a with
    | t => exact Dgl_dg _ _
    | X => exact Dgl_X
    | Y => exact Dgl_Y
    | p => exact Dgl_dg _ _
    | q => exact Dgl_dg _ _
    | s1 => exact Dgl_dg _ _
    | s2 => exact Dgl_dg _ _
    | r => exact Dgl_dg _ _
    | _ => exact Dgl_one
  | inv_of a _ =>
    rw [rho_of_inv]
    cases a with
    | t => exact Dgl_dg _ _
    | X => exact Dgl_X'
    | Y => exact Dgl_Y'
    | p => exact Dgl_dg _ _
    | q => exact Dgl_dg _ _
    | s1 => exact Dgl_dg _ _
    | s2 => exact Dgl_dg _ _
    | r => exact Dgl_dg _ _
    | _ => exact Dgl_one
  | mul x y hx hy => rw [map_mul]; exact Dgl_mul hx hy

lemma Dgl_ter (x : Aw) : Dgl (ter x) := by
  induction x using Aw_ind with
  | h0 => rw [map_zero]; exact ⟨map_zero phW, map_zero phW⟩
  | h1 => rw [map_one]; exact Dgl_one
  | ha x y hx hy =>
    rw [map_add]
    exact ⟨by rw [Matrix.add_apply, map_add, hx.1, hy.1, add_zero], by rw [Matrix.add_apply, map_add, hx.2, hy.2, add_zero]⟩
  | hD g x hx => rw [map_mul, show ter (Dg g) = rho g from hm_D _ _ _]; exact Dgl_mul (Dgl_rho g) hx
  | hB g x hx => rw [map_mul, show ter (Bg g) = 1 from hm_B _ _ _]; exact Dgl_mul Dgl_one hx

/-- all entries of the terminal matrices are diagonal modulo `w - 1` -/
theorem Dgl_Tm (l : ℕ) : ∀ m x u v, Dgl (Tm l m x u v) := by
  induction l with
  | zero => intro m x u v; exact Dgl_ter x
  | succ l ih => intro m x u v; exact ih (m + 1) (Th m x u.1 v.1) u.2 v.2

end


end Tw

namespace Tw
noncomputable section
open Polynomial

instance : NoZeroDivisors C := inferInstance
instance : IsDomain C := NoZeroDivisors.to_isDomain C

lemma phC_ap (c : C) (u : ℤ × ℤ × ℤ) : (phC c).coeff (shr ℤ u) = c.coeff u := by
  induction c using C_ind with
  | h0 => rw [map_zero]; rfl
  | hg g =>
    rw [phC_ms]
    simp [ms, Finsupp.single_apply]
  | ha x y hx hy => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]

lemma phC_apn (n : ℕ) (c : C) (u : ℤ × ℤ × ℤ) :
    (phC^[n] c).coeff (u.1, u.2.1, u.2.2 + n * (2 * u.1 - 2 * u.2.1)) = c.coeff u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := phC_ap (phC^[n] c) (u.1, u.2.1, u.2.2 + n * (2 * u.1 - 2 * u.2.1))
    rw [Function.iterate_succ_apply', ← ih, ← h1]
    refine congrArg (phC (phC^[n] c)).coeff ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [shr, AddEquiv.coe_mk, Equiv.coe_fn_mk]; push_cast; ring

lemma fix_supp (c : C) (j : ℕ) (hj : 0 < j) (h : phC^[j] c = c) (u : ℤ × ℤ × ℤ) (hu : c.coeff u ≠ 0) : u.1 = u.2.1 := by
  by_contra hne
  have h1 : ∀ k : ℕ, phC^[j * k] c = c := by
    intro k; rw [Function.iterate_mul]; exact Function.iterate_fixed h k
  have h2 : ∀ k : ℕ, (u.1, u.2.1, u.2.2 + ((j * k : ℕ) : ℤ) * (2 * u.1 - 2 * u.2.1)) ∈ (c.coeff.support : Set (ℤ × ℤ × ℤ)) := by
    intro k
    have := phC_apn (j * k) c u
    rw [h1] at this
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    rw [this]; exact hu
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (u.1, u.2.1, u.2.2 + ((j * k : ℕ) : ℤ) * (2 * u.1 - 2 * u.2.1))) ?_ h2 (Finset.finite_toSet _)
  intro a b hab
  have h3 := congrArg (fun x : ℤ × ℤ × ℤ => x.2.2) hab
  simp only at h3
  have h4 : (2 * u.1 - 2 * u.2.1) ≠ 0 := by omega
  have h5 := mul_right_cancel₀ h4 (add_left_cancel h3)
  have h6 : j * a = j * b := by exact_mod_cast h5
  exact Nat.eq_of_mul_eq_mul_left hj h6

lemma phC_phW_fix (c : C) (h : ∀ u, c.coeff u ≠ 0 → u.1 = u.2.1) : phC (phW c) = phW c := by
  have h1 : c = ∑ u ∈ c.coeff.support, ms u := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single c]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h2 : c.coeff u ≠ 0 := Finsupp.mem_support_iff.1 hu
    have h3 : ∀ r : F2, r ≠ 0 → r = 1 := by decide
    rw [h3 _ h2]; rfl
  rw [h1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h2 := h u (Finsupp.mem_support_iff.1 hu)
  rw [phW_ms, phC_ms]
  congr 1
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [shr, AddEquiv.coe_mk, Equiv.coe_fn_mk]; rw [h2]; ring

lemma phC_it (n : ℕ) (i : ℤ) : phC^[n] (ms (i, 0, 0)) = ms (i, 0, 2 * n * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, phC_ms]
    congr 1
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [shr, AddEquiv.coe_mk, Equiv.coe_fn_mk]; push_cast; ring

lemma ms_inj {u v : ℤ × ℤ × ℤ} (h : ms u = ms v) : u = v := by
  have h1 := congrArg (fun c : C => c.coeff u) h
  by_contra hne
  simp [ms, Finsupp.single_apply, Ne.symm hne] at h1

def e2s (ι : Type) : ι × Fin 2 ≃ ι ⊕ ι where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
  left_inv := by rintro ⟨i, a⟩; fin_cases a <;> simp
  right_inv := by rintro (i | i) <;> simp

theorem key_alg {ι : Type} [Fintype ι] [DecidableEq ι] (P Pj U U' : Matrix (ι × Fin 2) (ι × Fin 2) C) (σ : ι ≃ ι)
    (j : ℕ) (hj : 0 < j) (hUU' : U * U' = 1)
    (hdiag : ∀ u v, phW (P (u, 0) (v, 1)) = 0 ∧ phW (P (u, 1) (v, 0)) = 0)
    (hPj : ∀ u v a b, Pj (σ u, a) (σ v, b) = phC^[j] (P (u, a) (v, b)))
    (hconj : U * Pj = P * U) (i : ℤ)
    (hdet : (Matrix.of fun u v => phW (P (u, 0) (v, 0))).det = ms (i, 0, 0)) : i = 0 := by
  have hf : ∀ n : ℕ, ⇑((phC : C →+* C) ^ n) = phC^[n] := fun n => RingHom.coe_pow _ n
  have c1 : Pj.charpoly = P.charpoly.map ((phC : C →+* C) ^ j) := by
    rw [← Matrix.charpoly_map]
    have : Pj = Matrix.reindex (σ.prodCongr (Equiv.refl (Fin 2))) (σ.prodCongr (Equiv.refl (Fin 2)))
        (((phC : C →+* C) ^ j).mapMatrix P) := by
      ext ⟨u, a⟩ ⟨v, b⟩
      obtain ⟨u, rfl⟩ := σ.surjective u
      obtain ⟨v, rfl⟩ := σ.surjective v
      rw [hPj]
      simp [hf]
    rw [this, Matrix.charpoly_reindex]; rfl
  have hU' : U' * U = 1 := mul_eq_one_comm.1 hUU'
  have c2 : Pj.charpoly = P.charpoly := by
    have : Pj = U' * (P * U) := by rw [← hconj, ← mul_assoc, hU', one_mul]
    rw [this, Matrix.charpoly_mul_comm, mul_assoc, hUU', mul_one]
  have c3 : ((P.charpoly).map (phW : C →+* C)).map (phC : C →+* C) = P.charpoly.map (phW : C →+* C) := by
    ext n : 1
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    refine phC_phW_fix _ (fix_supp _ j hj ?_)
    have := congrArg (fun p => Polynomial.coeff p n) (c1.symm.trans c2)
    simp only [Polynomial.coeff_map, hf] at this
    exact this
  set A : Matrix ι ι C := Matrix.of fun u v => phW (P (u, 0) (v, 0)) with hA
  set D : Matrix ι ι C := Matrix.of fun u v => phW (P (u, 1) (v, 1)) with hD
  have c4 : P.charpoly.map (phW : C →+* C) = A.charpoly * D.charpoly := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_fromBlocks_zero₂₁ (M₁₂ := 0), ← Matrix.charpoly_reindex (e2s ι)]
    congr 1
    ext (u | u) (v | v) : 1
    · rfl
    · first | exact (hdiag u v).1 | exact (hdiag u v).1.symm
    · first | exact (hdiag u v).2 | exact (hdiag u v).2.symm
    · rfl
  have c5 : ∀ n : ℕ, (P.charpoly.map (phW : C →+* C)).map ((phC : C →+* C) ^ n) = P.charpoly.map (phW : C →+* C) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact Polynomial.map_id
    | succ n ih => rw [pow_succ', RingHom.mul_def, ← Polynomial.map_map, ih, c3]
  classical
  let K := AlgebraicClosure (FractionRing C)
  let g : C →+* K := (algebraMap (FractionRing C) K).comp (algebraMap C (FractionRing C))
  have hg : Function.Injective g :=
    (algebraMap (FractionRing C) K).injective.comp (IsFractionRing.injective C (FractionRing C))
  set chi : K[X] := (P.charpoly.map (phW : C →+* C)).map g with hchi
  have hne : chi ≠ 0 := (((Matrix.charpoly_monic P).map _).map _).ne_zero
  have c6 : ∀ n : ℕ, g (ms (i, 0, 2 * n * i)) ∈ ((chi.roots.powerset.map Multiset.prod).toFinset : Set K) := by
    intro n
    have d1 : g (ms (i, 0, 2 * n * i)) = ((A.map ((phC : C →+* C) ^ n)).map g).det := by
      rw [← phC_it, ← hf, ← hdet]
      rw [show (A.map ((phC : C →+* C) ^ n)).map g = (g.comp ((phC : C →+* C) ^ n)).mapMatrix A from rfl, ← RingHom.map_det]
      rfl
    have d2 : ((A.map ((phC : C →+* C) ^ n)).map g).charpoly ∣ chi := by
      rw [hchi, ← c5 n, c4, Matrix.charpoly_map, Matrix.charpoly_map, Polynomial.map_mul, Polynomial.map_mul]
      exact dvd_mul_right _ _
    rw [d1, Matrix.det_eq_prod_roots_charpoly]
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_powerset]
    exact ⟨_, Polynomial.roots.le_of_dvd hne d2, rfl⟩
  by_contra hi
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => g (ms (i, 0, 2 * n * i))) ?_ c6 (Finset.finite_toSet _)
  intro a b hab
  have h1 := ms_inj (hg hab)
  simp only [Prod.mk.injEq, true_and] at h1
  have h2 := mul_right_cancel₀ hi h1
  omega

end
end Tw

namespace Tw
noncomputable section

/-- entries `(0,0)` modulo `w - 1`, a ring homomorphism -/
def psi (l m : ℕ) : Aw →+* Matrix (Lev l m) (Lev l m) C where
  toFun x := Matrix.of fun u v => phW (Tm l m x u v 0 0)
  map_one' := by
    ext u v
    rw [Matrix.of_apply, map_one]
    by_cases h : u = v
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h]; simp
  map_mul' x y := by
    ext u v : 1
    rw [Matrix.of_apply, map_mul, Matrix.mul_apply, Matrix.mul_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul, (Dgl_Tm l m x u w).1, zero_mul, add_zero]
    rfl
  map_zero' := by ext u v; rw [Matrix.of_apply, map_zero]; simp
  map_add' x y := by ext u v; rw [Matrix.of_apply, map_add]; simp

lemma psi_apply (l m : ℕ) (x : Aw) (u v : Lev l m) : psi l m x u v = phW (Tm l m x u v 0 0) := rfl

lemma det_rank1 {B L : Type} [Fintype B] [DecidableEq B] [Fintype L] [DecidableEq L] (c r : B → C)
    (h : ∑ v, r v * c v = 1) (D : Matrix L L C) (M : Matrix (B × L) (B × L) C)
    (hM : ∀ u v, M u v = (1 : Matrix (B × L) (B × L) C) u v + c u.1 * r v.1 * D u.2 v.2) : M.det = (1 + D).det := by
  let P : Matrix (B × L) L C := Matrix.of fun u w => c u.1 * (1 : Matrix L L C) u.2 w
  let Q : Matrix L (B × L) C := Matrix.of fun w v => r v.1 * D w v.2
  have h1 : M = 1 + P * Q := by
    ext u v
    rw [hM, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    simp only [P, Q, Matrix.of_apply, Matrix.one_apply]
    simp [mul_ite, ite_mul]
    ring
  have h2 : Q * P = D := by
    ext w w'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [P, Q, Matrix.of_apply, Matrix.one_apply]
    have : ∀ x : B, ∑ y : L, r x * D w y * (c x * if y = w' then 1 else 0) = (r x * c x) * D w w' := by
      intro x; simp [mul_ite]; ring
    simp only [this]
    rw [← Finset.sum_mul, h, one_mul]
  rw [h1, Matrix.det_one_add_mul_comm, h2]

lemma F2_unit (d : F2) (h : IsUnit d) : d = 1 := by
  revert h; revert d; decide

lemma ca_aa (n : ℕ) : ∃ c r : B n → F2, (∀ u v, aa n u v = c u * r v) ∧ ∑ v, r v * c v = 1 := by
  refine ⟨fun u => if u = e1 n then 1 else 0, fun v => (if v = e1 n then 1 else 0) + (if v = e2 n then 1 else 0)
    + (if v = e3 n then 1 else 0) + (if v = d1 n then 1 else 0), ?_, ?_⟩
  · intro u v
    simp only [aa, Matrix.add_apply, Matrix.single_apply, eq_comm (a := e1 n), eq_comm (a := e2 n), eq_comm (a := e3 n), eq_comm (a := d1 n)]
    by_cases h : u = e1 n <;> simp [h]
  · simp
lemma ca_bb (n : ℕ) : ∃ c r : B n → F2, (∀ u v, bb n u v = c u * r v) ∧ ∑ v, r v * c v = 1 := by
  refine ⟨fun u => (if u = e1 n then 1 else 0) + (if u = e2 n then 1 else 0), fun v => (if v = e2 n then 1 else 0)
    + (if v = e3 n then 1 else 0), ?_, ?_⟩
  · intro u v
    simp only [bb, Matrix.add_apply, Matrix.single_apply, eq_comm (a := e1 n), eq_comm (a := e2 n), eq_comm (a := e3 n)]
    by_cases h : u = e1 n
    · subst h; simp
    · by_cases h' : u = e2 n
      · subst h'; simp
      · simp [h, h']
  · simp [mul_add, Finset.sum_add_distrib]

/-- the block map for a matrix over `Aw` -/
def cmp (B : Type) [Fintype B] [DecidableEq B] (l m : ℕ) : Matrix B B Aw →+* Matrix (B × Lev l m) (B × Lev l m) C :=
  (Matrix.compRingEquiv B (Lev l m) C).toRingHom.comp (psi l m).mapMatrix

lemma cmp_apply {B : Type} [Fintype B] [DecidableEq B] (l m : ℕ) (X : Matrix B B Aw) (u v : B × Lev l m) :
    cmp B l m X u v = psi l m (X u.1 v.1) u.2 v.2 := rfl

lemma psi_alg (l m : ℕ) (r : F2) : psi l m (algebraMap F2 Aw r) = Matrix.scalar _ (algebraMap F2 C r) := by
  have : r = 0 ∨ r = 1 := by revert r; decide
  rcases this with h | h
  · subst h; simp
  · subst h; simp only [map_one]

lemma inc_sc {B : Type} [Fintype B] [DecidableEq B] (l m : ℕ) (M : Matrix B B F2) (x : Aw) (u v : B × Lev l m) :
    cmp B l m (inc B Aw M * Matrix.scalar B x) u v = algebraMap F2 C (M u.1 v.1) * psi l m x u.2 v.2 := by
  rw [cmp_apply, Matrix.scalar_apply, Matrix.mul_diagonal, inc_apply, map_mul, psi_alg, Matrix.scalar_apply, Matrix.diagonal_mul]

lemma cmp_det_mul {B : Type} [Fintype B] [DecidableEq B] (l m : ℕ) (X Y : Matrix B B Aw) :
    (cmp B l m (X * Y)).det = (cmp B l m X).det * (cmp B l m Y).det := by rw [map_mul, Matrix.det_mul]

lemma det_sc {B : Type} [Fintype B] [DecidableEq B] {l : ℕ} {M : Matrix B B F2} (h : ∃ c r : B → F2, (∀ u v, M u v = c u * r v) ∧ ∑ v, r v * c v = 1)
    (m : ℕ) (x : Aw) :
    (cmp B l m (1 + inc _ Aw M * Matrix.scalar _ (x - 1))).det = (psi l m x).det := by
  obtain ⟨c, r, h1, h2⟩ := h
  rw [det_rank1 (fun u => algebraMap F2 C (c u)) (fun u => algebraMap F2 C (r u)) ?_ (psi l m (x - 1))]
  · rw [map_sub, map_one, add_sub_cancel]
  · intro u v
    rw [map_add, map_one, Matrix.add_apply, inc_sc, h1, map_mul]
  · simp only [← map_mul]; rw [← map_sum, h2, map_one]

lemma det_psi_B (l : ℕ) : ∀ m g, (psi l m (Bg g)).det = 1 := by
  cases l with
  | zero =>
    intro m g
    have : psi 0 m (Bg g) = 1 := by
      ext u v
      have h0 : Tm 0 m (Bg g) u v = 1 := by show ter (Bg g) = 1; unfold ter; rw [hm_B]; rfl
      rw [psi_apply, h0]
      have : u = v := Subsingleton.elim (α := Unit) u v
      subst this; simp
    rw [this, Matrix.det_one]
  | succ l =>
    intro m g
    have h1 : psi (l + 1) m (Bg g) = Matrix.kroneckerMap (· * ·) ((bet m g).map (algebraMap F2 C)) (1 : Matrix (Lev l (m + 1)) (Lev l (m + 1)) C) := by
      ext u v : 1
      show psi l (m + 1) (Th m (Bg g) u.1 v.1) u.2 v.2 = algebraMap F2 C (bet m g u.1 v.1) * (1 : Matrix (Lev l (m + 1)) (Lev l (m + 1)) C) u.2 v.2
      rw [Th_B, inc_apply, psi_alg, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp
    have h2 : (bet m g).det = 1 := by
      refine F2_unit _ ((Matrix.isUnit_iff_isUnit_det _).1 ?_)
      exact Units.isUnit _
    have h3 : ((bet m g).map (algebraMap F2 C)).det = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h2, map_one]
    rw [h1]
    refine (Matrix.det_kronecker _ _).trans ?_
    rw [h3, Matrix.det_one, one_pow, one_pow, one_mul]

lemma det_psi_D (l : ℕ) : ∀ m, (psi l m (Dg (FreeGroup.of .t))).det = ms (1, 0, 0) := by
  induction l with
  | zero =>
    intro m
    refine (Matrix.det_unique (n := Unit) _).trans ?_
    show phW (ter (Dg (FreeGroup.of .t)) 0 0) = _
    have : ter (Dg (FreeGroup.of .t)) = (dgU (1, 0, 0) (0, 1, 0) : M2C) := by
      unfold ter; rw [hm_D]
      show ((FreeGroup.lift rho0 (FreeGroup.of .t) : M2Cˣ) : M2C) = _
      rw [FreeGroup.lift_apply_of]; rfl
    rw [this]
    show phW (ms (1, 0, 0)) = _
    rw [phW_ms]
  | succ l ih =>
    intro m
    have h1 : psi (l + 1) m (Dg (FreeGroup.of .t)) = cmp (B m) l (m + 1) (Th m (Dg (FreeGroup.of .t))) := rfl
    have h2 : Th m (Dg (FreeGroup.of .t)) =
        (1 + inc _ Aw (aa m) * Matrix.scalar _ (Dg (FreeGroup.of .t) - 1)) * (1 + inc _ Aw (bb m) * Matrix.scalar _ (Bg (FreeGroup.of .t) - 1)) := by
      rw [Th_D]
      have : ∀ s t : Aw, inc _ Aw (aa m) * Matrix.scalar _ s * (inc _ Aw (bb m) * Matrix.scalar _ t) = 0 := by
        intro s t
        rw [mul_assoc, ← mul_assoc (Matrix.scalar _ s), inc_dia, ← mul_assoc, ← mul_assoc, ← map_mul, aa_bb, map_zero, zero_mul, zero_mul]
      rw [mul_add, add_mul, add_mul, this, mul_one, one_mul, mul_one, add_zero]
    have h3 : (cmp (B m) l (m + 1) (Th m (Dg (FreeGroup.of .t)))).det = ms (1, 0, 0) := by
      rw [h2, cmp_det_mul, det_sc (ca_aa m), det_sc (ca_bb m), ih, det_psi_B, mul_one]
    exact (congrArg Matrix.det h1).trans h3

/-! ### lifting -/

/-- all entries -/
def fmp (l : ℕ) : Matrix (Fin 3) (Fin 3) Aw →+* Matrix ((Fin 3 × Lev l 1) × Fin 2) ((Fin 3 × Lev l 1) × Fin 2) C :=
  (Matrix.compRingEquiv (Fin 3 × Lev l 1) (Fin 2) C).toRingHom.comp
    ((Matrix.compRingEquiv (Fin 3) (Lev l 1) M2C).toRingHom.comp (Tm l 1).mapMatrix)

lemma fmp_apply (l : ℕ) (X : Matrix (Fin 3) (Fin 3) Aw) (u v : Fin 3 × Lev l 1) (a b : Fin 2) :
    fmp l X (u, a) (v, b) = Tm l 1 (X u.1 v.1) u.2 v.2 a b := rfl

lemma cmp_fmp (l : ℕ) (X : Matrix (Fin 3) (Fin 3) Aw) :
    cmp (Fin 3) l 1 X = Matrix.of fun u v => phW (fmp l X (u, 0) (v, 0)) := rfl

lemma ev_eq (X Y : Matrix (Fin 3) (Fin 3) Aw) (h : X.map (mk 1) = Y.map (mk 1)) : ∃ N, ∀ l ≥ N, fmp l X = fmp l Y := by
  have h1 : ∀ i j, ∃ N, ∀ l ≥ N, Tm l 1 (X i j) = Tm l 1 (Y i j) := fun i j =>
    (mk_eq_iff_Tm 1 _ _).1 (congrFun (congrFun h i) j)
  choose N hN using h1
  refine ⟨Finset.univ.sup fun p : Fin 3 × Fin 3 => N p.1 p.2, fun l hl => ?_⟩
  ext ⟨u, a⟩ ⟨v, b⟩
  rw [fmp_apply, fmp_apply, hN u.1 v.1 l (le_trans (Finset.le_sup (f := fun p : Fin 3 × Fin 3 => N p.1 p.2) (Finset.mem_univ (u.1, v.1))) hl)]

lemma lift_ex (P : M3 (R 1)) : ∃ X : Matrix (Fin 3) (Fin 3) Aw, X.map (mk 1) = P := by
  have : ∀ i j, ∃ x, mk 1 x = P i j := fun i j => Ideal.Quotient.mk_surjective _
  choose f hf using this
  exact ⟨Matrix.of f, by ext i j; exact hf i j⟩

lemma map_mk_mul (X Y : Matrix (Fin 3) (Fin 3) Aw) : (X * Y).map (mk 1) = X.map (mk 1) * Y.map (mk 1) :=
  map_mul (mk 1).mapMatrix X Y
lemma map_mk_one : (1 : Matrix (Fin 3) (Fin 3) Aw).map (mk 1) = 1 := map_one (mk 1).mapMatrix

def Rel (P : M3 (R 1)) (i : ℤ) : Prop :=
  ∀ X : Matrix (Fin 3) (Fin 3) Aw, X.map (mk 1) = P → ∃ N, ∀ l ≥ N, (cmp (Fin 3) l 1 X).det = ms (i, 0, 0)

lemma Rel_of (X : Matrix (Fin 3) (Fin 3) Aw) (i : ℤ) (h : ∀ l, (cmp (Fin 3) l 1 X).det = ms (i, 0, 0)) :
    Rel (X.map (mk 1)) i := by
  intro Y hY
  obtain ⟨N, hN⟩ := ev_eq Y X hY
  exact ⟨N, fun l hl => by rw [cmp_fmp, hN l hl, ← cmp_fmp, h]⟩

lemma Rel_one : Rel 1 0 := by
  rw [← map_mk_one]
  exact Rel_of _ _ fun l => by rw [map_one, Matrix.det_one]; exact ms_zero.symm

lemma Rel_mul {P Q : M3 (R 1)} {i j : ℤ} (hP : Rel P i) (hQ : Rel Q j) : Rel (P * Q) (i + j) := by
  intro Z hZ
  obtain ⟨X, hX⟩ := lift_ex P
  obtain ⟨Y, hY⟩ := lift_ex Q
  obtain ⟨N, hN⟩ := hP X hX
  obtain ⟨N', hN'⟩ := hQ Y hY
  obtain ⟨N'', hN''⟩ := ev_eq Z (X * Y) (by rw [hZ, map_mk_mul, hX, hY])
  refine ⟨max N (max N' N''), fun l hl => ?_⟩
  rw [cmp_fmp, hN'' l (by omega), ← cmp_fmp, map_mul, Matrix.det_mul, hN l (by omega), hN' l (by omega), ms_mul]
  simp

lemma Rel_inv {P Q : M3 (R 1)} {i : ℤ} (hP : Rel P i) (h : P * Q = 1) : Rel Q (-i) := by
  intro Y hY
  obtain ⟨X, hX⟩ := lift_ex P
  obtain ⟨N, hN⟩ := hP X hX
  obtain ⟨N', hN'⟩ := ev_eq (X * Y) 1 (by rw [map_mk_mul, hX, hY, h, map_mk_one])
  refine ⟨max N N', fun l hl => ?_⟩
  have h1 : (cmp (Fin 3) l 1 X).det * (cmp (Fin 3) l 1 Y).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, cmp_fmp, hN' l (by omega), ← cmp_fmp, map_one, Matrix.det_one]
  rw [hN l (by omega)] at h1
  have h2 : ms (-i, 0, 0) * ms (i, 0, 0) = 1 := by
    rw [ms_mul, ← ms_zero]; exact congrArg ms (Prod.ext (neg_add_cancel i) rfl)
  rw [← one_mul (Matrix.det _), ← h2, mul_assoc, h1, mul_one]

lemma sq_one (d : C) (h : d * d = 1) : d = 1 := by
  have h1 : (d + 1) * (d + 1) = 0 := by
    have : (d + 1) * (d + 1) = (d * d + 1) + (d + d) := by ring
    rw [this, h, two0, two0, add_zero]
  have h2 : d + 1 = 0 := mul_self_eq_zero.1 h1
  have h3 : d + 1 = 1 + 1 := by rw [h2, two0]
  exact add_right_cancel h3

lemma Rel_el (i j : Fin 3) (h : i ≠ j) (r : R 1) : Rel (el i j h r : M3 (R 1)) 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  have h1 : (el i j h (mk 1 x) : M3 (R 1)) = (1 + Matrix.single i j x : Matrix (Fin 3) (Fin 3) Aw).map (mk 1) := by
    show 1 + Matrix.single i j (mk 1 x) = (mk 1).mapMatrix (1 + Matrix.single i j x)
    rw [map_add, map_one]
    congr 1
    exact (Matrix.map_single i j x (mk 1)).symm
  rw [h1]
  refine Rel_of _ _ fun l => ?_
  have h2 : (1 + Matrix.single i j x : Matrix (Fin 3) (Fin 3) Aw) * (1 + Matrix.single i j x) = 1 := by
    have : Matrix.single i j x * Matrix.single i j x = 0 := Matrix.single_mul_single_of_ne _ _ _ _ h.symm _
    rw [mul_add, add_mul, add_mul, this, one_mul, mul_one, one_mul, add_zero, add_assoc, ← Matrix.single_add, two0]
    simp
  have h3 := congrArg (fun Z => (cmp (Fin 3) l 1 Z).det) h2
  simp only [map_mul, Matrix.det_mul, map_one, Matrix.det_one] at h3
  exact (sq_one _ h3).trans ms_zero.symm

lemma Rel_Kel (k : (M3 (R 1))ˣ) (hk : k ∈ Kel (eps 1)) : Rel (k : M3 (R 1)) 0 := by
  induction hk using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, j, h, r, _, rfl⟩ := hx; exact Rel_el i j h r
  | one => exact Rel_one
  | mul x y _ _ hx hy => exact Rel_mul hx hy
  | inv x _ hx => exact Rel_inv hx x.mul_inv

lemma Rel_dgu : Rel (dgu (Du 1 (FreeGroup.of .t)) : M3 (R 1)) 1 := by
  have h1 : (dgu (Du 1 (FreeGroup.of .t)) : M3 (R 1)) =
      (1 + Matrix.single 0 0 (Dg (FreeGroup.of .t) - 1) : Matrix (Fin 3) (Fin 3) Aw).map (mk 1) := by
    show Matrix.diagonal ![mk 1 (Dg (FreeGroup.of .t)), 1, 1] = _
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.single_apply]
  rw [h1]
  refine Rel_of _ _ fun l => ?_
  rw [det_rank1 (fun u : Fin 3 => if u = 0 then 1 else 0) (fun u : Fin 3 => if u = 0 then 1 else 0) (by simp)
    (psi l 1 (Dg (FreeGroup.of .t) - 1)), map_sub, map_one, add_sub_cancel, det_psi_D]
  intro u v
  rw [map_add, map_one, Matrix.add_apply]
  congr 1
  rw [cmp_apply, Matrix.single_apply]
  by_cases h : u.1 = 0
  · by_cases h' : v.1 = 0
    · simp [h, h']
    · rw [if_neg (fun h2 => h' h2.2.symm)]; simp [h']
  · rw [if_neg (fun h2 => h h2.1.symm)]; simp [h]

lemma Rel_zpow (g : (M3 (R 1))ˣ) (h : Rel (g : M3 (R 1)) 1) (i : ℤ) : Rel ((g ^ i : (M3 (R 1))ˣ) : M3 (R 1)) i := by
  induction i using Int.induction_on with
  | zero => rw [zpow_zero]; exact Rel_one
  | succ n ih => rw [zpow_add_one]; exact Rel_mul ih h
  | pred n ih => rw [zpow_sub_one]; exact Rel_mul ih (Rel_inv h g.mul_inv)

lemma phA_it (j : ℕ) (x : Aw) : mk 1 (phA^[j] x) = (phR 1)^[j] (mk 1 x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, phR_mk]

lemma Tm_it (l j : ℕ) (x : Aw) (u v : Lev l 1) (a b : Fin 2) :
    Tm l 1 (phA^[j] x) (((sgL l 1 : Equiv.Perm (Lev l 1)) ^ j) u) (((sgL l 1 : Equiv.Perm (Lev l 1)) ^ j) v) a b = phC^[j] (Tm l 1 x u v a b) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Tm_phi]
    rfl

theorem key : Key (eps 1) (phR 1) (Du 1 (FreeGroup.of .t)) := by
  intro k hk i j hi hj V hV
  apply hi
  have hP : Rel ((k * dgu (Du 1 (FreeGroup.of .t)) ^ i : (M3 (R 1))ˣ) : M3 (R 1)) i := by
    have := Rel_mul (Rel_Kel k hk) (Rel_zpow _ Rel_dgu i)
    rw [zero_add] at this
    exact this
  generalize ((k * dgu (Du 1 (FreeGroup.of .t)) ^ i : (M3 (R 1))ˣ) : M3 (R 1)) = P at hP hV
  obtain ⟨X, hX⟩ := lift_ex P
  obtain ⟨W, hW⟩ := lift_ex (V : M3 (R 1))
  obtain ⟨W', hW'⟩ := lift_ex ((V⁻¹ : (M3 (R 1))ˣ) : M3 (R 1))
  obtain ⟨N1, h1⟩ := hP X hX
  obtain ⟨N2, h2⟩ := ev_eq (W * W') 1 (by rw [map_mk_mul, hW, hW', map_mk_one]; exact V.mul_inv)
  have hX' : (X.map (phA^[j])).map (mk 1) = P.map ((phR 1)^[j]) := by
    ext a b
    rw [← hX]
    exact phA_it j _
  obtain ⟨N3, h3⟩ := ev_eq (W * X.map (phA^[j])) (X * W) (by rw [map_mk_mul, map_mk_mul, hX', hW, hX]; exact hV)
  have e2 := h2 (max N1 (max N2 N3)) (by omega)
  have e3 := h3 (max N1 (max N2 N3)) (by omega)
  have e1 := h1 (max N1 (max N2 N3)) (by omega)
  generalize max N1 (max N2 N3) = l at e1 e2 e3
  rw [map_mul, map_one] at e2
  rw [map_mul, map_mul] at e3
  refine key_alg (fmp l X) (fmp l (X.map (phA^[j]))) (fmp l W) (fmp l W')
    ((Equiv.refl (Fin 3)).prodCongr ((sgL l 1 : Equiv.Perm (Lev l 1)) ^ j)) j hj e2 ?_ ?_ e3 i e1
  · intro u v; exact Dgl_Tm l 1 (X u.1 v.1) u.2 v.2
  · intro u v a b; exact Tm_it l j (X u.1 v.1) u.2 v.2 a b

end
end Tw


section resid
variable {R : Type} [Ring R]

/-- (i) the powers of `J` meet in zero -/
theorem Jp_res (ε : R →+* ZMod 2) (hL : ∀ F : Finset R, Nonempty (Level R ε F)) (x : R)
    (h : ∀ n, x ∈ Jp ε n) : x = 0 := by
  by_contra hx
  obtain ⟨l⟩ := hL {x}
  letI := l.fι
  letI := l.dι
  letI := l.rA
  obtain ⟨u, v, _, huv⟩ := l.nonzero x (Finset.mem_singleton_self x) hx
  have h1 : (1 : l.A) ∈ l.L := by rw [← huv]; exact l.deep x (h l.c) u v
  obtain ⟨r, hr, hr1⟩ := l.full 1 (fun u v => by
    rw [Matrix.one_apply]; split_ifs
    · exact h1
    · exact l.L.zero_mem)
  have h2 : r = 1 := l.θinj (by rw [hr1]; exact (map_one l.θ).symm)
  rw [h2, map_one] at hr
  exact one_ne_zero hr

lemma phiGL_one : phiGL (1 : R ≃+* R) = 1 := by
  ext A i j; rfl
lemma phiGL_mul (f g : R ≃+* R) : phiGL (f * g) = phiGL f * phiGL g := by
  ext A i j; rfl
def phiH : (R ≃+* R) →* MulAut (M3 R)ˣ where
  toFun := phiGL
  map_one' := phiGL_one
  map_mul' := phiGL_mul

lemma Phi_apply (φ : R ≃+* R) (j : Multiplicative ℤ) (A : (M3 R)ˣ) (a b : Fin 3) :
    ((Phi φ j A : (M3 R)ˣ) : M3 R) a b = (φ ^ (Multiplicative.toAdd j)) ((A : M3 R) a b) := by
  have h : Phi φ j = phiGL (φ ^ (Multiplicative.toAdd j)) := by
    unfold Phi
    rw [zpowersHom_apply]
    exact (map_zpow phiH φ _).symm
  rw [h]; rfl

/-- the action on column vectors -/
def act {φ : R ≃+* R} (g : GG φ) (v : Fin 3 → R) : Fin 3 → R :=
  (g.left : M3 R).mulVec (fun i => (φ ^ (Multiplicative.toAdd g.right)) (v i))

variable {φ : R ≃+* R}

lemma act_one (v : Fin 3 → R) : act (1 : GG φ) v = v := by
  show (1 : M3 R).mulVec (fun i => (φ ^ (0 : ℤ)) (v i)) = v
  rw [Matrix.one_mulVec, zpow_zero]; rfl

lemma act_mul (g h : GG φ) (v : Fin 3 → R) : act (g * h) v = act g (act h v) := by
  have h1 : ((g * h).left : M3 R) = (g.left : M3 R) * ((Phi φ g.right h.left : (M3 R)ˣ) : M3 R) := by
    rw [SemidirectProduct.mul_left, Units.val_mul]
  have h2 : ∀ x, (φ ^ (Multiplicative.toAdd (g * h).right)) x =
      (φ ^ (Multiplicative.toAdd g.right)) ((φ ^ (Multiplicative.toAdd h.right)) x) := by
    intro x
    rw [SemidirectProduct.mul_right, toAdd_mul, zpow_add]; rfl
  unfold act
  rw [h1, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, h2, Phi_apply]

lemma act_sub (g : GG φ) (v w : Fin 3 → R) : act g (v - w) = act g v - act g w := by
  unfold act
  rw [← Matrix.mulVec_sub]
  congr 1
  funext i
  simp

lemma act_inv (g : GG φ) (v : Fin 3 → R) : act g (act g⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

variable {ε : R →+* ZMod 2}

lemma eps_zpow (hφε : ∀ r, ε (φ r) = ε r) (j : ℤ) (r : R) : ε ((φ ^ j) r) = ε r := by
  let H : Subgroup (R ≃+* R) :=
    { carrier := {ψ | ∀ r, ε (ψ r) = ε r}
      one_mem' := fun _ => rfl
      mul_mem' := fun {a b} ha hb r => (ha (b r)).trans (hb r)
      inv_mem' := fun {a} ha r => by
        have := ha (a⁻¹ r)
        rw [← this, ← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply] }
  exact (H.zpow_mem (show φ ∈ H from hφε) j) r

lemma Jp_auto (ψ : R ≃+* R) (h : ∀ r, ε (ψ r) = ε r) (n : ℕ) : ∀ x ∈ Jp ε n, ψ x ∈ Jp ε n := by
  induction n with
  | zero => intro x _; exact AddSubgroup.mem_top _
  | succ n ih =>
    intro x hx
    change x ∈ AddSubgroup.closure _ at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨ψ a, ψ b, by rw [h, ha], ih b hb, map_mul _ _ _⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx

lemma act_mem (hφε : ∀ r, ε (φ r) = ε r) (g : GG φ) (n : ℕ) (v : Fin 3 → R) (hv : ∀ i, v i ∈ Jp ε n) (i : Fin 3) :
    act g v i ∈ Jp ε n := by
  unfold act
  simp only [Matrix.mulVec, dotProduct]
  exact sum_mem fun j _ => Jp_mul_left ε n _ _ (Jp_auto _ (eps_zpow hφε _) n _ (hv j))

/-- elements raising the depth of vectors by `p` -/
def Dp (hφε : ∀ r, ε (φ r) = ε r) (p : ℕ) : Subgroup (GG φ) where
  carrier := {g | ∀ a, ∀ v : Fin 3 → R, (∀ i, v i ∈ Jp ε a) → ∀ i, (act g v - v) i ∈ Jp ε (a + p)}
  one_mem' := by
    intro a v _ i
    rw [act_one, sub_self]; exact zero_mem _
  mul_mem' := by
    intro g h hg hh a v hv i
    have : act (g * h) v - v = (act g (act h v) - act h v) + (act h v - v) := by rw [act_mul]; abel
    rw [this]
    exact add_mem (hg a _ (act_mem hφε h a v hv) i) (hh a v hv i)
  inv_mem' := by
    intro g hg a v hv i
    have : act g⁻¹ v - v = -(act g (act g⁻¹ v) - act g⁻¹ v) := by rw [act_inv]; abel
    rw [this]
    exact neg_mem (hg a _ (act_mem hφε g⁻¹ a v hv) i)

lemma Dp_comm (hφε : ∀ r, ε (φ r) = ε r) (p q : ℕ) (g h : GG φ) (hg : g ∈ Dp hφε p) (hh : h ∈ Dp hφε q) :
    ⁅g, h⁆ ∈ Dp hφε (p + q) := by
  intro a v hv i
  have hw := act_mem hφε (h * g)⁻¹ a v hv
  set w := act (h * g)⁻¹ v with hwd
  have e1 : act ⁅g, h⁆ v = act g (act h w) := by
    rw [hwd, ← act_mul, ← act_mul]; congr 1; rw [commutatorElement_def]; group
  have e2 : v = act h (act g w) := by
    rw [hwd, ← act_mul, ← act_mul, mul_inv_cancel, act_one]
  have e3 : act ⁅g, h⁆ v - v = (act g (act h w - w) - (act h w - w)) - (act h (act g w - w) - (act g w - w)) := by
    rw [e1, act_sub, act_sub]; nth_rewrite 1 [e2]; abel
  rw [e3]
  refine sub_mem ?_ ?_
  · have := hg (a + q) _ (hh a w hw) i
    rwa [show a + q + p = a + (p + q) by omega] at this
  · have := hh (a + p) _ (hg a w hw) i
    rwa [show a + p + q = a + (p + q) by omega] at this

lemma Dp_inl (hφε : ∀ r, ε (φ r) = ε r) (A : (M3 R)ˣ) (hA : ε.mapMatrix (A : M3 R) = 1) :
    (SemidirectProduct.inl A : GG φ) ∈ Dp hφε 1 := by
  intro a v hv i
  have h1 : act (SemidirectProduct.inl A : GG φ) v = (A : M3 R).mulVec v := by
    show (A : M3 R).mulVec (fun i => (φ ^ (0 : ℤ)) (v i)) = _
    rw [zpow_zero]; rfl
  have h2 : act (SemidirectProduct.inl A : GG φ) v - v = ((A : M3 R) - 1).mulVec v := by
    rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [h2]
  simp only [Matrix.mulVec, dotProduct]
  refine sum_mem fun j _ => ?_
  rw [add_comm a 1]
  refine Jp_mul ε 1 a _ ((mem_Jp_one ε _).2 ?_) _ (hv j)
  have h3 : ε ((A : M3 R) i j) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j := congrFun (congrFun hA i) j
  rw [Matrix.sub_apply, map_sub, h3, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma phi_depth (hφε : ∀ r, ε (φ r) = ε r) (hφ2 : ∀ r, ε r = 0 → φ r - r ∈ Jp ε 2) (a : ℕ) :
    ∀ x ∈ Jp ε a, φ x - x ∈ Jp ε (a + 1) := by
  induction a with
  | zero => intro x _; exact (mem_Jp_one ε _).2 (by rw [map_sub, hφε, sub_self])
  | succ a ih =>
    intro x hx
    change x ∈ AddSubgroup.closure _ at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨c, b, hc, hb, rfl⟩ := hx
      have e : φ (c * b) - c * b = (φ c - c) * φ b + c * (φ b - b) := by
        rw [map_mul, sub_mul, mul_sub]; abel
      rw [e]
      refine add_mem ?_ ?_
      · have := Jp_mul ε 2 a _ (hφ2 c hc) _ (Jp_auto φ hφε a b hb)
        rwa [show 2 + a = a + 1 + 1 by omega] at this
      · have := Jp_mul ε 1 (a + 1) _ ((mem_Jp_one ε c).2 hc) _ (ih b hb)
        rwa [show 1 + (a + 1) = a + 1 + 1 by omega] at this
    | zero => rw [map_zero, sub_self]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, add_sub_add_comm]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg, ← neg_sub']; exact neg_mem hx

lemma Dp_inr (hφε : ∀ r, ε (φ r) = ε r) (hφ2 : ∀ r, ε r = 0 → φ r - r ∈ Jp ε 2) :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) : GG φ) ∈ Dp hφε 1 := by
  intro a v hv i
  have h1 : act (SemidirectProduct.inr (Multiplicative.ofAdd 1) : GG φ) v = fun i => φ (v i) := by
    show (1 : M3 R).mulVec (fun i => (φ ^ (1 : ℤ)) (v i)) = _
    rw [Matrix.one_mulVec, zpow_one]
  rw [h1]
  exact phi_depth hφε hφ2 a _ (hv i)

lemma Gt_le_Dp (hφε : ∀ r, ε (φ r) = ε r) (hφ2 : ∀ r, ε r = 0 → φ r - r ∈ Jp ε 2) (t : Rˣ) (hεt : ε t = 1) :
    Gt ε φ t ≤ Dp hφε 1 := by
  refine sup_le ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, j, h, r, hr, rfl⟩
    refine Dp_inl hφε _ ?_
    show ε.mapMatrix (1 + Matrix.single i j r) = 1
    rw [map_add, map_one, RingHom.mapMatrix_apply, Matrix.map_single, hr, Matrix.single_zero, add_zero]
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · refine Dp_inl hφε _ ?_
      ext i j
      show ε (Matrix.diagonal ![(t : R), 1, 1] i j) = _
      fin_cases i <;> fin_cases j <;> simp [hεt]
    · exact Dp_inr hφε hφ2

lemma act_triv (hL : ∀ F : Finset R, Nonempty (Level R ε F)) (t : Rˣ) (key : Key ε φ t) (g : GG φ)
    (hg : ∀ n, ∀ v i, (act g v - v) i ∈ Jp ε n) : g = 1 := by
  have h1 : ∀ v, act g v = v := by
    intro v
    funext i
    exact sub_eq_zero.1 (Jp_res ε hL _ (fun n => hg n v i))
  have h2 : g.left = 1 := by
    refine Units.ext ?_
    ext i k
    have := congrFun (h1 (Pi.single k 1)) i
    have h3 : (fun i => (φ ^ (Multiplicative.toAdd g.right)) ((Pi.single k 1 : Fin 3 → R) i)) = Pi.single k 1 := by
      funext i
      by_cases h : i = k
      · subst h; simp
      · simp [h]
    unfold act at this
    rw [h3, Matrix.mulVec_single_one, Matrix.col_apply] at this
    rw [this, Units.val_one, Matrix.one_apply, Pi.single_apply]
  have h3 : φ ^ (Multiplicative.toAdd g.right) = 1 := by
    ext r
    have := congrFun (h1 (fun _ => r)) 0
    unfold act at this
    rw [h2, Units.val_one, Matrix.one_mulVec] at this
    exact this
  have h4 : Multiplicative.toAdd g.right = 0 := by
    by_contra h0
    have h5 : φ ^ (Multiplicative.toAdd g.right).natAbs = 1 := pow_natAbs_eq_one.2 h3
    refine key 1 (one_mem _) 1 (Multiplicative.toAdd g.right).natAbs one_ne_zero (Int.natAbs_pos.2 h0) 1 ?_
    rw [← RingAut.coe_pow, h5, Units.val_one, one_mul, mul_one]
    rfl
  exact SemidirectProduct.ext h2 (Multiplicative.toAdd.injective h4)

/-- congruence subgroups of `GG φ` -/
def Cn (hφε : ∀ r, ε (φ r) = ε r) (n : ℕ) : Subgroup (GG φ) where
  carrier := {g | ∀ v : Fin 3 → R, ∀ i, (act g v - v) i ∈ Jp ε n}
  one_mem' := by
    intro v i
    rw [act_one, sub_self]; exact zero_mem _
  mul_mem' := by
    intro g h hg hh v i
    have : act (g * h) v - v = (act g (act h v) - act h v) + (act h v - v) := by rw [act_mul]; abel
    rw [this]
    exact add_mem (hg _ i) (hh v i)
  inv_mem' := by
    intro g hg v i
    have : act g⁻¹ v - v = -(act g (act g⁻¹ v) - act g⁻¹ v) := by rw [act_inv]; abel
    rw [this]
    exact neg_mem (hg _ i)

lemma Cn_finiteIndex (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (hφε : ∀ r, ε (φ r) = ε r) (n : ℕ) : (Cn hφε n).FiniteIndex := by
  haveI := Jp_quot_finite ε h2 hgen n
  let F : GG φ → (Fin 3 → R ⧸ Jp ε n) → (Fin 3 → R ⧸ Jp ε n) :=
    fun g q i => QuotientAddGroup.mk (act g (fun j => (q j).out) i)
  have hF : ∀ g h, F g = F h → g⁻¹ * h ∈ Cn hφε n := by
    intro g h e v i
    let v' : Fin 3 → R := fun j => (QuotientAddGroup.mk (v j) : R ⧸ Jp ε n).out
    have hv : ∀ j, (v - v') j ∈ Jp ε n := by
      intro j
      have : (QuotientAddGroup.mk (v' j) : R ⧸ Jp ε n) = QuotientAddGroup.mk (v j) := QuotientAddGroup.out_eq' _
      have := QuotientAddGroup.eq.1 this
      rwa [neg_add_eq_sub] at this
    have h3 : ∀ j, (act h v' - act g v') j ∈ Jp ε n := by
      intro j
      have := congrFun (congrFun e (fun j => QuotientAddGroup.mk (v j))) j
      have := QuotientAddGroup.eq.1 this
      rwa [neg_add_eq_sub] at this
    have h4 : ∀ j, (act h v - act g v) j ∈ Jp ε n := by
      intro j
      have e4 : act h v - act g v = act h (v - v') - act g (v - v') + (act h v' - act g v') := by
        rw [act_sub, act_sub]; abel
      rw [e4]
      exact add_mem (sub_mem (act_mem hφε h n _ hv j) (act_mem hφε g n _ hv j)) (h3 j)
    have e5 : act (g⁻¹ * h) v - v = act g⁻¹ (act h v - act g v) := by
      rw [act_sub, ← act_mul, ← act_mul, inv_mul_cancel, act_one]
    rw [e5]
    exact act_mem hφε _ n _ h4 i
  haveI : Finite (GG φ ⧸ Cn hφε n) := by
    refine Finite.of_injective (fun x : GG φ ⧸ Cn hφε n => F x.out) ?_
    intro x y e
    have := hF _ _ e
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]
    exact QuotientGroup.eq.2 this
  exact Subgroup.finiteIndex_of_finite_quotient

/-- (ii) `G` is residually nilpotent and residually finite -/
theorem Gt_res (ε : R →+* ZMod 2) (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (hL : ∀ F : Finset R, Nonempty (Level R ε F)) (φ : R ≃+* R)
    (hφε : ∀ r, ε (φ r) = ε r) (hφ2 : ∀ r, ε r = 0 → φ r - r ∈ Jp ε 2)
    (t : Rˣ) (hεt : ε t = 1) (key : Key ε φ t) :
    (⨅ n : ℕ, (⊤ : Subgroup (Gt ε φ t)).lowerCentralSeries n) = ⊥ ∧ Group.ResiduallyFinite (Gt ε φ t) := by
  constructor
  · have hn : ∀ n : ℕ, (⊤ : Subgroup (Gt ε φ t)).lowerCentralSeries n ≤ (Dp hφε (n + 1)).comap (Gt ε φ t).subtype := by
      intro n
      induction n with
      | zero => intro g _; exact Gt_le_Dp hφε hφ2 t hεt g.2
      | succ n ih =>
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
        intro g hg h _
        exact Dp_comm hφε (n + 1) 1 _ _ (ih hg) (Gt_le_Dp hφε hφ2 t hεt h.2)
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_iInf] at hg
    refine Subgroup.mem_bot.2 (Subtype.ext (act_triv hL t key g.1 fun n v i => ?_))
    have := hn n (hg n) 0 v (fun _ => AddSubgroup.mem_top _) i
    rw [zero_add] at this
    exact Jp_antitone ε (Nat.le_succ n) this
  · rw [Group.residuallyFinite_iff_forall_finiteIndex]
    intro g hg
    refine Subtype.ext (act_triv hL t key g.1 fun n v i => ?_)
    haveI := Cn_finiteIndex h2 hgen hφε n
    exact (hg ((Cn hφε n).subgroupOf (Gt ε φ t))) v i

end resid


namespace Tw

lemma B_rel (m : ℕ) (a b c : Lt) (hr : (rho0 a : M2C) = 1 + ((rho0 b : M2C) - 1) * ((rho0 c : M2C) - 1))
    (ha : ∀ n, (bet0 n a : Matrix (B n) (B n) F2) = blk _ (vpart n (rho0 a)))
    (hb : ∀ n, (bet0 n b : Matrix (B n) (B n) F2) = blk _ (vpart n (rho0 b)))
    (hc : ∀ n, (bet0 n c : Matrix (B n) (B n) F2) = blk _ (vpart n (rho0 c))) :
    mk m (Bg (FreeGroup.of a)) - 1 = (mk m (Bg (FreeGroup.of b)) - 1) * (mk m (Bg (FreeGroup.of c)) - 1) := by
  have h := fun l => (D_rel_Z (FreeGroup.of a) (FreeGroup.of b) (FreeGroup.of c)
    (by rw [rho_of, rho_of, rho_of]; nth_rewrite 1 [hr]; rw [add_sub_cancel_left])
    (fun n => by rw [bet_of, bet_of, bet_of, ha, hb, hc]; exact blk_rel n hr) l m).2
  have h1 := (mk_eq_zero m _).2 ⟨0, fun l _ => h l⟩
  rw [map_sub, map_mul, map_sub, map_sub, map_sub, map_one, sub_eq_zero] at h1
  exact h1

theorem B_p (m : ℕ) : mk m (Bg (FreeGroup.of .p)) - 1 = (mk m (Bg (FreeGroup.of .X)) - 1) * (mk m (Bg (FreeGroup.of .Y)) - 1) :=
  B_rel m _ _ _ rel_p (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
theorem B_q (m : ℕ) : mk m (Bg (FreeGroup.of .q)) - 1 = (mk m (Bg (FreeGroup.of .Y)) - 1) * (mk m (Bg (FreeGroup.of .X)) - 1) :=
  B_rel m _ _ _ rel_q (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

section copy
variable {m : ℕ} (f : Gam →* R m) (hε : ∀ g, eps m (f g) = 1)
include hε

lemma J2_prod (a b : Gam) : (f a - 1) * (f b - 1) ∈ Jp (eps m) 2 :=
  _root_.MO.Jp_mul (eps m) 1 1 (f a - 1) ((_root_.MO.mem_Jp_one (eps m) (f a - 1)).2 (by rw [map_sub, hε, map_one, sub_self])) (f b - 1)
    ((_root_.MO.mem_Jp_one (eps m) (f b - 1)).2 (by rw [map_sub, hε, map_one, sub_self]))

omit hε in
lemma J2_self (x : R m) : x - x ∈ Jp (eps m) 2 := by rw [sub_self]; exact zero_mem _

omit hε in
lemma J2_mul {a b : Gam} (ha : f a - 1 ∈ Jp (eps m) 2) (hb : f b - 1 ∈ Jp (eps m) 2) : f (a * b) - 1 ∈ Jp (eps m) 2 := by
  have : f (a * b) - 1 = f a * (f b - 1) + (f a - 1) := by rw [map_mul, mul_sub, mul_one]; abel
  rw [this]; exact add_mem (Jp_mul_left _ 2 _ _ hb) ha

omit hε in
lemma J2_inv {a : Gam} (ha : f a - 1 ∈ Jp (eps m) 2) : f a⁻¹ - 1 ∈ Jp (eps m) 2 := by
  have : f a⁻¹ - 1 = -(f a⁻¹ * (f a - 1)) := by rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one]; abel
  rw [this]; exact neg_mem (Jp_mul_left _ 2 _ _ ha)

omit hε in
lemma J2_shift {a b : Gam} (hb : f b - 1 ∈ Jp (eps m) 2) : f (a * b) - f a ∈ Jp (eps m) 2 := by
  have : f (a * b) - f a = f a * (f b - 1) := by rw [map_mul, mul_sub, mul_one]
  rw [this]; exact Jp_mul_left _ 2 _ _ hb

lemma J2_rr (a : Gam) : f (a * a) - 1 ∈ Jp (eps m) 2 := by
  have : f (a * a) - 1 = (f a - 1) * (f a - 1) := by
    have h := two_R m (f a - 1)
    have h1 : f (a * a) - 1 = (f a - 1) * (f a - 1) + ((f a - 1) + (f a - 1)) := by rw [map_mul]; noncomm_ring
    rw [h1, h, add_zero]
  rw [this]; exact J2_prod f hε a a

lemma J2_copy (hp : f (FreeGroup.of .p) - 1 ∈ Jp (eps m) 2) (hq : f (FreeGroup.of .q) - 1 ∈ Jp (eps m) 2) (g : Gam) :
    f (phiG g) - f g ∈ Jp (eps m) 2 := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [map_one, sub_self]; exact zero_mem _
  | of a =>
    rw [phiG_of]
    cases a with
    | t =>
      show f (FreeGroup.of .t * FreeGroup.of .p * (FreeGroup.of .q)⁻¹) - _ ∈ _
      rw [mul_assoc]; exact J2_shift f (J2_mul f hp (J2_inv f hq))
    | s1 =>
      show f (FreeGroup.of .s1 * FreeGroup.of .r * FreeGroup.of .r) - _ ∈ _
      rw [mul_assoc]; exact J2_shift f (J2_rr f hε _)
    | s2 =>
      show f (FreeGroup.of .s2 * (FreeGroup.of .r)⁻¹ * (FreeGroup.of .r)⁻¹) - _ ∈ _
      rw [mul_assoc]; exact J2_shift f (J2_rr f hε _)
    | X => exact J2_self (f (FreeGroup.of .X))
    | Y => exact J2_self (f (FreeGroup.of .Y))
    | p => exact J2_self (f (FreeGroup.of .p))
    | q => exact J2_self (f (FreeGroup.of .q))
    | r => exact J2_self (f (FreeGroup.of .r))
    | x => exact J2_self (f (FreeGroup.of .x))
    | y1 => exact J2_self (f (FreeGroup.of .y1))
    | y2 => exact J2_self (f (FreeGroup.of .y2))
    | z1 => exact J2_self (f (FreeGroup.of .z1))
    | z2 => exact J2_self (f (FreeGroup.of .z2))
  | inv_of a ih =>
    have e : f (phiG (FreeGroup.of a)⁻¹) - f (FreeGroup.of a)⁻¹ =
        -(f (phiG (FreeGroup.of a)⁻¹) * (f (phiG (FreeGroup.of a)) - f (FreeGroup.of a)) * f (FreeGroup.of a)⁻¹) := by
      rw [mul_sub, sub_mul, ← map_mul f, ← map_mul phiG, inv_mul_cancel, map_one, map_one, one_mul, mul_assoc, ← map_mul f,
        mul_inv_cancel, map_one, mul_one]; abel
    rw [e]; exact neg_mem (Jp_mul_right _ 2 _ _ (Jp_mul_left _ 2 _ _ ih))
  | mul x y hx hy =>
    have e : f (phiG (x * y)) - f (x * y) = (f (phiG x) - f x) * f (phiG y) + f x * (f (phiG y) - f y) := by
      rw [map_mul, map_mul, map_mul, sub_mul, mul_sub]; abel
    rw [e]; exact add_mem (Jp_mul_right _ 2 _ _ hx) (Jp_mul_left _ 2 _ _ hy)

end copy

theorem phR_J2_all (m : ℕ) (r : R m) : phR m r - r ∈ Jp (eps m) 2 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hD : ∀ g, phR m (mk m (Dg g)) - mk m (Dg g) ∈ Jp (eps m) 2 := by
    intro g
    let f : Gam →* R m := ((mk m : Aw →+* R m) : Aw →* R m).comp DgH
    have hε : ∀ g, eps m (f g) = 1 := fun g => aug_D g
    rw [phR_D]
    exact J2_copy f hε (by
      show mk m (Dg (FreeGroup.of .p)) - 1 ∈ _
      rw [D_p]; exact J2_prod f hε _ _) (by
      show mk m (Dg (FreeGroup.of .q)) - 1 ∈ _
      rw [D_q]; exact J2_prod f hε _ _) g
  have hB : ∀ g, phR m (mk m (Bg g)) - mk m (Bg g) ∈ Jp (eps m) 2 := by
    intro g
    let f : Gam →* R m := ((mk m : Aw →+* R m) : Aw →* R m).comp BgH
    have hε : ∀ g, eps m (f g) = 1 := fun g => aug_B g
    rw [phR_B]
    exact J2_copy f hε (by
      show mk m (Bg (FreeGroup.of .p)) - 1 ∈ _
      rw [B_p]; exact J2_prod f hε _ _) (by
      show mk m (Bg (FreeGroup.of .q)) - 1 ∈ _
      rw [B_q]; exact J2_prod f hε _ _) g
  have hmul : ∀ a b : R m, phR m a - a ∈ Jp (eps m) 2 → phR m b - b ∈ Jp (eps m) 2 →
      phR m (a * b) - a * b ∈ Jp (eps m) 2 := by
    intro a b ha hb
    have e : phR m (a * b) - a * b = (phR m a - a) * phR m b + a * (phR m b - b) := by
      rw [map_mul, sub_mul, mul_sub]; abel
    rw [e]; exact add_mem (Jp_mul_right _ 2 _ _ ha) (Jp_mul_left _ 2 _ _ hb)
  change phR m (mk m x) - mk m x ∈ _
  induction x using Aw_ind with
  | h0 => rw [map_zero, map_zero, sub_self]; exact zero_mem _
  | h1 => rw [map_one, map_one, sub_self]; exact zero_mem _
  | ha x y hx hy => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hx hy
  | hD g x hx => rw [map_mul (mk m)]; exact hmul _ _ (hD g) hx
  | hB g x hx => rw [map_mul (mk m)]; exact hmul _ _ (hB g) hx

/-- (iii) -/
theorem phR_J2 : ∀ r, eps 1 r = 0 → phR 1 r - r ∈ Jp (eps 1) 2 := fun r _ => phR_J2_all 1 r

section diag
variable {S : Type} [Ring S]

/-- `diag(a,b,c)` -/
def dg3 (a b c : Sˣ) : (M3 S)ˣ where
  val := Matrix.diagonal ![(a : S), b, c]
  inv := Matrix.diagonal ![((a⁻¹ : Sˣ) : S), ((b⁻¹ : Sˣ) : S), ((c⁻¹ : Sˣ) : S)]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; fin_cases i <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; fin_cases i <;> simp

lemma vas_facts (x y : S) (P Q : Sˣ) (hP : (P : S) = 1 + x * y) (hQ : (Q : S) = 1 + y * x) :
    (P : S) * (x * ((Q⁻¹ : Sˣ) : S)) = x ∧ y * (x * ((Q⁻¹ : Sˣ) : S)) + ((Q⁻¹ : Sˣ) : S) = 1 := by
  constructor
  · have h : (P : S) * x = x * Q := by rw [hP, hQ]; noncomm_ring
    rw [← mul_assoc, h, mul_assoc, Units.mul_inv, mul_one]
  · have h : y * (x * ((Q⁻¹ : Sˣ) : S)) + ((Q⁻¹ : Sˣ) : S) = (1 + y * x) * ((Q⁻¹ : Sˣ) : S) := by noncomm_ring
    rw [h, ← hQ, Units.mul_inv]

lemma vas12 (x y : S) (P Q : Sˣ) (hP : (P : S) = 1 + x * y) (hQ : (Q : S) = 1 + y * x) :
    el 0 1 (by decide) x * el 1 0 (by decide) y =
      dg3 P Q⁻¹ 1 * el 1 0 (by decide) (Q * y) * el 0 1 (by decide) (x * ((Q⁻¹ : Sˣ) : S)) := by
  obtain ⟨h1, h2⟩ := vas_facts x y P Q hP hQ
  have h4 := (add_comm _ _).trans h2
  have h5 := hP.symm
  have h6 := (add_comm _ _).trans hP.symm
  refine Units.ext ?_
  show (1 + Matrix.single 0 1 x) * (1 + Matrix.single 1 0 y) =
    Matrix.diagonal ![(P : S), ((Q⁻¹ : Sˣ) : S), ((1 : Sˣ) : S)] * (1 + Matrix.single 1 0 ((Q : S) * y)) * (1 + Matrix.single 0 1 (x * ((Q⁻¹ : Sˣ) : S)))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply, mul_assoc, h1, h2, h4, h5, h6]

lemma vas31 (x y : S) (P Q : Sˣ) (hP : (P : S) = 1 + x * y) (hQ : (Q : S) = 1 + y * x) :
    el 2 0 (by decide) x * el 0 2 (by decide) y =
      dg3 Q⁻¹ 1 P * el 0 2 (by decide) (Q * y) * el 2 0 (by decide) (x * ((Q⁻¹ : Sˣ) : S)) := by
  obtain ⟨h1, h2⟩ := vas_facts x y P Q hP hQ
  have h4 := (add_comm _ _).trans h2
  have h5 := hP.symm
  have h6 := (add_comm _ _).trans hP.symm
  refine Units.ext ?_
  show (1 + Matrix.single 2 0 x) * (1 + Matrix.single 0 2 y) =
    Matrix.diagonal ![((Q⁻¹ : Sˣ) : S), ((1 : Sˣ) : S), (P : S)] * (1 + Matrix.single 0 2 ((Q : S) * y)) * (1 + Matrix.single 2 0 (x * ((Q⁻¹ : Sˣ) : S)))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply, mul_assoc, h1, h2, h4, h5, h6]

lemma vas23 (x y : S) (P Q : Sˣ) (hP : (P : S) = 1 + x * y) (hQ : (Q : S) = 1 + y * x) :
    el 1 2 (by decide) x * el 2 1 (by decide) y =
      dg3 1 P Q⁻¹ * el 2 1 (by decide) (Q * y) * el 1 2 (by decide) (x * ((Q⁻¹ : Sˣ) : S)) := by
  obtain ⟨h1, h2⟩ := vas_facts x y P Q hP hQ
  have h4 := (add_comm _ _).trans h2
  have h5 := hP.symm
  have h6 := (add_comm _ _).trans hP.symm
  refine Units.ext ?_
  show (1 + Matrix.single 1 2 x) * (1 + Matrix.single 2 1 y) =
    Matrix.diagonal ![((1 : Sˣ) : S), (P : S), ((Q⁻¹ : Sˣ) : S)] * (1 + Matrix.single 2 1 ((Q : S) * y)) * (1 + Matrix.single 1 2 (x * ((Q⁻¹ : Sˣ) : S)))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply, mul_assoc, h1, h2, h4, h5, h6]

lemma dgu_vas (ε : S →+* ZMod 2) (x y : S) (hx : ε x = 0) (hy : ε y = 0) (P Q : Sˣ)
    (hP : (P : S) = 1 + x * y) (hQ : (Q : S) = 1 + y * x) : dgu (P * Q⁻¹) ∈ Kel ε := by
  have hel : ∀ (i j : Fin 3) (h : i ≠ j) (r : S), ε r = 0 → el i j h r ∈ Kel ε :=
    fun i j h r hr => Subgroup.subset_closure ⟨i, j, h, r, hr, rfl⟩
  have hm : ∀ a b c d e : (M3 S)ˣ, a * b = c * d * e → a ∈ Kel ε → b ∈ Kel ε → d ∈ Kel ε → e ∈ Kel ε → c ∈ Kel ε := by
    intro a b c d e h ha hb hd he
    have : c = a * b * e⁻¹ * d⁻¹ := by rw [h]; group
    rw [this]; exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem he)) (inv_mem hd)
  have l0 : ∀ a b : S, ε b = 0 → ε (a * b) = 0 := fun a b h => by rw [map_mul, h, mul_zero]
  have r0 : ∀ a b : S, ε a = 0 → ε (a * b) = 0 := fun a b h => by rw [map_mul, h, zero_mul]
  have k1 := hm _ _ _ _ _ (vas12 x y P Q hP hQ) (hel _ _ _ _ hx) (hel _ _ _ _ hy) (hel _ _ _ _ (l0 _ _ hy)) (hel _ _ _ _ (r0 _ _ hx))
  have k2 := hm _ _ _ _ _ (vas31 x y P Q hP hQ) (hel _ _ _ _ hx) (hel _ _ _ _ hy) (hel _ _ _ _ (l0 _ _ hy)) (hel _ _ _ _ (r0 _ _ hx))
  have k3 := hm _ _ _ _ _ (vas23 y x Q P hQ hP) (hel _ _ _ _ hy) (hel _ _ _ _ hx) (hel _ _ _ _ (l0 _ _ hx)) (hel _ _ _ _ (r0 _ _ hy))
  have e : dgu (P * Q⁻¹) = dg3 P Q⁻¹ 1 * dg3 Q⁻¹ 1 P * dg3 1 Q P⁻¹ := by
    refine Units.ext ?_
    show Matrix.diagonal ![((P * Q⁻¹ : Sˣ) : S), 1, 1] =
      Matrix.diagonal ![(P : S), ((Q⁻¹ : Sˣ) : S), ((1 : Sˣ) : S)] * Matrix.diagonal ![((Q⁻¹ : Sˣ) : S), ((1 : Sˣ) : S), (P : S)]
        * Matrix.diagonal ![((1 : Sˣ) : S), (Q : S), ((P⁻¹ : Sˣ) : S)]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp
  rw [e]; exact mul_mem (mul_mem k1 k2) k3

end diag

/-- (iv) -/
theorem dgu_phi_mem : dgu ((Du 1 (FreeGroup.of .t))⁻¹ * Units.map ((phR 1 : R 1 →+* R 1) : R 1 →* R 1) (Du 1 (FreeGroup.of .t))) ∈ Kel (eps 1) := by
  have e : (Du 1 (FreeGroup.of .t))⁻¹ * Units.map ((phR 1 : R 1 →+* R 1) : R 1 →* R 1) (Du 1 (FreeGroup.of .t)) =
      Du 1 (FreeGroup.of .p) * (Du 1 (FreeGroup.of .q))⁻¹ := by
    refine Units.ext ?_
    show mk 1 (Dg (FreeGroup.of .t)⁻¹) * phR 1 (mk 1 (Dg (FreeGroup.of .t))) = mk 1 (Dg (FreeGroup.of .p)) * mk 1 (Dg (FreeGroup.of .q)⁻¹)
    rw [phR_D, phiG_of, ← map_mul, ← map_mul, ← Dg_mul, ← Dg_mul]
    show mk 1 (Dg ((FreeGroup.of .t)⁻¹ * (FreeGroup.of .t * FreeGroup.of .p * (FreeGroup.of .q)⁻¹))) = _
    rw [mul_assoc, inv_mul_cancel_left]
  have h0 : ∀ g, eps 1 (mk 1 (Dg g) - 1) = 0 := fun g => by
    rw [map_sub, map_one, eps_mk, aug_D, sub_self]
  rw [e]
  refine dgu_vas (eps 1) (mk 1 (Dg (FreeGroup.of .X)) - 1) (mk 1 (Dg (FreeGroup.of .Y)) - 1) (h0 _) (h0 _) _ _ ?_ ?_
  · rw [← D_p, add_sub_cancel]; rfl
  · rw [← D_q, add_sub_cancel]; rfl

end Tw


section assembly
open SemidirectProduct

/-- quotient `ℤ × ℤ` of a group generated by a normal subgroup and two elements -/
lemma asm_exists_pi {G : Type} [Group G] (K : Subgroup G) [K.Normal] (t f : G)
    (hc : f * t * f⁻¹ * t⁻¹ ∈ K)
    (hg : ∀ H : Subgroup G, K ≤ H → t ∈ H → f ∈ H → H = ⊤)
    (hu : ∀ i j : ℤ, t ^ i * f ^ j ∈ K → i = 0 ∧ j = 0) :
    ∃ π : G →* Multiplicative (ℤ × ℤ), π.ker = K ∧ π t = Multiplicative.ofAdd (1, 0) ∧
      π f = Multiplicative.ofAdd (0, 1) := by
  let q := QuotientGroup.mk' K
  have hcomm : Commute (q f) (q t) := by
    have h1 : q (f * t * f⁻¹ * t⁻¹) = 1 := (QuotientGroup.eq_one_iff _).2 hc
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  let ψ : Multiplicative (ℤ × ℤ) →* G ⧸ K :=
    { toFun := fun x => q t ^ (Multiplicative.toAdd x).1 * q f ^ (Multiplicative.toAdd x).2
      map_one' := by simp
      map_mul' := by
        intro x y
        have h := (hcomm.zpow_zpow (Multiplicative.toAdd x).2 (Multiplicative.toAdd y).1).eq
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        calc _ = q t ^ (Multiplicative.toAdd x).1 * (q t ^ (Multiplicative.toAdd y).1 *
              q f ^ (Multiplicative.toAdd x).2) * q f ^ (Multiplicative.toAdd y).2 := by
              simp only [mul_assoc]
          _ = _ := by rw [← h]; simp only [mul_assoc] }
  have hψt : ψ (Multiplicative.ofAdd (1, 0)) = q t := by
    change q t ^ (1 : ℤ) * q f ^ (0 : ℤ) = q t
    simp
  have hψf : ψ (Multiplicative.ofAdd (0, 1)) = q f := by
    change q t ^ (0 : ℤ) * q f ^ (1 : ℤ) = q f
    simp
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : q (t ^ (Multiplicative.toAdd x).1 * f ^ (Multiplicative.toAdd x).2) = 1 := by
      rw [map_mul, map_zpow, map_zpow]; exact hx
    have h2 := hu _ _ ((QuotientGroup.eq_one_iff _).1 h1)
    exact Multiplicative.toAdd.injective (Prod.ext h2.1 h2.2)
  have hsurj : Function.Surjective ψ := by
    have h1 : ψ.range.comap q = ⊤ := by
      refine hg _ ?_ ⟨_, hψt⟩ ⟨_, hψf⟩
      intro k hk
      have h2 : q k = 1 := (QuotientGroup.eq_one_iff _).2 hk
      rw [Subgroup.mem_comap, h2]
      exact one_mem _
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
    have h2 : x ∈ ψ.range.comap q := by rw [h1]; trivial
    exact h2
  let e := MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  refine ⟨e.symm.toMonoidHom.comp q, ?_, ?_, ?_⟩
  · ext x
    rw [MonoidHom.mem_ker]
    change e.symm (q x) = 1 ↔ _
    rw [MulEquiv.symm_apply_eq, map_one]
    exact QuotientGroup.eq_one_iff x
  · change e.symm (q t) = _
    rw [MulEquiv.symm_apply_eq]; exact hψt.symm
  · change e.symm (q f) = _
    rw [MulEquiv.symm_apply_eq]; exact hψf.symm

section transport
variable {U G H : Type} [Group U] [Group G] [Group H] (i : U →* G) (j : H →* G)
  (hi : Function.Injective i) (hj : Function.Injective j) (KU : Subgroup U) (K : Subgroup H)
  (hK : K.map j = KU.map i)
include hK

lemma asm_tr_map (A : Subgroup H) (hA : A ≤ K) : ((A.map j).comap i).map i = A.map j := by
  apply Subgroup.map_comap_eq_self
  refine (Subgroup.map_mono hA).trans ?_
  rw [hK]
  exact Subgroup.map_le_range i KU

include hi hj

lemma asm_tr_relIndex (A : Subgroup H) (hA : A ≤ K) :
    ((A.map j).comap i).relIndex KU = A.relIndex K := by
  rw [← Subgroup.relIndex_map_map_of_injective _ _ hi, asm_tr_map i j KU K hK A hA, ← hK,
    Subgroup.relIndex_map_map_of_injective _ _ hj]

omit hi in
lemma asm_tr_bot (A : Subgroup H) (hA : A ≤ K) (h : (A.map j).comap i = ⊥) : A = ⊥ := by
  have h1 := asm_tr_map i j KU K hK A hA
  rw [h, Subgroup.map_bot] at h1
  exact (Subgroup.map_eq_bot_iff_of_injective _ hj).1 h1.symm

omit hi hj hK in
lemma asm_tr_norm (N K0 : Subgroup H) (h : ∀ k ∈ K0, ∀ n ∈ N, k * n * k⁻¹ ∈ N) :
    ∀ k ∈ (K0.map j).comap i, ∀ n ∈ (N.map j).comap i, k * n * k⁻¹ ∈ (N.map j).comap i := by
  rintro k ⟨k1, hk1, hk2⟩ n ⟨n1, hn1, hn2⟩
  exact ⟨k1 * n1 * k1⁻¹, h k1 hk1 n1 hn1, by simp only [map_mul, map_inv, hk2, hn2]⟩
end transport

variable {R : Type} [Ring R] (ε : R →+* ZMod 2) (φ : R ≃+* R) (t : Rˣ)

lemma asm_el_mem (i j : Fin 3) (h : i ≠ j) (r : R) (hr : ε r = 0) : el i j h r ∈ Kel ε :=
  Subgroup.subset_closure ⟨i, j, h, r, hr, rfl⟩

lemma asm_Kel_map (e : (M3 R)ˣ →* (M3 R)ˣ)
    (he : ∀ i j h r, ε r = 0 → e (el i j h r) ∈ Kel ε) : ∀ k ∈ Kel ε, e k ∈ Kel ε := by
  have h1 : Kel ε ≤ (Kel ε).comap e := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, j, h, r, hr, rfl⟩
    exact he i j h r hr
  exact h1

lemma asm_dgu_mul (a b : Rˣ) : dgu (a * b) = dgu a * dgu b := by
  apply Units.ext
  change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; fin_cases i <;> simp

lemma asm_dgu_inv (a : Rˣ) : (dgu a)⁻¹ = dgu a⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← asm_dgu_mul, mul_inv_cancel]
  apply Units.ext
  change Matrix.diagonal _ = 1
  rw [← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i <;> simp

lemma asm_dgu_el (a : Rˣ) (i j : Fin 3) (h : i ≠ j) (r : R) :
    dgu a * el i j h r * (dgu a)⁻¹ =
      el i j h (((![a, 1, 1] : Fin 3 → Rˣ) i : R) * r * (((![a, 1, 1] : Fin 3 → Rˣ) j)⁻¹ : Rˣ)) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  have hd : ((dgu a : (M3 R)ˣ) : M3 R) =
      Matrix.diagonal (fun x => ((![a, 1, 1] : Fin 3 → Rˣ) x : R)) := by
    change Matrix.diagonal _ = _
    congr 1; funext x; fin_cases x <;> rfl
  rw [Units.val_mul, Units.val_mul, hd]
  generalize (![a, 1, 1] : Fin 3 → Rˣ) = w
  change _ * (1 + Matrix.single i j r) = (1 + Matrix.single i j _) * _
  ext u v
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.add_apply]
  by_cases h1 : i = u ∧ j = v
  · obtain ⟨rfl, rfl⟩ := h1
    simp [Matrix.one_apply_ne h, mul_assoc]
  · rw [Matrix.single_apply, Matrix.single_apply, if_neg h1, if_neg h1, add_zero]
    by_cases h2 : u = v
    · subst h2; simp
    · simp [Matrix.one_apply_ne h2]

lemma asm_dgu_conj (a : Rˣ) : ∀ k ∈ Kel ε, dgu a * k * (dgu a)⁻¹ ∈ Kel ε := by
  refine asm_Kel_map ε (MulAut.conj (dgu a)).toMonoidHom ?_
  intro i j h r hr
  change dgu a * el i j h r * (dgu a)⁻¹ ∈ _
  rw [asm_dgu_el]
  exact asm_el_mem ε i j h _ (by rw [map_mul, map_mul, hr, mul_zero, zero_mul])

lemma asm_phiGL_val (A : (M3 R)ˣ) : ((phiGL φ A : (M3 R)ˣ) : M3 R) = (A : M3 R).map φ := rfl

lemma asm_phiGL_el (i j : Fin 3) (h : i ≠ j) (r : R) :
    phiGL φ (el i j h r) = el i j h (φ r) := by
  apply Units.ext
  rw [asm_phiGL_val]
  change (1 + Matrix.single i j r : M3 R).map φ = 1 + Matrix.single i j (φ r)
  ext u v
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, map_add, Matrix.single_apply,
    Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma asm_phiGL_dgu (a : Rˣ) :
    phiGL φ (dgu a) = dgu (Units.map ((φ : R →+* R) : R →* R) a) := by
  apply Units.ext
  rw [asm_phiGL_val]
  change (Matrix.diagonal _ : M3 R).map φ = Matrix.diagonal _
  rw [Matrix.diagonal_map (map_zero φ)]
  congr 1; funext i; fin_cases i <;> simp

lemma asm_phi_mem (hφε : ∀ r, ε (φ r) = ε r) : ∀ k ∈ Kel ε, phiGL φ k ∈ Kel ε := by
  refine asm_Kel_map ε (phiGL φ).toMonoidHom ?_
  intro i j h r hr
  change phiGL φ (el i j h r) ∈ _
  rw [asm_phiGL_el]
  exact asm_el_mem ε i j h _ (by rw [hφε, hr])

lemma asm_phi_symm_mem (hφε : ∀ r, ε (φ r) = ε r) : ∀ k ∈ Kel ε, (phiGL φ)⁻¹ k ∈ Kel ε := by
  refine asm_Kel_map ε ((phiGL φ)⁻¹ : MulAut (M3 R)ˣ).toMonoidHom ?_
  intro i j h r hr
  have h1 : (phiGL φ)⁻¹ (el i j h r) = el i j h (φ.symm r) :=
    (phiGL φ).symm_apply_eq.2 (by rw [asm_phiGL_el, φ.apply_symm_apply])
  change (phiGL φ)⁻¹ (el i j h r) ∈ _
  rw [h1]
  exact asm_el_mem ε i j h _ (by rw [← hφε, φ.apply_symm_apply, hr])

lemma asm_Phi_one : Phi φ (Multiplicative.ofAdd 1) = phiGL φ := by
  simp [Phi]

/-- the image of `K` in `GL_3 ⋊ ℤ` -/
abbrev asmKb : Subgroup (GG φ) := (Kel ε).map inl

lemma asm_conj_f (u : (M3 R)ˣ) :
    (inr (Multiplicative.ofAdd 1) : GG φ) * inl u * (inr (Multiplicative.ofAdd 1))⁻¹
      = inl (phiGL φ u) := by
  rw [← asm_Phi_one, inl_aut, map_inv]

lemma asm_conj_f_inv (u : (M3 R)ˣ) :
    (inr (Multiplicative.ofAdd 1) : GG φ)⁻¹ * inl u * inr (Multiplicative.ofAdd 1)
      = inl ((phiGL φ)⁻¹ u) := by
  rw [← asm_Phi_one, inl_aut_inv, map_inv]

lemma asm_mem_normalizer {G : Type} [Group G] (H : Subgroup G) (g : G)
    (h1 : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (h2 : ∀ h ∈ H, g⁻¹ * h * g ∈ H) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨h1 h, fun h3 => ?_⟩
  have := h2 _ h3
  simpa [mul_assoc] using this

lemma asm_le_normalizer (hφε : ∀ r, ε (φ r) = ε r) :
    Gt ε φ t ≤ Subgroup.normalizer (asmKb ε φ : Set (GG φ)) := by
  refine sup_le Subgroup.le_normalizer ((Subgroup.closure_le _).2 ?_)
  rintro _ (rfl | rfl)
  · apply asm_mem_normalizer
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, asm_dgu_conj ε t k hk, by simp only [map_mul, map_inv]⟩
    · rintro _ ⟨k, hk, rfl⟩
      refine ⟨_, asm_dgu_conj ε t⁻¹ k hk, ?_⟩
      rw [← asm_dgu_inv, inv_inv]
      simp only [map_mul, map_inv]
  · apply asm_mem_normalizer
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, asm_phi_mem ε φ hφε k hk, (asm_conj_f φ k).symm⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, asm_phi_symm_mem ε φ hφε k hk, (asm_conj_f_inv φ k).symm⟩

lemma asm_comm_mem (htφ : dgu (t⁻¹ * Units.map ((φ : R →+* R) : R →* R) t) ∈ Kel ε) :
    (inr (Multiplicative.ofAdd 1) : GG φ) * inl (dgu t) * (inr (Multiplicative.ofAdd 1))⁻¹
      * (inl (dgu t))⁻¹ ∈ asmKb ε φ := by
  rw [asm_conj_f, asm_phiGL_dgu]
  refine ⟨_, asm_dgu_conj ε t _ htφ, ?_⟩
  rw [← asm_dgu_mul, mul_inv_cancel_left, map_mul, map_inv]

lemma asm_unique (key : Key ε φ t) (i j : ℤ)
    (h : (inl (dgu t) : GG φ) ^ i * inr (Multiplicative.ofAdd 1) ^ j ∈ asmKb ε φ) :
    i = 0 ∧ j = 0 := by
  obtain ⟨k, hk, hk2⟩ := h
  have hj : j = 0 := by
    have h1 := congrArg rightHom hk2
    simp only [map_mul, map_zpow, rightHom_inl, rightHom_inr, one_zpow, one_mul] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simpa using h2.symm
  refine ⟨?_, hj⟩
  subst hj
  by_contra hi
  rw [zpow_zero, mul_one, ← map_zpow] at hk2
  have h1 : k = dgu t ^ i := inl_injective hk2
  have h2 : k⁻¹ * dgu t ^ i = 1 := by rw [← h1, inv_mul_cancel]
  refine key k⁻¹ (inv_mem hk) i 1 hi one_pos 1 ?_
  rw [h2]
  simp

lemma asm_Phi_val (n : ℕ) (A : (M3 R)ˣ) :
    ((Phi φ (Multiplicative.ofAdd (n : ℤ)) A : (M3 R)ˣ) : M3 R) = (A : M3 R).map (φ^[n]) := by
  have h0 : Phi φ (Multiplicative.ofAdd (n : ℤ)) = phiGL φ ^ n := by simp [Phi]
  rw [h0]
  induction n with
  | zero => ext u v; simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, asm_phiGL_val, ih (by simp [Phi])]
    ext u v
    simp only [Matrix.map_apply, Function.iterate_succ', Function.comp_apply]

lemma asm_ns_pos (key : Key ε φ t) (k : (M3 R)ˣ) (hk : k ∈ Kel ε) (i : ℤ) (hi : i ≠ 0)
    (b : GG φ) (n : ℕ) (hn : 0 < n) (hb : b.right = Multiplicative.ofAdd (n : ℤ))
    (h : Commute (inl (k * dgu t ^ i) : GG φ) b) : False := by
  have h1 := congrArg SemidirectProduct.left h.eq
  rw [mul_left, mul_left, left_inl, right_inl, map_one, MulAut.one_apply, hb] at h1
  have h2 : ((k * dgu t ^ i : (M3 R)ˣ) : M3 R) * (b.left : M3 R) = (b.left : M3 R) *
      ((Phi φ (Multiplicative.ofAdd (n : ℤ)) (k * dgu t ^ i) : (M3 R)ˣ) : M3 R) :=
    congrArg Units.val h1
  rw [asm_Phi_val] at h2
  exact key k hk i n hi hn b.left h2.symm

lemma asm_ns (key : Key ε φ t) (k : (M3 R)ˣ) (hk : k ∈ Kel ε) (i : ℤ) (hi : i ≠ 0)
    (b : GG φ) (hb : Multiplicative.toAdd b.right ≠ 0)
    (h : Commute (inl (k * dgu t ^ i) : GG φ) b) : False := by
  rcases lt_or_gt_of_ne hb with h1 | h1
  · refine asm_ns_pos ε φ t key k hk i hi b⁻¹ (-Multiplicative.toAdd b.right).toNat (by omega) ?_
      h.inv_right
    rw [Int.toNat_of_nonneg (by omega), inv_right]
    rfl
  · refine asm_ns_pos ε φ t key k hk i hi b (Multiplicative.toAdd b.right).toNat (by omega) ?_ h
    rw [Int.toNat_of_nonneg (by omega)]
    rfl

lemma asm_centraliser [Infinite R] (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (hL : ∀ F : Finset R, Nonempty (Level R ε F)) (K0 : Subgroup (M3 R)ˣ)
    (hK : K0.relIndex (Kel ε) ≠ 0) (g : (M3 R)ˣ) (hg : ∀ k ∈ K0, k * g = g * k) : g = 1 := by
  by_contra hne
  obtain ⟨c, -, hc⟩ := normalised_contains ε h2 hgen hL (Subgroup.zpowers g) K0
    (by rwa [Ne, Subgroup.zpowers_eq_bot]) hK (by
      rintro k hk _ ⟨m, rfl⟩
      have h1 : Commute k g := hg k hk
      have h3 : k * g ^ m * k⁻¹ = g ^ m := by rw [(h1.zpow_right m).eq, mul_inv_cancel_right]
      change k * g ^ m * k⁻¹ ∈ _
      rw [h3]
      exact ⟨m, rfl⟩)
  obtain ⟨r, hr, hr0⟩ := Jp_ne_bot ε h2 hgen c
  refine hr0 (right_faithful ε h2 hgen hL c r fun s hs => ?_)
  obtain ⟨a, ha⟩ := hc 0 1 (by decide) r hr
  obtain ⟨b, hb⟩ := hc 1 2 (by decide) s hs
  have h3 : ⁅el 0 1 (by decide) r, el 1 2 (by decide) s⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_commute, ← ha, ← hb]
    exact (Commute.refl g).zpow_zpow a b
  rw [el_comm 0 1 2 (by decide) (by decide) (by decide)] at h3
  refine el_injective 0 2 (by decide) (h3.trans ?_)
  apply Units.ext
  change (1 : M3 R) = 1 + Matrix.single 0 2 0
  simp

lemma asm_fg (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R)) :
    Group.FG (Gt ε φ t) := by
  rw [Group.fg_iff_subgroup_fg]
  have h1 : (Kel ε).FG := (Group.fg_iff_subgroup_fg _).1 (Kel_fg ε h2 hgen)
  obtain ⟨S, hS, hf⟩ := (Subgroup.fg_iff _).1 h1
  have h3 : ((Kel ε).map (inl : (M3 R)ˣ →* GG φ)).FG :=
    (Subgroup.fg_iff _).2 ⟨inl '' S, by rw [← MonoidHom.map_closure, hS], hf.image _⟩
  refine h3.sup ?_
  exact (Subgroup.fg_iff _).2 ⟨_, rfl, Set.toFinite _⟩

theorem not_main_of_ring {R : Type} [Ring R] [Infinite R] (ε : R →+* ZMod 2) (h2 : (2 : R) = 0)
    (hgen : ∃ V : Finset R, ∀ r, ε r = 0 → r ∈ NonUnitalSubring.closure (V : Set R))
    (hL : ∀ F : Finset R, Nonempty (Level R ε F))
    (φ : R ≃+* R) (hφε : ∀ r, ε (φ r) = ε r) (t : Rˣ) (hεt : ε t = 1)
    (htφ : dgu (t⁻¹ * Units.map ((φ : R →+* R) : R →* R) t) ∈ Kel ε)
    (key : Key ε φ t)
    (hres : (⨅ n : ℕ, (⊤ : Subgroup (Gt ε φ t)).lowerCentralSeries n) = ⊥ ∧
      Group.ResiduallyFinite (Gt ε φ t)) :
    ¬ (type_of% @OMA.S_mo_509693.main.{u}) := by
  have hrf := hres.2
  have hfg := asm_fg ε φ t h2 hgen
  have hle : asmKb ε φ ≤ Gt ε φ t := le_sup_left
  have hTm : (inl (dgu t) : GG φ) ∈ Gt ε φ t :=
    (le_sup_right : _ ≤ Gt ε φ t) (Subgroup.subset_closure (Or.inl rfl))
  have hfm : (inr (Multiplicative.ofAdd 1) : GG φ) ∈ Gt ε φ t :=
    (le_sup_right : _ ≤ Gt ε φ t) (Subgroup.subset_closure (Or.inr rfl))
  have hn : ((asmKb ε φ).subgroupOf (Gt ε φ t)).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer (asm_le_normalizer ε φ t hφε)
  let T : Gt ε φ t := ⟨_, hTm⟩
  let f : Gt ε φ t := ⟨_, hfm⟩
  have hKm : ((asmKb ε φ).subgroupOf (Gt ε φ t)).map (Gt ε φ t).subtype
      = (Kel ε).map (inl : (M3 R)ˣ →* GG φ) := by
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hle]
  have hi : Function.Injective (inl : (M3 R)ˣ →* GG φ) := inl_injective
  have hj : Function.Injective (Gt ε φ t).subtype := Subtype.val_injective
  obtain ⟨π, hker, hπt, hπf⟩ := asm_exists_pi ((asmKb ε φ).subgroupOf (Gt ε φ t)) T f
    (by
      rw [Subgroup.mem_subgroupOf]
      exact asm_comm_mem ε φ t htφ)
    (by
      intro H hH hT hf
      have h1 : Gt ε φ t ≤ H.map (Gt ε φ t).subtype := by
        refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
        · rw [← hKm]; exact Subgroup.map_mono hH
        · rintro _ (rfl | rfl)
          · exact ⟨T, hT, rfl⟩
          · exact ⟨f, hf, rfl⟩
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, hy, hyx⟩ := h1 x.2
      rwa [← hj hyx])
    (by
      intro i j h
      rw [Subgroup.mem_subgroupOf] at h
      exact asm_unique ε φ t key i j h)
  let e : Kel ε ≃* (asmKb ε φ).subgroupOf (Gt ε φ t) :=
    ((Kel ε).equivMapOfInjective inl hi).trans (Subgroup.subgroupOfEquivOfLe hle).symm
  have hKi := Kel_infinite ε h2 hgen
  have hdec : ∀ g : Gt ε φ t, ∃ k ∈ Kel ε, (g : GG φ) = inl k *
      (inl (dgu t) ^ (Multiplicative.toAdd (π g)).1 *
        inr (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd (π g)).2) := by
    intro g
    have h1 : g * (T ^ (Multiplicative.toAdd (π g)).1 * f ^ (Multiplicative.toAdd (π g)).2)⁻¹
        ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_zpow, map_zpow, hπt, hπf,
        mul_inv_eq_one]
      apply Multiplicative.toAdd.injective
      ext <;> simp
    rw [hker, Subgroup.mem_subgroupOf] at h1
    obtain ⟨k, hk, hk2⟩ := h1
    refine ⟨k, hk, ?_⟩
    rw [hk2]
    exact (inv_mul_cancel_right _ _).symm
  refine not_main_of_group_lift' hres.1 ((asmKb ε φ).subgroupOf (Gt ε φ t)) T f π hker hπt hπf
    (Infinite.of_injective e e.injective) (hasFiniteIndex_equiv e (Kel_lcs ε h2 hgen)) ?_ ?_ ?_
  · intro K0 hK0 hrel g hg hcomm
    rw [Subgroup.mem_subgroupOf] at hg
    obtain ⟨k, hk, hkg⟩ := hg
    have h1 := asm_centraliser ε h2 hgen hL ((K0.map (Gt ε φ t).subtype).comap inl)
      (by rwa [asm_tr_relIndex inl _ hi hj (Kel ε) _ hKm K0 hK0]) k (by
        rintro x ⟨y, hy, hyx⟩
        apply hi
        rw [map_mul, map_mul, hkg, ← hyx]
        exact congrArg Subtype.val (hcomm y hy))
    apply hj
    change (g : GG φ) = 1
    rw [← hkg, h1, map_one]
  · intro N K0 hN hNb hK0 hrel hnorm
    have h1 := normalised_finite_index ε h2 hgen hL
      ((N.map (Gt ε φ t).subtype).comap inl) ((K0.map (Gt ε φ t).subtype).comap inl)
      (fun h => hNb (asm_tr_bot inl _ hj (Kel ε) _ hKm N hN h))
      (by rwa [asm_tr_relIndex inl _ hi hj (Kel ε) _ hKm K0 hK0])
      (asm_tr_norm inl _ N K0 hnorm)
    rwa [Subgroup.inf_relIndex_right, asm_tr_relIndex inl _ hi hj (Kel ε) _ hKm N hN] at h1
  · intro a b hab ha2 ha1 hb2
    obtain ⟨k, hk, hka⟩ := hdec a
    obtain ⟨k', -, hkb⟩ := hdec b
    refine asm_ns ε φ t key k hk _ ha1 (b : GG φ) ?_ ?_
    · have h1 : (b : GG φ).right = rightHom (b : GG φ) := rfl
      rw [h1, hkb]
      simp only [map_mul, map_zpow, rightHom_inl, rightHom_inr, one_zpow, one_mul]
      simpa using hb2
    · have h1 : (inl (k * dgu t ^ (Multiplicative.toAdd (π a)).1) : GG φ) = a := by
        rw [hka, ha2, zpow_zero, mul_one, map_mul, map_zpow]
      rw [h1]
      exact congrArg Subtype.val hab
end assembly


end MO

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509693.main) :=
  haveI := MO.Tw.R_infinite 1
  have h2 : (2 : MO.Tw.R 1) = 0 := by rw [← one_add_one_eq_two]; exact MO.Tw.two_R 1 1
  have hεt := MO.Tw.eps_Du 1 (FreeGroup.of MO.Tw.Lt.t)
  have hkey : MO.Key (MO.Tw.eps 1) (MO.Tw.phR 1) (MO.Tw.Du 1 (FreeGroup.of MO.Tw.Lt.t)) := by
    first | exact MO.Tw.key 1 | exact MO.Tw.key
  MO.not_main_of_ring (R := MO.Tw.R 1) (MO.Tw.eps 1) h2 (MO.Tw.fin_gen 1) (MO.Tw.level_R 1)
    (MO.Tw.phR 1) (MO.Tw.eps_phR 1) (MO.Tw.Du 1 (FreeGroup.of MO.Tw.Lt.t)) hεt
    (by first | exact MO.Tw.dgu_phi_mem 1 | exact MO.Tw.dgu_phi_mem) hkey
    (MO.Gt_res (MO.Tw.eps 1) h2 (MO.Tw.fin_gen 1) (MO.Tw.level_R 1) (MO.Tw.phR 1)
      (MO.Tw.eps_phR 1) (by first | exact MO.Tw.phR_J2 1 | exact MO.Tw.phR_J2)
      (MO.Tw.Du 1 (FreeGroup.of MO.Tw.Lt.t)) hεt hkey)
