import OMAReductions.R_cyclotomic_numerical_semigroups_complete_intersections_R1
import Mathlib

-- Proof of cyclotomic-numerical-semigroups-complete-intersections.R1.H2
-- Credit: @zebramaster

/-!
# Delorme Gluing Sufficiency for Complete Intersection Numerical Semigroups

We prove `OMA.R_cyclotomic_numerical_semigroups_complete_intersections_R1.H2`:
if `S = d₁ S₁ + d₂ S₂` is a gluing of two complete-intersection numerical semigroups `S₁, S₂`
(with `d₁, d₂ > 0`, `Nat.Coprime d₁ d₂`, `d₁ ∈ S₂ \ minGens S₂`, `d₂ ∈ S₁ \ minGens S₁`),
then `S` is a complete intersection.

Proof outline:
1. For any numerical semigroup `T`, `minGens T` is finite, nonempty, and generates `T` under `phi T`.
2. For a gluing `S = d₁ S₁ + d₂ S₂`, `minGens S` is the disjoint union of `d₁ • minGens S₁` and
   `d₂ • minGens S₂`, so `embeddingDim S = embeddingDim S₁ + embeddingDim S₂` and
   `embeddingDim S - 1 = (embeddingDim S₁ - 1) + (embeddingDim S₂ - 1) + 1`.
3. Lifting the `e(S₁) - 1` generating relations of `ker (phi S₁)` and the `e(S₂) - 1` generating
   relations of `ker (phi S₂)` into `minGens S →₀ ℕ`, together with a single gluing relation
   `(ι₁ u₀, ι₂ v₀)` where `phi S₁ u₀ = d₂` and `phi S₂ v₀ = d₁`, generates `AddCon.ker (phi S)`.
-/

namespace OMA.P_cyclotomic_numerical_semigroups_complete_intersections_R1_H2

open OMA.S_cyclotomic_numerical_semigroups_complete_intersections
open scoped Classical

/- Section 1: Basic properties of minimal generators of a numerical semigroup -/

private lemma exists_pos_mem_of_isNumerical {T : AddSubmonoid ℕ} (hT : IsNumericalSemigroup T) :
    ∃ m : ℕ, 0 < m ∧ m ∈ T := by
  let F : Finset ℕ := hT.toFinset
  let M : ℕ := F.sup id + 1
  have hMnot : M ∉ F := by
    intro hmem
    have hle : id M ≤ F.sup id := Finset.le_sup (f := id) hmem
    dsimp only [id, M] at hle
    omega
  have hMT : M ∈ T := by
    by_contra hnot
    exact hMnot (hT.mem_toFinset.mpr hnot)
  exact ⟨M, by dsimp only [M]; omega, hMT⟩

private lemma minGens_nonempty {T : AddSubmonoid ℕ} (hT : IsNumericalSemigroup T) :
    (minGens T).Nonempty := by
  have hex : ∃ m : ℕ, 0 < m ∧ m ∈ T := exists_pos_mem_of_isNumerical hT
  let m : ℕ := Nat.find hex
  have hm : 0 < m ∧ m ∈ T := Nat.find_spec hex
  refine ⟨m, hm.1, hm.2, ?_⟩
  rintro ⟨a, b, ha, hb, haT, _, hab⟩
  have hlt : a < m := by omega
  exact Nat.find_min hex hlt ⟨ha, haT⟩

private lemma minGens_finite {T : AddSubmonoid ℕ} (hT : IsNumericalSemigroup T) :
    (minGens T).Finite := by
  obtain ⟨m, hmpos, hmT⟩ := exists_pos_mem_of_isNumerical hT
  have hinj : Set.InjOn (fun x : ℕ => (⟨x % m, Nat.mod_lt x hmpos⟩ : Fin m)) (minGens T) := by
    intro x hx y hy hmod
    have hmod_eq : x % m = y % m := congrArg Fin.val hmod
    by_contra hne
    have haux : ∀ u v : ℕ, u ∈ minGens T → v ∈ minGens T → u % m = v % m → u < v → False := by
      intro u v hu hv huv hlt
      have hdvd : m ∣ (v - u) := by
        have hdv := Nat.div_add_mod v m
        have hdu := Nat.div_add_mod u m
        have hle_div : u / m ≤ v / m := Nat.div_le_div_right (le_of_lt hlt)
        refine ⟨v / m - u / m, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      obtain ⟨q, hq⟩ := hdvd
      have hqpos : 0 < q := by
        by_contra hq0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq
        omega
      have hqm_mem : m * q ∈ T := by
        simpa [smul_eq_mul, mul_comm] using T.nsmul_mem hmT q
      exact hv.2.2 ⟨u, m * q, hu.1, by nlinarith, hu.2.1, hqm_mem, by omega⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux x y hx hy hmod_eq hlt
    · exact haux y x hy hx hmod_eq.symm hgt
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

private lemma one_le_embeddingDim {T : AddSubmonoid ℕ} (hT : IsNumericalSemigroup T) :
    1 ≤ embeddingDim T := by
  unfold embeddingDim
  have hpos : 0 < (minGens T).ncard := (Set.ncard_pos (minGens_finite hT)).mpr (minGens_nonempty hT)
  omega

private lemma exists_phi_eq {T : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ T) :
    ∃ c : minGens T →₀ ℕ, phi T c = x := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, map_zero (phi T)⟩
    · have hnpos : 0 < n := by omega
      by_cases hmg : n ∈ minGens T
      · refine ⟨Finsupp.single ⟨n, hmg⟩ 1, ?_⟩
        unfold phi
        simp
      · have hsplit : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ T ∧ b ∈ T ∧ n = a + b := by
          by_contra hnot
          exact hmg ⟨hnpos, hx, hnot⟩
        rcases hsplit with ⟨a, b, ha, hb, haT, hbT, hab⟩
        obtain ⟨ca, hca⟩ := ih a (by omega) haT
        obtain ⟨cb, hcb⟩ := ih b (by omega) hbT
        refine ⟨ca + cb, ?_⟩
        rw [map_add, hca, hcb, hab]

/- Section 2: Minimal generators of a gluing -/

private lemma not_dvd_minGen {T : AddSubmonoid ℕ} {d m : ℕ}
    (hdT : d ∈ T) (hdnot : d ∉ minGens T) (hm : m ∈ minGens T) : ¬ (d ∣ m) := by
  rintro ⟨k, hk⟩
  have hnpos : 0 < m := hm.1
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hdpos : 0 < d := by
    by_contra hd0
    have : d = 0 := by omega
    rw [this, zero_mul] at hk
    omega
  by_cases hk1 : k = 1
  · subst hk1
    rw [mul_one] at hk
    exact hdnot (hk ▸ hm)
  · have hkm1 : 0 < k - 1 := by omega
    have hmem2 : (k - 1) * d ∈ T := by
      simpa [smul_eq_mul] using T.nsmul_mem hdT (k - 1)
    have hsum : m = d + (k - 1) * d := by
      rw [hk]
      have : k = 1 + (k - 1) := by omega
      calc d * k = d * (1 + (k - 1)) := by rw [← this]
        _ = d + (k - 1) * d := by ring
    exact hm.2.2 ⟨d, (k - 1) * d, hdpos, Nat.mul_pos hkm1 hdpos, hdT, hmem2, hsum⟩

private lemma mul_left_mem_minGens_gluing {S S₁ S₂ : AddSubmonoid ℕ} {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hcop : Nat.Coprime d₁ d₂)
    (hd₂S₁ : d₂ ∈ S₁) (hd₂mg : d₂ ∉ minGens S₁)
    (hmem : ∀ x : ℕ, x ∈ S ↔ ∃ a ∈ S₁, ∃ b ∈ S₂, x = d₁ * a + d₂ * b)
    {m : ℕ} (hm : m ∈ minGens S₁) : d₁ * m ∈ minGens S := by
  have hmS : d₁ * m ∈ S := (hmem _).mpr ⟨m, hm.2.1, 0, S₂.zero_mem, by ring⟩
  refine ⟨Nat.mul_pos hd₁ hm.1, hmS, ?_⟩
  rintro ⟨u, v, hu, hv, huS, hvS, huv⟩
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := (hmem u).mp huS
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := (hmem v).mp hvS
  have heq : d₁ * m = d₁ * (a₁ + a₂) + d₂ * (b₁ + b₂) := by
    calc d₁ * m = (d₁ * a₁ + d₂ * b₁) + (d₁ * a₂ + d₂ * b₂) := huv
      _ = d₁ * (a₁ + a₂) + d₂ * (b₁ + b₂) := by ring
  have hdvd1 : d₁ ∣ d₂ * (b₁ + b₂) := by
    have hle : a₁ + a₂ ≤ m := by nlinarith
    refine ⟨m - (a₁ + a₂), ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdvd : d₁ ∣ (b₁ + b₂) := hcop.dvd_of_dvd_mul_left hdvd1
  obtain ⟨q, hq⟩ := hdvd
  have hm_eq : m = (a₁ + a₂) + d₂ * q := by
    have hmul : d₁ * m = d₁ * ((a₁ + a₂) + d₂ * q) := by
      calc d₁ * m = d₁ * (a₁ + a₂) + d₂ * (b₁ + b₂) := heq
        _ = d₁ * (a₁ + a₂) + d₂ * (d₁ * q) := by rw [hq]
        _ = d₁ * ((a₁ + a₂) + d₂ * q) := by ring
    exact Nat.eq_of_mul_eq_mul_left hd₁ hmul
  by_cases hq0 : q = 0
  · subst hq0
    rw [mul_zero] at hq
    have hb10 : b₁ = 0 := by omega
    have hb20 : b₂ = 0 := by omega
    rw [hb10, mul_zero, add_zero] at hu
    rw [hb20, mul_zero, add_zero] at hv
    have ha1pos : 0 < a₁ := by
      by_contra h
      have ha10 : a₁ = 0 := by omega
      subst ha10
      simp at hu
    have ha2pos : 0 < a₂ := by
      by_contra h
      have ha20 : a₂ = 0 := by omega
      subst ha20
      simp at hv
    rw [mul_zero, add_zero] at hm_eq
    exact hm.2.2 ⟨a₁, a₂, ha1pos, ha2pos, ha₁, ha₂, hm_eq⟩
  · have hqpos : 0 < q := by omega
    by_cases ha0 : a₁ + a₂ = 0
    · rw [ha0, zero_add] at hm_eq
      exact not_dvd_minGen hd₂S₁ hd₂mg hm ⟨q, hm_eq⟩
    · have hapos : 0 < a₁ + a₂ := by omega
      have hdq_mem : d₂ * q ∈ S₁ := by
        simpa [smul_eq_mul, mul_comm] using S₁.nsmul_mem hd₂S₁ q
      exact hm.2.2 ⟨a₁ + a₂, d₂ * q, hapos, Nat.mul_pos hd₂ hqpos,
        S₁.add_mem ha₁ ha₂, hdq_mem, hm_eq⟩

private lemma minGens_gluing_eq {S S₁ S₂ : AddSubmonoid ℕ} {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hcop : Nat.Coprime d₁ d₂)
    (hd₁S₂ : d₁ ∈ S₂) (hd₁mg : d₁ ∉ minGens S₂)
    (hd₂S₁ : d₂ ∈ S₁) (hd₂mg : d₂ ∉ minGens S₁)
    (hmem : ∀ x : ℕ, x ∈ S ↔ ∃ a ∈ S₁, ∃ b ∈ S₂, x = d₁ * a + d₂ * b) :
    minGens S = ((fun m => d₁ * m) '' minGens S₁) ∪ ((fun m => d₂ * m) '' minGens S₂) := by
  have hmem_symm : ∀ x : ℕ, x ∈ S ↔ ∃ b ∈ S₂, ∃ a ∈ S₁, x = d₂ * b + d₁ * a := by
    intro x
    rw [hmem]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, add_comm _ _⟩
    · rintro ⟨b, hb, a, ha, rfl⟩; exact ⟨a, ha, b, hb, add_comm _ _⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a, haS₁, b, hbS₂, rfl⟩ := (hmem x).mp hx.2.1
    by_cases ha0 : a = 0
    · subst ha0
      rw [mul_zero, zero_add] at hx ⊢
      right
      refine ⟨b, ?_, rfl⟩
      have hbpos : 0 < b := by
        by_contra hb0
        have : b = 0 := by omega
        rw [this, mul_zero] at hx
        exact Nat.lt_irrefl 0 hx.1
      refine ⟨hbpos, hbS₂, ?_⟩
      rintro ⟨b₁, b₂, hb₁, hb₂, hb₁S₂, hb₂S₂, rfl⟩
      exact hx.2.2 ⟨d₂ * b₁, d₂ * b₂, Nat.mul_pos hd₂ hb₁, Nat.mul_pos hd₂ hb₂,
        (hmem _).mpr ⟨0, S₁.zero_mem, b₁, hb₁S₂, by ring⟩,
        (hmem _).mpr ⟨0, S₁.zero_mem, b₂, hb₂S₂, by ring⟩, by ring⟩
    · by_cases hb0 : b = 0
      · subst hb0
        rw [mul_zero, add_zero] at hx ⊢
        left
        refine ⟨a, ?_, rfl⟩
        have hapos : 0 < a := by omega
        refine ⟨hapos, haS₁, ?_⟩
        rintro ⟨a₁, a₂, ha₁, ha₂, ha₁S₁, ha₂S₁, rfl⟩
        exact hx.2.2 ⟨d₁ * a₁, d₁ * a₂, Nat.mul_pos hd₁ ha₁, Nat.mul_pos hd₁ ha₂,
          (hmem _).mpr ⟨a₁, ha₁S₁, 0, S₂.zero_mem, by ring⟩,
          (hmem _).mpr ⟨a₂, ha₂S₁, 0, S₂.zero_mem, by ring⟩, by ring⟩
      · exfalso
        exact hx.2.2 ⟨d₁ * a, d₂ * b, Nat.mul_pos hd₁ (by omega), Nat.mul_pos hd₂ (by omega),
          (hmem _).mpr ⟨a, haS₁, 0, S₂.zero_mem, by ring⟩,
          (hmem _).mpr ⟨0, S₁.zero_mem, b, hbS₂, by ring⟩, rfl⟩
  · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact mul_left_mem_minGens_gluing hd₁ hd₂ hcop hd₂S₁ hd₂mg hmem hm
    · exact mul_left_mem_minGens_gluing hd₂ hd₁ hcop.symm hd₁S₂ hd₁mg hmem_symm hm

private lemma minGens_gluing_disjoint {S₁ S₂ : AddSubmonoid ℕ} {d₁ d₂ : ℕ}
    (hcop : Nat.Coprime d₁ d₂) (hd₂S₁ : d₂ ∈ S₁) (hd₂mg : d₂ ∉ minGens S₁) :
    Disjoint ((fun m => d₁ * m) '' minGens S₁) ((fun m => d₂ * m) '' minGens S₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨m₁, hm₁, rfl⟩ ⟨m₂, _, hEq⟩
  have hdvd : d₂ ∣ d₁ * m₁ := ⟨m₂, hEq.symm⟩
  have hdvd1 : d₂ ∣ m₁ := hcop.symm.dvd_of_dvd_mul_left hdvd
  exact not_dvd_minGen hd₂S₁ hd₂mg hm₁ hdvd1

/- Section 3: Congruence helper for scalar multiplication -/

private lemma addConGen_le_of {M : Type*} [Add M] {r : M → M → Prop} {c : AddCon M}
    (h : ∀ x y, r x y → c x y) : addConGen r ≤ c := by
  intro x y hxy
  induction hxy with
  | of a b hab => exact h a b hab
  | refl a => exact c.refl a
  | symm _ ih => exact c.symm ih
  | trans _ _ ih1 ih2 => exact c.trans ih1 ih2
  | add _ _ ih1 ih2 => exact c.add ih1 ih2

private lemma addCon_nsmul {M : Type*} [AddCommMonoid M] (C : AddCon M) (k : ℕ) {x y : M}
    (h : C x y) : C (k • x) (k • y) := by
  induction k with
  | zero =>
    simpa using C.refl 0
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    exact C.add ih h

/- Section 4: Main theorem (Delorme gluing sufficiency) -/

private theorem gluing_isCompleteIntersection
    (S S₁ S₂ : AddSubmonoid ℕ)
    (_hS : IsNumericalSemigroup S) (hS₁ : IsNumericalSemigroup S₁) (hS₂ : IsNumericalSemigroup S₂)
    (d₁ d₂ : ℕ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hcop : Nat.Coprime d₁ d₂)
    (hd₁S₂ : d₁ ∈ S₂) (hd₁mg : d₁ ∉ minGens S₂)
    (hd₂S₁ : d₂ ∈ S₁) (hd₂mg : d₂ ∉ minGens S₁)
    (hmem : ∀ x : ℕ, x ∈ S ↔ ∃ a ∈ S₁, ∃ b ∈ S₂, x = d₁ * a + d₂ * b)
    (hci₁ : IsCompleteIntersection S₁) (hci₂ : IsCompleteIntersection S₂) :
    IsCompleteIntersection S := by
  have hmg_eq := minGens_gluing_eq hd₁ hd₂ hcop hd₁S₂ hd₁mg hd₂S₁ hd₂mg hmem
  have hmg_disj := minGens_gluing_disjoint (S₁ := S₁) (S₂ := S₂) hcop hd₂S₁ hd₂mg
  have hfin₁ : (minGens S₁).Finite := minGens_finite hS₁
  have hfin₂ : (minGens S₂).Finite := minGens_finite hS₂
  have hfin_im₁ : ((fun m => d₁ * m) '' minGens S₁).Finite := hfin₁.image _
  have hfin_im₂ : ((fun m => d₂ * m) '' minGens S₂).Finite := hfin₂.image _
  have hinj₁ : Function.Injective (fun m : ℕ => d₁ * m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hd₁ h
  have hinj₂ : Function.Injective (fun m : ℕ => d₂ * m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hd₂ h
  have hdim_eq : embeddingDim S = embeddingDim S₁ + embeddingDim S₂ := by
    unfold embeddingDim
    rw [hmg_eq, Set.ncard_union_eq hmg_disj hfin_im₁ hfin_im₂,
      Set.ncard_image_of_injective _ hinj₁, Set.ncard_image_of_injective _ hinj₂]
  have he₁_ge : 1 ≤ embeddingDim S₁ := one_le_embeddingDim hS₁
  have he₂_ge : 1 ≤ embeddingDim S₂ := one_le_embeddingDim hS₂
  have hdim_sub : embeddingDim S - 1 = (embeddingDim S₁ - 1) + (embeddingDim S₂ - 1) + 1 := by
    omega
  -- Embeddings of minimal generators and finitely supported coordinate monoids
  let inlMap : minGens S₁ → minGens S := fun m =>
    ⟨d₁ * m.1, hmg_eq.symm ▸ Or.inl ⟨m.1, m.2, rfl⟩⟩
  let inrMap : minGens S₂ → minGens S := fun m =>
    ⟨d₂ * m.1, hmg_eq.symm ▸ Or.inr ⟨m.1, m.2, rfl⟩⟩
  let ι₁ : (minGens S₁ →₀ ℕ) →+ (minGens S →₀ ℕ) := Finsupp.mapDomain.addMonoidHom inlMap
  let ι₂ : (minGens S₂ →₀ ℕ) →+ (minGens S →₀ ℕ) := Finsupp.mapDomain.addMonoidHom inrMap
  have hphi_ι₁ : ∀ a : minGens S₁ →₀ ℕ, phi S (ι₁ a) = d₁ * phi S₁ a := by
    intro a
    induction a using Finsupp.induction with
    | zero => simp
    | single_add m k f _ _ ih =>
      rw [map_add, map_add, map_add, mul_add, ih]
      have hsingle : phi S (ι₁ (Finsupp.single m k)) = d₁ * phi S₁ (Finsupp.single m k) := by
        dsimp only [ι₁, inlMap]
        rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
        unfold phi
        simp only [Finsupp.linearCombination_single, smul_eq_mul]
        ring
      rw [hsingle]
  have hphi_ι₂ : ∀ b : minGens S₂ →₀ ℕ, phi S (ι₂ b) = d₂ * phi S₂ b := by
    intro b
    induction b using Finsupp.induction with
    | zero => simp
    | single_add m k f _ _ ih =>
      rw [map_add, map_add, map_add, mul_add, ih]
      have hsingle : phi S (ι₂ (Finsupp.single m k)) = d₂ * phi S₂ (Finsupp.single m k) := by
        dsimp only [ι₂, inrMap]
        rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
        unfold phi
        simp only [Finsupp.linearCombination_single, smul_eq_mul]
        ring
      rw [hsingle]
  have hdecomp : ∀ c : minGens S →₀ ℕ,
      ∃ (a : minGens S₁ →₀ ℕ) (b : minGens S₂ →₀ ℕ), c = ι₁ a + ι₂ b := by
    intro c
    induction c using Finsupp.induction with
    | zero =>
      exact ⟨0, 0, by simp⟩
    | single_add x k f _ _ ih =>
      obtain ⟨af, bf, hfeq⟩ := ih
      have hx : x.1 ∈ ((fun m => d₁ * m) '' minGens S₁) ∪ ((fun m => d₂ * m) '' minGens S₂) :=
        hmg_eq ▸ x.2
      rcases hx with ⟨m₁, hm₁, hm₁eq⟩ | ⟨m₂, hm₂, hm₂eq⟩
      · have hx_eq : inlMap ⟨m₁, hm₁⟩ = x := Subtype.ext hm₁eq
        refine ⟨Finsupp.single ⟨m₁, hm₁⟩ k + af, bf, ?_⟩
        rw [map_add, add_assoc, ← hfeq]
        dsimp only [ι₁]
        rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hx_eq]
      · have hx_eq : inrMap ⟨m₂, hm₂⟩ = x := Subtype.ext hm₂eq
        refine ⟨af, Finsupp.single ⟨m₂, hm₂⟩ k + bf, ?_⟩
        rw [map_add, add_left_comm, ← hfeq]
        dsimp only [ι₂]
        rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hx_eq]
  -- Unpack generating relations for S₁ and S₂, plus one gluing relation
  obtain ⟨ρ₁, hρ₁⟩ := hci₁
  obtain ⟨ρ₂, hρ₂⟩ := hci₂
  obtain ⟨u₀, hu₀⟩ := exists_phi_eq hd₂S₁
  obtain ⟨v₀, hv₀⟩ := exists_phi_eq hd₁S₂
  let n₁ : ℕ := embeddingDim S₁ - 1
  let n₂ : ℕ := embeddingDim S₂ - 1
  let ρ : Fin (embeddingDim S - 1) → (minGens S →₀ ℕ) × (minGens S →₀ ℕ) := fun i =>
    if h1 : i.val < n₁ then
      (ι₁ (ρ₁ ⟨i.val, h1⟩).1, ι₁ (ρ₁ ⟨i.val, h1⟩).2)
    else if h2 : i.val < n₁ + n₂ then
      (ι₂ (ρ₂ ⟨i.val - n₁, by omega⟩).1, ι₂ (ρ₂ ⟨i.val - n₁, by omega⟩).2)
    else
      (ι₁ u₀, ι₂ v₀)
  refine ⟨ρ, ?_⟩
  let C : AddCon (minGens S →₀ ℕ) := addConGen (fun a b => ∃ i, ρ i = (a, b))
  change C = AddCon.ker (phi S)
  -- Helper: each lifted generator and the gluing pair lie in C
  have hgen₁ : ∀ i : Fin n₁, C (ι₁ (ρ₁ i).1) (ι₁ (ρ₁ i).2) := by
    intro i
    apply AddConGen.Rel.of
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    dsimp only [ρ]
    rw [dif_pos i.isLt]
  have hgen₂ : ∀ j : Fin n₂, C (ι₂ (ρ₂ j).1) (ι₂ (ρ₂ j).2) := by
    intro j
    apply AddConGen.Rel.of
    refine ⟨⟨n₁ + j.val, by omega⟩, ?_⟩
    dsimp only [ρ]
    have hnot1 : ¬ (n₁ + j.val < n₁) := by omega
    have h2 : n₁ + j.val < n₁ + n₂ := by omega
    rw [dif_neg hnot1, dif_pos h2]
    have hsub : n₁ + j.val - n₁ = j.val := by omega
    simp only [hsub, Fin.eta]
  have hglue : C (ι₁ u₀) (ι₂ v₀) := by
    apply AddConGen.Rel.of
    refine ⟨⟨n₁ + n₂, by omega⟩, ?_⟩
    dsimp only [ρ]
    have hnot1 : ¬ (n₁ + n₂ < n₁) := by omega
    have hnot2 : ¬ (n₁ + n₂ < n₁ + n₂) := by omega
    rw [dif_neg hnot1, dif_neg hnot2]
  -- Lift entire kernels of phi S₁ and phi S₂ into C
  have hker₁ : ∀ a₁ a₂ : minGens S₁ →₀ ℕ, phi S₁ a₁ = phi S₁ a₂ → C (ι₁ a₁) (ι₁ a₂) := by
    let C₁ : AddCon (minGens S₁ →₀ ℕ) := AddCon.comap ι₁ (map_add ι₁) C
    have hle : addConGen (fun a b => ∃ i, ρ₁ i = (a, b)) ≤ C₁ := by
      refine addConGen_le_of ?_
      rintro a b ⟨i, hi⟩
      change C (ι₁ a) (ι₁ b)
      have h1 : a = (ρ₁ i).1 := by rw [hi]
      have h2 : b = (ρ₁ i).2 := by rw [hi]
      rw [h1, h2]
      exact hgen₁ i
    rw [hρ₁] at hle
    intro a₁ a₂ hEq
    exact hle hEq
  have hker₂ : ∀ b₁ b₂ : minGens S₂ →₀ ℕ, phi S₂ b₁ = phi S₂ b₂ → C (ι₂ b₁) (ι₂ b₂) := by
    let C₂ : AddCon (minGens S₂ →₀ ℕ) := AddCon.comap ι₂ (map_add ι₂) C
    have hle : addConGen (fun a b => ∃ i, ρ₂ i = (a, b)) ≤ C₂ := by
      refine addConGen_le_of ?_
      rintro a b ⟨j, hj⟩
      change C (ι₂ a) (ι₂ b)
      have h1 : a = (ρ₂ j).1 := by rw [hj]
      have h2 : b = (ρ₂ j).2 := by rw [hj]
      rw [h1, h2]
      exact hgen₂ j
    rw [hρ₂] at hle
    intro b₁ b₂ hEq
    exact hle hEq
  -- Prove C = AddCon.ker (phi S)
  apply le_antisymm
  · refine addConGen_le_of ?_
    rintro x y ⟨i, hi⟩
    change phi S x = phi S y
    have hx : x = (ρ i).1 := by rw [hi]
    have hy : y = (ρ i).2 := by rw [hi]
    rw [hx, hy]
    dsimp only [ρ]
    split_ifs with h1 h2
    · have hker : AddCon.ker (phi S₁) (ρ₁ ⟨i.val, h1⟩).1 (ρ₁ ⟨i.val, h1⟩).2 := by
        rw [← hρ₁]
        exact AddConGen.Rel.of _ _ ⟨⟨i.val, h1⟩, rfl⟩
      rw [hphi_ι₁, hphi_ι₁]
      exact congrArg (d₁ * ·) hker
    · have hker : AddCon.ker (phi S₂) (ρ₂ ⟨i.val - n₁, by omega⟩).1
          (ρ₂ ⟨i.val - n₁, by omega⟩).2 := by
        rw [← hρ₂]
        exact AddConGen.Rel.of _ _ ⟨⟨i.val - n₁, by omega⟩, rfl⟩
      rw [hphi_ι₂, hphi_ι₂]
      exact congrArg (d₂ * ·) hker
    · rw [hphi_ι₁, hphi_ι₂, hu₀, hv₀, mul_comm]
  · have hdir : ∀ (a a' : minGens S₁ →₀ ℕ) (b b' : minGens S₂ →₀ ℕ),
        phi S (ι₁ a + ι₂ b) = phi S (ι₁ a' + ι₂ b') →
        phi S₁ a ≤ phi S₁ a' →
        C (ι₁ a + ι₂ b) (ι₁ a' + ι₂ b') := by
      intro a a' b b' hEq hle
      rw [map_add, map_add, hphi_ι₁, hphi_ι₂, hphi_ι₁, hphi_ι₂] at hEq
      have hle_b : phi S₂ b' ≤ phi S₂ b := by
        by_contra hgt
        have : phi S₂ b < phi S₂ b' := by omega
        nlinarith
      let Δ₁ : ℕ := phi S₁ a' - phi S₁ a
      let Δ₂ : ℕ := phi S₂ b - phi S₂ b'
      have hΔ : d₁ * Δ₁ = d₂ * Δ₂ := by
        have h1 : phi S₁ a' = phi S₁ a + Δ₁ := by omega
        have h2 : phi S₂ b = phi S₂ b' + Δ₂ := by omega
        nlinarith
      have hdvd : d₂ ∣ Δ₁ := hcop.symm.dvd_of_dvd_mul_left ⟨Δ₂, hΔ⟩
      obtain ⟨k, hk⟩ := hdvd
      have hΔ₂ : Δ₂ = d₁ * k := by
        have hmul : d₂ * Δ₂ = d₂ * (d₁ * k) := by
          calc d₂ * Δ₂ = d₁ * Δ₁ := hΔ.symm
            _ = d₁ * (d₂ * k) := by rw [hk]
            _ = d₂ * (d₁ * k) := by ring
        exact Nat.eq_of_mul_eq_mul_left hd₂ hmul
      have ha_eq : phi S₁ (a + k • u₀) = phi S₁ a' := by
        rw [map_add, map_nsmul, smul_eq_mul, hu₀]
        have : k * d₂ = Δ₁ := by rw [mul_comm, ← hk]
        omega
      have hb_eq : phi S₂ b = phi S₂ (b' + k • v₀) := by
        rw [map_add, map_nsmul, smul_eq_mul, hv₀]
        have : k * d₁ = Δ₂ := by rw [mul_comm, ← hΔ₂]
        omega
      have hC_a : C (ι₁ (a + k • u₀)) (ι₁ a') := hker₁ _ _ ha_eq
      have hC_b : C (ι₂ b) (ι₂ (b' + k • v₀)) := hker₂ _ _ hb_eq
      have hC_k : C (k • ι₂ v₀) (k • ι₁ u₀) := (addCon_nsmul C k hglue).symm
      have h1 : C (ι₁ a + ι₂ b) (ι₁ a + (ι₂ b' + k • ι₂ v₀)) := by
        have htmp : ι₂ (b' + k • v₀) = ι₂ b' + k • ι₂ v₀ := by rw [map_add, map_nsmul]
        rw [← htmp]
        exact C.add (C.refl (ι₁ a)) hC_b
      have h2 : C (ι₁ a + (ι₂ b' + k • ι₂ v₀)) (ι₁ a + (ι₂ b' + k • ι₁ u₀)) :=
        C.add (C.refl (ι₁ a)) (C.add (C.refl (ι₂ b')) hC_k)
      have h3 : ι₁ a + (ι₂ b' + k • ι₁ u₀) = ι₁ (a + k • u₀) + ι₂ b' := by
        rw [map_add, map_nsmul]
        abel
      have h4 : C (ι₁ (a + k • u₀) + ι₂ b') (ι₁ a' + ι₂ b') :=
        C.add hC_a (C.refl (ι₂ b'))
      exact (h1.trans (h3 ▸ h2)).trans h4
    intro c c' hEq
    change phi S c = phi S c' at hEq
    obtain ⟨a, b, rfl⟩ := hdecomp c
    obtain ⟨a', b', rfl⟩ := hdecomp c'
    rcases le_total (phi S₁ a) (phi S₁ a') with hle | hle
    · exact hdir a a' b b' hEq hle
    · exact (hdir a' a b' b hEq.symm hle).symm

end OMA.P_cyclotomic_numerical_semigroups_complete_intersections_R1_H2

theorem OMA.solution : OMA.R_cyclotomic_numerical_semigroups_complete_intersections_R1.H2 :=
  OMA.P_cyclotomic_numerical_semigroups_complete_intersections_R1_H2.gluing_isCompleteIntersection
