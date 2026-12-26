import OMAStatements.S_mo_453217
import Mathlib

section
open CategoryTheory

variable {k G C : Type*} [CommRing k] [Group G] [Fintype G]

lemma moC {M : Type*} [AddCommGroup M] [Module k M] {u : k} (hu : u * (Nat.card G : k) = 1)
    {F : G → M} {x : M} (h : ∀ g, F g = x) : u • ∑ g, F g = x := by
  simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, hu, one_smul]

lemma moS {M : Type*} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
    (u : k) (x : M) (h : G) : h • u • ∑ g : G, g • x = u • ∑ g : G, g • x := by
  rw [smul_comm h u, Finset.smul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by simp [mul_smul]

variable [Category C] [Preadditive C] [Linear k C]

def moAvg {X Y : C} (ρX : G → (X ⟶ X)) (ρY : G → (Y ⟶ Y)) (u : k) (f : X ⟶ Y) : X ⟶ Y :=
  u • ∑ g : G, ρX g⁻¹ ≫ f ≫ ρY g

lemma moEq {X Y : C} {ρX : G → (X ⟶ X)} {ρY : G → (Y ⟶ Y)}
    (hX : ρX 1 = 𝟙 X ∧ ∀ g h, ρX (g * h) = ρX h ≫ ρX g)
    (hY : ρY 1 = 𝟙 Y ∧ ∀ g h, ρY (g * h) = ρY h ≫ ρY g) {u : k} {f : X ⟶ Y} (h : G) :
    ρX h ≫ moAvg ρX ρY u f = moAvg ρX ρY u f ≫ ρY h := by
  simp only [moAvg, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum, Preadditive.sum_comp]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => by simp [hX.2, ← hY.2]

lemma moI {X Y : C} {ρX : G → (X ⟶ X)} {ρY : G → (Y ⟶ Y)}
    (hY : ρY 1 = 𝟙 Y ∧ ∀ g h, ρY (g * h) = ρY h ≫ ρY g) {q : X ⟶ Y}
    (hq : ∀ g, ρX g ≫ q = q ≫ ρY g) (g : G) : ρX g⁻¹ ≫ q ≫ ρY g = q := by
  rw [← Category.assoc, hq]
  simp [← hY.2, hY.1]

lemma moR {X Y Z : C} {ρX : G → (X ⟶ X)} {ρY : G → (Y ⟶ Y)} {ρZ : G → (Z ⟶ Z)}
    (hZ : ρZ 1 = 𝟙 Z ∧ ∀ g h, ρZ (g * h) = ρZ h ≫ ρZ g) {u : k} (hu : u * (Nat.card G : k) = 1)
    {f : X ⟶ Y} {p : Y ⟶ Z} (hp : ∀ g, ρY g ≫ p = p ≫ ρZ g) {q : X ⟶ Z}
    (hf : f ≫ p = q) (hq : ∀ g, ρX g ≫ q = q ≫ ρZ g) : moAvg ρX ρY u f ≫ p = q := by
  simp only [moAvg, Linear.smul_comp, Preadditive.sum_comp]
  exact moC hu fun g => by simp [hp, reassoc_of% hf, moI hZ hq]

lemma moL {X Y Z : C} {ρX : G → (X ⟶ X)} {ρY : G → (Y ⟶ Y)} {ρZ : G → (Z ⟶ Z)}
    (hZ : ρZ 1 = 𝟙 Z ∧ ∀ g h, ρZ (g * h) = ρZ h ≫ ρZ g) {u : k} (hu : u * (Nat.card G : k) = 1)
    {i : X ⟶ Y} (hi : ∀ g, ρX g ≫ i = i ≫ ρY g) {f : Y ⟶ Z} {q : X ⟶ Z}
    (hf : i ≫ f = q) (hq : ∀ g, ρX g ≫ q = q ≫ ρZ g) : i ≫ moAvg ρY ρZ u f = q := by
  simp only [moAvg, Linear.comp_smul, Preadditive.comp_sum]
  exact moC hu fun g => by simp [← reassoc_of% hi, reassoc_of% hf, moI hZ hq]

theorem OMA.solution : type_of% @OMA.S_mo_453217.main :=
  by
  intro k _ G _ _
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := h.exists_left_inv
    refine ⟨?_, ?_⟩
    · intro C _ _ _
      dsimp only
      refine ⟨fun _ _ _ hX hY hp ⟨_, hs⟩ => ⟨_, moEq hY hX, moR hY hu hp hs (by simp)⟩,
        fun _ _ _ hX hY hi ⟨_, hr⟩ => ⟨_, moEq hY hX, moL hX hu hi hr (by simp)⟩,
        fun _ _ _ _ _ hP hA hB hp hf ⟨_, hl⟩ => ⟨_, moEq hP hA, moR hB hu hp hl hf⟩,
        fun _ _ _ _ _ hI _ hB hi hf ⟨_, he⟩ => ⟨_, moEq hB hI, moL hI hu hi he hf⟩,
        fun ρX ρY dX dY f hX hY hdX hdY hf => ⟨fun ⟨h, _, hh⟩ => ⟨h, hh⟩, fun ⟨h, hh⟩ =>
          ⟨fun n => moAvg (ρX (n + 1)) (ρY n) u (h n), fun n => moEq (hX _) (hY n), fun n => ?_⟩⟩,
        fun ρX ρY dX dY α hX hY hdX hdY hα hfix => ?_⟩
      · simp only [sub_zero, moAvg, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum,
          Preadditive.sum_comp, ← smul_add, ← Finset.sum_add_distrib] at hh ⊢
        exact (moC hu fun g => by
          rw [← moI (hY _) (hf _) g, hh]; simp [hdY, ← reassoc_of% hdX]).symm
      · choose hg hhg using hfix
        refine ⟨fun n => moAvg (ρX n) (ρY n) u (α n), fun n => ?_, fun n => moEq (hX n) (hY n),
          fun n => u • ∑ g, hg g n, fun n => ?_⟩
        · simp [moAvg, Preadditive.sum_comp, Preadditive.comp_sum, hdY, reassoc_of% hα,
            reassoc_of% hdX]
        · simp only [moAvg, Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sum,
            Preadditive.sum_comp, ← smul_add, ← Finset.sum_add_distrib, ← hhg,
            Finset.sum_sub_distrib, smul_sub]
          rw [moC hu (x := α (n + 1)) fun _ => rfl]
    · intro X _ _ _ _ d _ hdg n _ Z B Hn Hi
      let φ : Z →ₗ[k] Hi :=
        { toFun := fun z => ⟨Submodule.Quotient.mk ⟨z.1.1, congrArg Subtype.val z.2⟩,
            fun g => ⟨⟨z.1.1, congrArg Subtype.val z.2⟩, rfl, by
              congr 1; exact Subtype.ext (z.1.2 g)⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hker : B ≤ LinearMap.ker φ := by
        rintro z ⟨w, hw⟩
        rw [LinearMap.mem_ker]
        exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨w.1, congrArg Subtype.val hw⟩)
      refine ⟨LinearEquiv.ofBijective (B.liftQ φ hker) ⟨?_, ?_⟩, fun _ => rfl⟩
      · rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val hq)
        have hdx : d n (u • ∑ g : G, g • x) = z.1.1 := by
          simp only [map_smul, map_sum, hdg, hx]
          exact moC hu z.1.2
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨⟨u • ∑ g : G, g • x, moS u x⟩, Subtype.ext hdx⟩
      · rintro ⟨q, hq⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hk (g : G) : g • x.1 ∈ LinearMap.ker (d (n + 1)) := by
          simp [hdg, LinearMap.mem_ker.mp x.2]
        have hx_ker : d (n + 1) (u • ∑ g : G, g • x.1) = 0 := by
          simp [hdg, LinearMap.mem_ker.mp x.2]
        refine ⟨Submodule.Quotient.mk ⟨⟨u • ∑ g : G, g • x.1, moS u x.1⟩, Subtype.ext hx_ker⟩,
          Subtype.ext ?_⟩
        change (Submodule.Quotient.mk ⟨_, hx_ker⟩ : Hn) = Submodule.Quotient.mk x
        rw [show (⟨u • ∑ g : G, g • x.1, hx_ker⟩ : LinearMap.ker (d (n + 1))) =
          u • ∑ g : G, ⟨g • x.1, hk g⟩ from Subtype.ext (by simp), ← Submodule.mkQ_apply,
          map_smul, map_sum]
        refine moC hu fun g => ?_
        obtain ⟨y, hy1, hy2⟩ := hq g
        obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 hy1
        rw [Submodule.mkQ_apply, ← hy2, Submodule.Quotient.eq]
        exact ⟨g • -w, by simp [hdg, hw, smul_sub]⟩
  · intro act p
    have key : ∀ x, (∀ g, act g x = x) → p x ≠ 1 := fun x hx => by
      have : x.2 = x.1 := by simpa [act] using congrArg Prod.fst (hx (Multiplicative.ofAdd 1))
      show x.1 + x.2 ≠ 1
      rw [this, CharTwo.add_self_eq_zero]
      exact zero_ne_one
    exact ⟨fun g x => by dsimp only [act, p]; split_ifs <;> simp [add_comm],
      ⟨LinearMap.inl _ _ _, LinearMap.ext fun c => by simp [p]⟩,
      fun ⟨s, hinv, hsec⟩ => key (s 1) (hinv · 1) (congrArg (· 1) hsec),
      fun h => let ⟨x, hx, hpx⟩ := h 1; key x hx hpx⟩

end
