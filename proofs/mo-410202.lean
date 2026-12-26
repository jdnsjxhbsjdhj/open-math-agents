import OMAStatements.S_mo_410202
import Mathlib

open scoped BigOperators

namespace OMA.P_mo_410202

open OMA.S_mo_410202
open Classical

/-! ### Section 1: Beilinson / MacPherson–Vilonen Quiver Category $\mathrm{Perv}(\mathbb{C}, \{0\})$ -/

lemma monodromy_unit_imp {k V W : Type} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (u : V →ₗ[k] W) (v : W →ₗ[k] V)
    (h : IsUnit ((1 : Module.End k V) + v.comp u)) :
    IsUnit ((1 : Module.End k W) + u.comp v) := by
  rcases h with ⟨T, hT⟩
  let S : Module.End k V := T.inv
  have hTS : ((1 : Module.End k V) + v.comp u) * S = 1 := by
    rw [← hT]; exact T.val_inv
  have hST : S * ((1 : Module.End k V) + v.comp u) = 1 := by
    rw [← hT]; exact T.inv_val
  let R : Module.End k W := 1 - u.comp (S.comp v)
  have hL : ((1 : Module.End k W) + u.comp v) * R = 1 := by
    ext w
    have h1 := LinearMap.congr_fun hTS (v w)
    simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
      LinearMap.comp_apply] at h1
    simp only [R, Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    have h2 : u (S (v w)) + u (v (u (S (v w)))) = u (v w) := by
      rw [← map_add, h1]
    rw [h2, add_sub_cancel_right]
  have hR : R * ((1 : Module.End k W) + u.comp v) = 1 := by
    ext w
    have h1 := LinearMap.congr_fun hST (v w)
    simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
      LinearMap.comp_apply] at h1
    simp only [R, Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, map_add]
    have h2 : u (S (v w)) + u (S (v (u (v w)))) = u (v w) := by
      rw [← map_add, ← map_add, h1]
    have h3 : w - u (S (v w)) + (u (v w) - u (S (v (u (v w))))) =
        w + (u (v w) - (u (S (v w)) + u (S (v (u (v w)))))) := by abel
    rw [h3, h2, sub_self, add_zero]
  exact ⟨⟨1 + u.comp v, R, hL, hR⟩, rfl⟩

lemma monodromy_unit_iff {k V W : Type} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (u : V →ₗ[k] W) (v : W →ₗ[k] V) :
    IsUnit ((1 : Module.End k V) + v.comp u) ↔ IsUnit ((1 : Module.End k W) + u.comp v) :=
  ⟨monodromy_unit_imp u v, monodromy_unit_imp v u⟩

lemma verdier_dual_monodromy_unit {k : Type} [Field k] (P : PervObj k) :
    IsUnit ((1 : Module.End k (Module.Dual k P.V)) + P.u.dualMap.comp P.v.dualMap) := by
  rcases P.monodromy_unit with ⟨T, hT⟩
  have hTS : ((1 : Module.End k P.V) + P.v.comp P.u) * T.inv = 1 := by
    rw [← hT]; exact T.val_inv
  have hST : T.inv * ((1 : Module.End k P.V) + P.v.comp P.u) = 1 := by
    rw [← hT]; exact T.inv_val
  have hdual_eq : (1 : Module.End k (Module.Dual k P.V)) + P.u.dualMap.comp P.v.dualMap =
      ((1 : Module.End k P.V) + P.v.comp P.u).dualMap := by
    ext φ x
    simp
  rw [hdual_eq]
  refine ⟨⟨((1 : Module.End k P.V) + P.v.comp P.u).dualMap, T.inv.dualMap, ?_, ?_⟩, rfl⟩
  · ext φ x
    have h1 := LinearMap.congr_fun hST x
    simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.dualMap_apply] at h1 ⊢
    exact congrArg φ h1
  · ext φ x
    have h1 := LinearMap.congr_fun hTS x
    simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.dualMap_apply] at h1 ⊢
    exact congrArg φ h1

lemma submodule_field_dichotomy {k : Type} [Field k] (S : Submodule k k) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases h : S = ⊥
  · exact Or.inl h
  · right
    rw [Submodule.eq_top_iff']
    have hex : ∃ x ∈ S, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h
      rw [Submodule.eq_bot_iff]
      exact hall
    obtain ⟨x, hxS, hx0⟩ := hex
    intro y
    have hmul : (y * x⁻¹) • x = y := by
      rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    rw [← hmul]
    exact S.smul_mem (y * x⁻¹) hxS

lemma submodule_punit_eq_bot {k : Type} [Field k] (S : Submodule k PUnit) : S = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x _
  cases x
  rfl

lemma submodule_punit_eq_top {k : Type} [Field k] (S : Submodule k PUnit) : S = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  cases x
  exact S.zero_mem

lemma ic_simple_all (k : Type) [Field k] :
    (icSkyscraper k).IsSimple ∧
    (icConstant k).IsSimple ∧
    (∀ (lam : k) (hlam : lam ≠ 0), lam ≠ 1 → (icLocalSystem k lam hlam).IsSimple) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Or.inr (show Nontrivial k from inferInstance), fun S => ?_⟩
    rcases submodule_field_dichotomy S.W' with hW | hW
    · left; exact ⟨submodule_punit_eq_bot S.V', hW⟩
    · right; exact ⟨submodule_punit_eq_top S.V', hW⟩
  · refine ⟨Or.inl (show Nontrivial k from inferInstance), fun S => ?_⟩
    rcases submodule_field_dichotomy S.V' with hV | hV
    · left; exact ⟨hV, submodule_punit_eq_bot S.W'⟩
    · right; exact ⟨hV, submodule_punit_eq_top S.W'⟩
  · intro lam hlam hlam1
    refine ⟨Or.inl (show Nontrivial k from inferInstance), fun S => ?_⟩
    rcases submodule_field_dichotomy S.V' with hV | hV
    · rcases submodule_field_dichotomy S.W' with hW | hW
      · left; exact ⟨hV, hW⟩
      · exfalso
        have h1W : (1 : k) ∈ S.W' := by rw [hW]; trivial
        have hv1 : (icLocalSystem k lam hlam).v (1 : k) ∈ S.V' := S.v_mem (1 : k) h1W
        rw [hV] at hv1
        have hv1' : (lam - 1 : k) • (1 : k) ∈ (⊥ : Submodule k k) := hv1
        rw [smul_eq_mul, mul_one] at hv1'
        exact hlam1 (sub_eq_zero.mp ((Submodule.mem_bot k).mp hv1'))
    · right
      refine ⟨hV, ?_⟩
      rcases submodule_field_dichotomy S.W' with hW | hW
      · exfalso
        have h1V : (1 : k) ∈ S.V' := by rw [hV]; trivial
        have hu1 : (icLocalSystem k lam hlam).u (1 : k) ∈ S.W' := S.u_mem (1 : k) h1V
        rw [hW] at hu1
        have hu1' : (1 : k) ∈ (⊥ : Submodule k k) := hu1
        exact one_ne_zero ((Submodule.mem_bot k).mp hu1')
      · exact hW

lemma jShriek_not_simple_and_dual_iso (k : Type) [Field k] :
    ¬ (jShriek k).IsSimple ∧
    ∀ (hD : IsUnit ((1 : Module.End k (Module.Dual k (jShriek k).V)) +
        (jShriek k).u.dualMap.comp (jShriek k).v.dualMap)),
      Nonempty (PervIso
        ⟨Module.Dual k (jShriek k).V, Module.Dual k (jShriek k).W,
          (jShriek k).v.dualMap, (jShriek k).u.dualMap, hD⟩
        (jStar k)) := by
  constructor
  · rintro ⟨_, hall⟩
    let S : PervSub (jShriek k) :=
      { V' := (⊥ : Submodule k k)
        W' := (⊤ : Submodule k k)
        u_mem := fun _ _ => trivial
        v_mem := fun _ _ => Submodule.zero_mem (⊥ : Submodule k k) }
    rcases hall S with ⟨_, hW⟩ | ⟨hV, _⟩
    · have htop : (⊤ : Submodule k k) = ⊥ := hW
      have h1 : (1 : k) ∈ (⊥ : Submodule k k) := htop ▸ (trivial : (1 : k) ∈ (⊤ : Submodule k k))
      exact one_ne_zero ((Submodule.mem_bot k).mp h1)
    · have hbot : (⊥ : Submodule k k) = ⊤ := hV
      have h1 : (1 : k) ∈ (⊥ : Submodule k k) := hbot.symm ▸ (trivial : (1 : k) ∈ (⊤ : Submodule k k))
      exact one_ne_zero ((Submodule.mem_bot k).mp h1)
  · intro hD
    let ev : Module.Dual k k ≃ₗ[k] k :=
      { toFun := fun φ => φ 1
        map_add' := fun φ ψ => rfl
        map_smul' := fun c φ => rfl
        invFun := fun a => a • LinearMap.id
        left_inv := fun φ => by ext; simp
        right_inv := fun a => by simp }
    refine ⟨⟨ev, ev, ?_, ?_⟩⟩
    · intro φ
      change φ (0 : k) = 0
      exact map_zero φ
    · intro ψ
      change ψ ((LinearMap.id : k →ₗ[k] k) (1 : k)) = ψ (1 : k)
      rfl

/-! ### Section 2: Laurent Polynomial Algebra and Kazhdan–Lusztig Canonical Basis Theorem -/

lemma laurentMul_zero_left (q : Laurent) : laurentMul 0 q = 0 := by
  simp [laurentMul]

lemma laurentMul_zero_right (p : Laurent) : laurentMul p 0 = 0 := by
  simp [laurentMul]

lemma laurentMul_add_left (p₁ p₂ q : Laurent) :
    laurentMul (p₁ + p₂) q = laurentMul p₁ q + laurentMul p₂ q := by
  unfold laurentMul
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro a c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun b _ => ?_
    rw [add_mul, Finsupp.single_add]

lemma laurentMul_add_right (p q₁ q₂ : Laurent) :
    laurentMul p (q₁ + q₂) = laurentMul p q₁ + laurentMul p q₂ := by
  unfold laurentMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro b c₁ c₂
    rw [mul_add, Finsupp.single_add]

lemma laurentMul_single_single (a b c₁ c₂ : ℤ) :
    laurentMul (Finsupp.single a c₁) (Finsupp.single b c₂) = Finsupp.single (a + b) (c₁ * c₂) := by
  unfold laurentMul
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]

lemma laurentMul_one_right (p : Laurent) : laurentMul p laurentOne = p := by
  induction p using Finsupp.induction_linear with
  | zero => exact laurentMul_zero_left _
  | add p₁ p₂ ih₁ ih₂ => rw [laurentMul_add_left, ih₁, ih₂]
  | single a c =>
    unfold laurentOne
    rw [laurentMul_single_single, add_zero, mul_one]

lemma laurentAct_zero_left {W : Type} (x : W → Laurent) : laurentAct 0 x = 0 := by
  funext w; exact laurentMul_zero_left (x w)

lemma laurentAct_add_left {W : Type} (a b : Laurent) (x : W → Laurent) :
    laurentAct (a + b) x = laurentAct a x + laurentAct b x := by
  funext w; exact laurentMul_add_left a b (x w)

lemma laurentAct_one_left {W : Type} (x : W → Laurent) :
    laurentAct laurentOne x = x := by
  funext w
  unfold laurentAct laurentOne
  induction x w using Finsupp.induction_linear with
  | zero => exact laurentMul_zero_right _
  | add p₁ p₂ ih₁ ih₂ => rw [laurentMul_add_right, ih₁, ih₂]
  | single a c => rw [laurentMul_single_single, zero_add, one_mul]

lemma laurentBar_apply (p : Laurent) (k : ℤ) : laurentBar p k = p (-k) := by
  unfold laurentBar
  have hinj : Function.Injective (Neg.neg : ℤ → ℤ) := neg_injective
  have h1 : (p.mapDomain Neg.neg) (-(-k)) = p (-k) := Finsupp.mapDomain_apply hinj p (-k)
  simpa using h1

lemma laurentBar_zero : laurentBar 0 = 0 := by
  ext k; simp [laurentBar_apply]

lemma laurentBar_add (p q : Laurent) : laurentBar (p + q) = laurentBar p + laurentBar q := by
  ext k; simp [laurentBar_apply]

lemma laurentBar_neg (p : Laurent) : laurentBar (-p) = -laurentBar p := by
  ext k; simp [laurentBar_apply]

lemma laurentBar_sub (p q : Laurent) : laurentBar (p - q) = laurentBar p - laurentBar q := by
  ext k; simp [laurentBar_apply]

lemma isPosLaurent_zero : IsPosLaurent 0 := fun _ _ => rfl

lemma isPosLaurent_add {p q : Laurent} (hp : IsPosLaurent p) (hq : IsPosLaurent q) :
    IsPosLaurent (p + q) := fun k hk => by simp [hp k hk, hq k hk]

lemma isPosLaurent_sub {p q : Laurent} (hp : IsPosLaurent p) (hq : IsPosLaurent q) :
    IsPosLaurent (p - q) := fun k hk => by simp [hp k hk, hq k hk]

lemma isPosLaurent_sum {ι : Type*} (s : Finset ι) (f : ι → Laurent)
    (hf : ∀ i ∈ s, IsPosLaurent (f i)) : IsPosLaurent (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isPosLaurent_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPosLaurent_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isPosLaurent_single {n c : ℤ} (hn : 0 < n) : IsPosLaurent (Finsupp.single n c) := by
  intro k hk
  have hne : k ≠ n := by omega
  exact Finsupp.single_eq_of_ne hne

lemma isPosLaurent_mul {p q : Laurent} (hp : IsPosLaurent p) (hq : IsPosLaurent q) :
    IsPosLaurent (laurentMul p q) := by
  unfold laurentMul
  rw [Finsupp.sum]
  apply isPosLaurent_sum
  intro a ha
  rw [Finsupp.sum]
  apply isPosLaurent_sum
  intro b hb
  have ha_pos : 0 < a := by
    by_contra hle
    exact (Finsupp.mem_support_iff.mp ha) (hp a (by omega))
  have hb_pos : 0 < b := by
    by_contra hle
    exact (Finsupp.mem_support_iff.mp hb) (hq b (by omega))
  exact isPosLaurent_single (by omega)

lemma isPosLaurent_eq_zero_of_bar_eq {p : Laurent} (hp : IsPosLaurent p)
    (hbar : laurentBar p = p) : p = 0 := by
  ext k
  by_cases hk : k ≤ 0
  · exact hp k hk
  · have hnk : -k ≤ 0 := by omega
    have h1 := congrArg (fun q : Laurent => q k) hbar
    rw [laurentBar_apply, hp (-k) hnk] at h1
    exact h1.symm

/-- Positive truncation `p_+ = ∑_{k > 0} p_k v^k`. -/
noncomputable def laurentPosPart (p : Laurent) : Laurent :=
  p.filter fun k => 0 < k

lemma laurentPosPart_apply (p : Laurent) (k : ℤ) :
    laurentPosPart p k = if 0 < k then p k else 0 :=
  Finsupp.filter_apply (fun k : ℤ => 0 < k) p k

lemma isPosLaurent_posPart (p : Laurent) : IsPosLaurent (laurentPosPart p) := by
  intro k hk
  rw [laurentPosPart_apply, if_neg (by omega)]

lemma posPart_sub_bar_of_skew {p : Laurent} (hskew : laurentBar p = -p) :
    laurentPosPart p - laurentBar (laurentPosPart p) = p := by
  ext k
  simp only [Finsupp.sub_apply, laurentBar_apply, laurentPosPart_apply]
  have hneg : p (-k) = -p k := by
    have := congrArg (fun q : Laurent => q k) hskew
    simpa [laurentBar_apply] using this
  by_cases hkpos : 0 < k
  · rw [if_pos hkpos, if_neg (by omega), sub_zero]
  · by_cases hkneg : 0 < -k
    · rw [if_neg hkpos, if_pos hkneg, zero_sub, hneg, neg_neg]
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [if_neg (by omega), if_neg (by omega), sub_self]
      have h0 : p 0 = -p 0 := by simpa using hneg
      omega

/-! ### Helper lemmas for `KLBarSystem W` -/

lemma klBar_zero {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W]
    (S : KLBarSystem W) : S.bar 0 = 0 := by
  have h := S.bar_smul 0 0
  rw [laurentAct_zero_left, laurentBar_zero, laurentAct_zero_left] at h
  exact h

lemma klBar_neg {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W]
    (S : KLBarSystem W) (x : W → Laurent) : S.bar (-x) = -S.bar x := by
  have h := S.bar_add x (-x)
  rw [add_neg_cancel, klBar_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma klBar_sub {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W]
    (S : KLBarSystem W) (x y : W → Laurent) : S.bar (x - y) = S.bar x - S.bar y := by
  rw [sub_eq_add_neg, S.bar_add, klBar_neg, ← sub_eq_add_neg]

lemma klBar_sum {W ι : Type} [Fintype W] [DecidableEq W] [PartialOrder W]
    (S : KLBarSystem W) (s : Finset ι) (f : ι → (W → Laurent)) :
    S.bar (∑ i ∈ s, f i) = ∑ i ∈ s, S.bar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [klBar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, S.bar_add, ih, Finset.sum_insert ha]

lemma expand_in_std {W : Type} [Fintype W] [DecidableEq W]
    (x : W → Laurent) :
    x = ∑ w : W, laurentAct (x w) (Pi.single w laurentOne) := by
  funext y
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · simp [laurentAct, laurentMul_one_right]
  · intro w _ hne
    simp [laurentAct, Pi.single_eq_of_ne (Ne.symm hne), laurentMul_zero_right]
  · intro hnot; exact absurd (Finset.mem_univ y) hnot

lemma klBar_eval_of_support {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W]
    (S : KLBarSystem W) (x : W → Laurent) (y₀ : W)
    (hmax : ∀ z : W, y₀ < z → x z = 0) :
    S.bar x y₀ = laurentBar (x y₀) := by
  conv_lhs => rw [expand_in_std x]
  rw [klBar_sum, Finset.sum_apply, Finset.sum_eq_single y₀]
  · rw [S.bar_smul]
    simp [laurentAct, S.bar_unitriang_diag y₀, laurentMul_one_right]
  · intro z _ hne
    rw [S.bar_smul]
    by_cases hle : y₀ ≤ z
    · have hlt : y₀ < z := lt_of_le_of_ne hle hne.symm
      rw [hmax z hlt, laurentBar_zero, laurentAct_zero_left, Pi.zero_apply]
    · simp [laurentAct, S.bar_unitriang_off z y₀ hle, laurentMul_zero_right]
  · intro hnot; exact absurd (Finset.mem_univ y₀) hnot

/-! ### Uniqueness of the Canonical Basis -/

lemma exists_max_in_finset {W : Type} [PartialOrder W] {s : Finset W} (hs : s.Nonempty) :
    ∃ y₀ ∈ s, ∀ z ∈ s, ¬ (y₀ < z) := by
  obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_max_image s (fun y => (s.filter fun u => u < y).card) hs
  refine ⟨y₀, hy₀, fun z hz hlt => ?_⟩
  have hsub : (s.filter fun u => u < y₀) ⊂ (s.filter fun u => u < z) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun u hu => ?_, fun hEq => ?_⟩
    · rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, lt_trans hu.2 hlt⟩
    · have hy_mem : y₀ ∈ s.filter fun u => u < z := Finset.mem_filter.mpr ⟨hy₀, hlt⟩
      rw [← hEq, Finset.mem_filter] at hy_mem
      exact lt_irrefl y₀ hy_mem.2
  have hcard := Finset.card_lt_card hsub
  have hle := hmax z hz
  omega

lemma canonicalBasis_unique {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W]
    (S : KLBarSystem W) {b₁ b₂ : W → (W → Laurent)}
    (h₁ : IsCanonicalBasis S b₁) (h₂ : IsCanonicalBasis S b₂) :
    b₁ = b₂ := by
  funext w
  set δ : W → Laurent := b₁ w - b₂ w
  have hbar : S.bar δ = δ := by
    rw [klBar_sub, (h₁ w).2.2.2, (h₂ w).2.2.2]
  have hpos : ∀ y : W, IsPosLaurent (δ y) := by
    intro y
    by_cases hle : y ≤ w
    · by_cases heq : y = w
      · subst heq
        simp only [δ, Pi.sub_apply, (h₁ y).1, (h₂ y).1, sub_self]
        exact isPosLaurent_zero
      · have hlt : y < w := lt_of_le_of_ne hle heq
        exact isPosLaurent_sub ((h₁ w).2.2.1 y hlt) ((h₂ w).2.2.1 y hlt)
    · simp only [δ, Pi.sub_apply, (h₁ w).2.1 y hle, (h₂ w).2.1 y hle, sub_self]
      exact isPosLaurent_zero
  have hδ0 : δ = 0 := by
    by_contra hne
    let supp : Finset W := Finset.univ.filter fun y => δ y ≠ 0
    have hnonempty : supp.Nonempty := by
      have hex : ∃ y, δ y ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨y, hy⟩ := hex
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := exists_max_in_finset hnonempty
    have hy₀_ne : δ y₀ ≠ 0 := (Finset.mem_filter.mp hy₀_mem).2
    have hgt0 : ∀ z : W, y₀ < z → δ z = 0 := by
      intro z hz
      by_contra hz_ne
      have hz_mem : z ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ne⟩
      exact hy₀_max z hz_mem hz
    have hbar_y0 : laurentBar (δ y₀) = δ y₀ := by
      rw [← klBar_eval_of_support S δ y₀ hgt0, hbar]
    exact hy₀_ne (isPosLaurent_eq_zero_of_bar_eq (hpos y₀) hbar_y0)
  exact sub_eq_zero.mp hδ0

/-! ### Existence of the Canonical Basis via Induction on the Finite Poset -/

noncomputable def strictLowerCard {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W] (w : W) : ℕ :=
  (Finset.univ.filter fun y : W => y < w).card

lemma strictLowerCard_lt {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W]
    {y w : W} (hyw : y < w) :
    strictLowerCard y < strictLowerCard w := by
  unfold strictLowerCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz => ?_, fun hEq => ?_⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, lt_trans hz.2 hyw⟩
  · have hy_mem : y ∈ Finset.univ.filter fun z : W => z < w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyw⟩
    rw [← hEq, Finset.mem_filter] at hy_mem
    exact lt_irrefl y hy_mem.2

noncomputable def downSuppCard {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W] (v : W → Laurent) : ℕ :=
  (Finset.univ.filter fun z : W => ∃ u : W, v u ≠ 0 ∧ z ≤ u).card

lemma unitriang_span_lower_clean {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W]
    (w : W) (b : ∀ y : W, y < w → (W → Laurent))
    (hb_diag : ∀ y (hy : y < w), b y hy y = laurentOne)
    (hb_off : ∀ y (hy : y < w) (z : W), ¬ (z ≤ y) → b y hy z = 0)
    (v : W → Laurent) (hv : ∀ z : W, ¬ (z < w) → v z = 0) :
    ∃ c : W → Laurent,
      (∀ z : W, ¬ (z < w) → c z = 0) ∧
      v = ∑ y ∈ Finset.univ.filter (fun y : W => y < w),
        laurentAct (c y) (if hy : y < w then b y hy else 0) := by
  induction hcard : downSuppCard v using Nat.strong_induction_on generalizing v with
  | h m ih =>
    by_cases hv0 : v = 0
    · refine ⟨0, fun _ _ => rfl, ?_⟩
      simp [hv0, laurentAct_zero_left]
    · let supp : Finset W := Finset.univ.filter fun z : W => v z ≠ 0
      have hne : supp.Nonempty := by
        have hex : ∃ z, v z ≠ 0 := by by_contra hall; push Not at hall; exact hv0 (funext hall)
        obtain ⟨z, hz⟩ := hex
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
      obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := exists_max_in_finset hne
      have hy₀_ne : v y₀ ≠ 0 := (Finset.mem_filter.mp hy₀_mem).2
      have hy₀_lt : y₀ < w := by
        by_contra hnot
        exact hy₀_ne (hv y₀ hnot)
      let v' : W → Laurent := v - laurentAct (v y₀) (b y₀ hy₀_lt)
      have hv'_supp : ∀ z : W, ¬ (z < w) → v' z = 0 := by
        intro z hz
        simp only [v', laurentAct, Pi.sub_apply, hv z hz, zero_sub, neg_eq_zero]
        have hnotle : ¬ (z ≤ y₀) := fun hle => hz (lt_of_le_of_lt hle hy₀_lt)
        rw [hb_off y₀ hy₀_lt z hnotle, laurentMul_zero_right]
      have hv'_y0 : v' y₀ = 0 := by
        simp [v', laurentAct, hb_diag y₀ hy₀_lt, laurentMul_one_right]
      have hlt_card : downSuppCard v' < m := by
        rw [← hcard]
        unfold downSuppCard
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => ?_, fun hEq => ?_⟩
        · rw [Finset.mem_filter] at hz ⊢
          refine ⟨Finset.mem_univ z, ?_⟩
          obtain ⟨u, hu_ne, hzu⟩ := hz.2
          by_cases hvu : v u = 0
          · have huy : u ≤ y₀ := by
              by_contra hnotle
              apply hu_ne
              simp [v', laurentAct, hvu, hb_off y₀ hy₀_lt u hnotle, laurentMul_zero_right]
            exact ⟨y₀, hy₀_ne, le_trans hzu huy⟩
          · exact ⟨u, hvu, hzu⟩
        · have hy₀_in : y₀ ∈ Finset.univ.filter fun z : W => ∃ u : W, v u ≠ 0 ∧ z ≤ u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, ⟨y₀, hy₀_ne, le_refl y₀⟩⟩
          rw [← hEq, Finset.mem_filter] at hy₀_in
          obtain ⟨u, hu_ne, hy₀u⟩ := hy₀_in.2
          by_cases heq : u = y₀
          · subst heq; exact hu_ne hv'_y0
          · have hlt : y₀ < u := lt_of_le_of_ne hy₀u (Ne.symm heq)
            have hnotle : ¬ (u ≤ y₀) := not_le_of_gt hlt
            have hvu : v u ≠ 0 := by
              intro h0
              apply hu_ne
              simp [v', laurentAct, h0, hb_off y₀ hy₀_lt u hnotle, laurentMul_zero_right]
            exact hy₀_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩) hlt
      obtain ⟨c', hc'_supp, hc'_eq⟩ := ih (downSuppCard v') hlt_card v' hv'_supp rfl
      let c : W → Laurent := c' + Pi.single (M := fun _ => Laurent) y₀ (v y₀)
      refine ⟨c, ?_, ?_⟩
      · intro z hz
        have hne : z ≠ y₀ := fun h => hz (h ▸ hy₀_lt)
        simp [c, hc'_supp z hz, Pi.single_eq_of_ne hne]
      · have hsum_add :
            ∑ y ∈ Finset.univ.filter (fun y : W => y < w),
              laurentAct (c y) (if hy : y < w then b y hy else 0) =
            (∑ y ∈ Finset.univ.filter (fun y : W => y < w),
              laurentAct (c' y) (if hy : y < w then b y hy else 0)) +
            (∑ y ∈ Finset.univ.filter (fun y : W => y < w),
              laurentAct (Pi.single (M := fun _ => Laurent) y₀ (v y₀) y) (if hy : y < w then b y hy else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => laurentAct_add_left _ _ _
        rw [hsum_add, ← hc'_eq]
        have hsingle :
            ∑ y ∈ Finset.univ.filter (fun y : W => y < w),
              laurentAct (Pi.single (M := fun _ => Laurent) y₀ (v y₀) y) (if hy : y < w then b y hy else 0) =
            laurentAct (v y₀) (b y₀ hy₀_lt) := by
          rw [Finset.sum_eq_single y₀]
          · simp [hy₀_lt]
          · intro y _ hne; simp [Pi.single_eq_of_ne hne, laurentAct_zero_left]
          · intro hnot
            exfalso
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀_lt⟩)
        rw [hsingle]
        simp [v']

lemma unitriang_linear_indep_lower {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W]
    (w : W) (b : ∀ y : W, y < w → (W → Laurent))
    (hb_diag : ∀ y (hy : y < w), b y hy y = laurentOne)
    (hb_off : ∀ y (hy : y < w) (z : W), ¬ (z ≤ y) → b y hy z = 0)
    (c : W → Laurent) (hc_supp : ∀ z : W, ¬ (z < w) → c z = 0)
    (hsum : ∑ y ∈ Finset.univ.filter (fun y : W => y < w),
      laurentAct (c y) (if hy : y < w then b y hy else 0) = 0) :
    c = 0 := by
  by_contra hne
  let supp : Finset W := Finset.univ.filter fun y : W => c y ≠ 0
  have hnonempty : supp.Nonempty := by
    have hex : ∃ y, c y ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨y, hy⟩ := hex
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := exists_max_in_finset hnonempty
  have hy₀_ne : c y₀ ≠ 0 := (Finset.mem_filter.mp hy₀_mem).2
  have hy₀_lt : y₀ < w := by
    by_contra hnot; exact hy₀_ne (hc_supp y₀ hnot)
  have heval := congrFun hsum y₀
  rw [Finset.sum_apply, Finset.sum_eq_single y₀] at heval
  · simp [laurentAct, hy₀_lt, hb_diag y₀ hy₀_lt, laurentMul_one_right] at heval
    exact hy₀_ne heval
  · intro y hy_mem hne'
    have hy_lt : y < w := (Finset.mem_filter.mp hy_mem).2
    by_cases hle : y₀ ≤ y
    · have hlt : y₀ < y := lt_of_le_of_ne hle hne'.symm
      have hcy : c y = 0 := by
        by_contra hcy_ne
        exact hy₀_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcy_ne⟩) hlt
      simp [laurentAct, hcy, laurentMul_zero_left]
    · simp [laurentAct, hy_lt, hb_off y hy_lt y₀ hle, laurentMul_zero_right]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀_lt⟩)

lemma exists_canonicalBasis_up_to {W : Type} [Fintype W] [DecidableEq W] [PartialOrder W]
    (S : KLBarSystem W) :
    ∀ n : ℕ, ∃ b : ∀ w : W, strictLowerCard w < n → (W → Laurent),
      ∀ w (hw : strictLowerCard w < n),
        b w hw w = laurentOne ∧
        (∀ y : W, ¬ (y ≤ w) → b w hw y = 0) ∧
        (∀ y : W, y < w → IsPosLaurent (b w hw y)) ∧
        S.bar (b w hw) = b w hw := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun _ hw => False.elim (Nat.not_lt_zero _ hw), fun _ hw => False.elim (Nat.not_lt_zero _ hw)⟩
  | succ n ih =>
    obtain ⟨bPrev, hbPrev⟩ := ih
    have hstep : ∀ (w : W) (hw : strictLowerCard w = n),
        ∃ bw : W → Laurent,
          bw w = laurentOne ∧
          (∀ y : W, ¬ (y ≤ w) → bw y = 0) ∧
          (∀ y : W, y < w → IsPosLaurent (bw y)) ∧
          S.bar bw = bw := by
      intro w hw
      let bLow : ∀ y : W, y < w → (W → Laurent) :=
        fun y hy => bPrev y (by have := strictLowerCard_lt hy; omega)
      have hbLow_diag : ∀ y (hy : y < w), bLow y hy y = laurentOne :=
        fun y hy => (hbPrev y _).1
      have hbLow_off : ∀ y (hy : y < w) (z : W), ¬ (z ≤ y) → bLow y hy z = 0 :=
        fun y hy z hz => (hbPrev y _).2.1 z hz
      have hbLow_pos : ∀ y (hy : y < w) (z : W), z < y → IsPosLaurent (bLow y hy z) :=
        fun y hy z hz => (hbPrev y _).2.2.1 z hz
      have hbLow_bar : ∀ y (hy : y < w), S.bar (bLow y hy) = bLow y hy :=
        fun y hy => (hbPrev y _).2.2.2
      let diff : W → Laurent := S.bar (Pi.single w laurentOne) - Pi.single w laurentOne
      have hdiff_supp : ∀ z : W, ¬ (z < w) → diff z = 0 := by
        intro z hz
        simp only [diff, Pi.sub_apply]
        by_cases hzw : z = w
        · subst hzw; simp [S.bar_unitriang_diag]
        · have hnotle : ¬ (z ≤ w) := fun hle => hz (lt_of_le_of_ne hle hzw)
          rw [S.bar_unitriang_off w z hnotle, Pi.single_eq_of_ne hzw, sub_self]
      obtain ⟨c, hc_supp, hdiff_eq⟩ :=
        unitriang_span_lower_clean w bLow hbLow_diag hbLow_off diff hdiff_supp
      have hbar_diff : S.bar diff = -diff := by
        rw [klBar_sub, S.bar_invol]
        simp [diff]
      have hbar_sum :
          S.bar (∑ y ∈ Finset.univ.filter (fun y : W => y < w),
            laurentAct (c y) (if hy : y < w then bLow y hy else 0)) =
          ∑ y ∈ Finset.univ.filter (fun y : W => y < w),
            laurentAct (laurentBar (c y)) (if hy : y < w then bLow y hy else 0) := by
        rw [klBar_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy_lt : y < w := (Finset.mem_filter.mp hy).2
        rw [S.bar_smul, dif_pos hy_lt, hbLow_bar y hy_lt]
      have hsum_zero :
          ∑ y ∈ Finset.univ.filter (fun y : W => y < w),
            laurentAct (laurentBar (c y) + c y) (if hy : y < w then bLow y hy else 0) = 0 := by
        have h1 :
            ∑ y ∈ Finset.univ.filter (fun y : W => y < w),
              laurentAct (laurentBar (c y) + c y) (if hy : y < w then bLow y hy else 0) =
            (∑ y ∈ Finset.univ.filter (fun y : W => y < w),
              laurentAct (laurentBar (c y)) (if hy : y < w then bLow y hy else 0)) +
            (∑ y ∈ Finset.univ.filter (fun y : W => y < w),
              laurentAct (c y) (if hy : y < w then bLow y hy else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => laurentAct_add_left _ _ _
        rw [h1, ← hbar_sum, ← hdiff_eq, hbar_diff, neg_add_cancel]
      have hskew_all : (fun y => laurentBar (c y) + c y) = 0 :=
        unitriang_linear_indep_lower w bLow hbLow_diag hbLow_off
          (fun y => laurentBar (c y) + c y)
          (fun z hz => by rw [hc_supp z hz, laurentBar_zero, add_zero])
          hsum_zero
      have hskew : ∀ y : W, laurentBar (c y) = -c y := fun y =>
        eq_neg_of_add_eq_zero_left (congrFun hskew_all y)
      let bw : W → Laurent :=
        Pi.single w laurentOne +
          ∑ y ∈ Finset.univ.filter (fun y : W => y < w),
            laurentAct (laurentPosPart (c y)) (if hy : y < w then bLow y hy else 0)
      refine ⟨bw, ?_, ?_, ?_, ?_⟩
      · simp only [bw, Pi.add_apply, Pi.single_eq_same, Finset.sum_apply, laurentAct]
        have h0 : ∑ y ∈ Finset.univ.filter (fun y : W => y < w),
            laurentMul (laurentPosPart (c y)) ((if hy : y < w then bLow y hy else 0) w) = 0 := by
          apply Finset.sum_eq_zero
          intro y hy
          have hy_lt : y < w := (Finset.mem_filter.mp hy).2
          rw [dif_pos hy_lt, hbLow_off y hy_lt w (not_le_of_gt hy_lt), laurentMul_zero_right]
        rw [h0, add_zero]
      · intro z hz
        have hne : z ≠ w := fun h => hz (h ▸ le_refl w)
        simp only [bw, Pi.add_apply, Pi.single_eq_of_ne hne, zero_add, Finset.sum_apply, laurentAct]
        apply Finset.sum_eq_zero
        intro y hy
        have hy_lt : y < w := (Finset.mem_filter.mp hy).2
        have hnotle : ¬ (z ≤ y) := fun hle => hz (le_trans hle (le_of_lt hy_lt))
        rw [dif_pos hy_lt, hbLow_off y hy_lt z hnotle, laurentMul_zero_right]
      · intro z hz
        have hne : z ≠ w := ne_of_lt hz
        simp only [bw, Pi.add_apply, Pi.single_eq_of_ne hne, zero_add, Finset.sum_apply, laurentAct]
        apply isPosLaurent_sum
        intro y hy
        have hy_lt : y < w := (Finset.mem_filter.mp hy).2
        rw [dif_pos hy_lt]
        by_cases hzy : z ≤ y
        · by_cases heq : z = y
          · subst heq
            rw [hbLow_diag z hy_lt, laurentMul_one_right]
            exact isPosLaurent_posPart (c z)
          · exact isPosLaurent_mul (isPosLaurent_posPart (c y))
              (hbLow_pos y hy_lt z (lt_of_le_of_ne hzy heq))
        · rw [hbLow_off y hy_lt z hzy, laurentMul_zero_right]
          exact isPosLaurent_zero
      · simp only [bw]
        rw [S.bar_add, klBar_sum]
        have hHw : S.bar (Pi.single w laurentOne) = Pi.single w laurentOne + diff := by simp [diff]
        rw [hHw, hdiff_eq, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy_lt : y < w := (Finset.mem_filter.mp hy).2
        rw [S.bar_smul, dif_pos hy_lt, hbLow_bar y hy_lt, ← laurentAct_add_left]
        congr 1
        have hpos := posPart_sub_bar_of_skew (hskew y)
        calc c y + laurentBar (laurentPosPart (c y))
            = (laurentPosPart (c y) - laurentBar (laurentPosPart (c y))) +
                laurentBar (laurentPosPart (c y)) := congrArg (· + _) hpos.symm
          _ = laurentPosPart (c y) := sub_add_cancel _ _
    refine ⟨fun w hw =>
      if hlt : strictLowerCard w < n then bPrev w hlt
      else (hstep w (by omega)).choose, ?_⟩
    intro w hw
    dsimp only
    split_ifs with hlt
    · exact hbPrev w hlt
    · exact (hstep w (by omega)).choose_spec

lemma canonicalBasis_exists_unique (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W]
    (S : KLBarSystem W) :
    ∃! b : W → (W → Laurent), IsCanonicalBasis S b := by
  obtain ⟨bFun, hbFun⟩ := exists_canonicalBasis_up_to S (Fintype.card W + 1)
  have hlt : ∀ w : W, strictLowerCard w < Fintype.card W + 1 := fun w => by
    unfold strictLowerCard
    have hle : (Finset.univ.filter fun y : W => y < w).card ≤ Fintype.card W := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun y : W => y < w)
    omega
  refine ⟨fun w => bFun w (hlt w), fun w => hbFun w (hlt w), ?_⟩
  intro b' hb'
  exact canonicalBasis_unique S hb' (fun w => hbFun w (hlt w))

/-! ### Final Assembly -/

theorem main_proof : type_of% @OMA.S_mo_410202.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k V W _ _ _ _ _ u v
    exact monodromy_unit_iff u v
  · intro k _ P
    exact verdier_dual_monodromy_unit P
  · intro k _
    exact ic_simple_all k
  · intro k _
    exact jShriek_not_simple_and_dual_iso k
  · intro W _ _ _ S
    exact canonicalBasis_exists_unique W S

end OMA.P_mo_410202

theorem OMA.solution : type_of% @OMA.S_mo_410202.main :=
  OMA.P_mo_410202.main_proof
