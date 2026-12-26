import OMAStatements.S_mo_348592
import Mathlib

namespace OMA_Helpers
open Equiv OMA.S_mo_348592

theorem card_orb_le {α : Type} [Fintype α] (σ : Perm α) : Nat.card (Orb σ) ≤ Fintype.card α := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective

noncomputable def qe {α Q : Type} (σ : Perm α) (p : α → Q) (hp : Function.Surjective p)
    (h : ∀ x y, p x = p y ↔ σ.SameCycle x y) : Orb σ ≃ Q :=
  Equiv.ofBijective (Quotient.lift p (fun x y hxy => (h x y).2 hxy)) (by
    constructor
    · intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      intro hab
      exact Quotient.sound ((h _ _).1 hab)
    · intro q
      obtain ⟨x, rfl⟩ := hp q
      exact ⟨Quotient.mk _ x, rfl⟩)

theorem mult_eq {R : Type} [CommRing R] (f : ℕ → R) {α Q : Type} [Fintype α] [Fintype Q] (σ : Perm α)
    (p : α → Q) (hp : Function.Surjective p) (h : ∀ x y, p x = p y ↔ σ.SameCycle x y) :
    mult f σ = ∏ q : Q, f (Nat.card {x : α // p x = q}) := by
  classical
  unfold mult
  refine Fintype.prod_equiv (qe σ p hp h) _ _ ?_
  intro q
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro x
  rw [← (qe σ p hp h).apply_eq_iff_eq]
  rfl

theorem card_orb_eq {α Q : Type} (σ : Perm α)
    (p : α → Q) (hp : Function.Surjective p) (h : ∀ x y, p x = p y ↔ σ.SameCycle x y) :
    Nat.card (Orb σ) = Nat.card Q := Nat.card_congr (qe σ p hp h)

noncomputable def Fix {α : Type} (σ : Perm α) : Submodule ℚ (α → ℚ) :=
  LinearMap.range (LinearMap.funLeft ℚ ℚ (Quotient.mk _ : α → Orb σ))

theorem mem_fix {α : Type} (σ : Perm α) (v : α → ℚ) : v ∈ Fix σ ↔ ∀ x, v (σ x) = v x := by
  constructor
  · rintro ⟨w, rfl⟩ x
    have : (Quotient.mk _ (σ x) : Orb σ) = Quotient.mk _ x :=
      Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl σ x))
    simp only [LinearMap.funLeft_apply, this]
  · intro h
    have key : ∀ (k : ℤ) x, v ((σ ^ k) x) = v x := by
      intro k
      induction k using Int.induction_on with
      | zero => intro x; simp
      | succ i ih => intro x; rw [zpow_add_one, Perm.mul_apply, ih, h]
      | pred i ih =>
        intro x
        rw [zpow_sub_one, Perm.mul_apply, ih]
        have := h (σ⁻¹ x)
        rw [← this]; simp
    refine ⟨Quotient.lift v ?_, ?_⟩
    · rintro x y ⟨k, rfl⟩
      exact (key k x).symm
    · ext x; rfl

theorem finrank_fix {α : Type} [Fintype α] (σ : Perm α) :
    Module.finrank ℚ (Fix σ) = Nat.card (Orb σ) := by
  classical
  unfold Fix
  rw [LinearMap.finrank_range_of_inj (LinearMap.funLeft_injective_of_surjective _ _ _ Quotient.mk_surjective)]
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

theorem inf_le {α : Type} (σ τ : Perm α) : Fix σ ⊓ Fix τ ≤ Fix (σ * τ) := by
  rintro v ⟨h1, h2⟩
  rw [SetLike.mem_coe, mem_fix] at h1 h2
  rw [mem_fix]
  intro x
  rw [Perm.mul_apply, h1, h2]

theorem dim_ineq {α : Type} [Fintype α] (σ τ : Perm α) :
    Nat.card (Orb σ) + Nat.card (Orb τ) ≤ Fintype.card α + Module.finrank ℚ (Fix σ ⊓ Fix τ : Submodule ℚ (α → ℚ)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Fix σ) (Fix τ)
  have h2 := Submodule.finrank_le (Fix σ ⊔ Fix τ)
  rw [Module.finrank_fintype_fun_eq_card] at h2
  rw [finrank_fix, finrank_fix] at h
  omega

theorem len_mul_le {α : Type} [Fintype α] (σ τ : Perm α) : len (σ * τ) ≤ len σ + len τ := by
  have h := dim_ineq σ τ
  have h2 := Submodule.finrank_mono (inf_le σ τ)
  rw [finrank_fix] at h2
  have := card_orb_le σ
  have := card_orb_le τ
  have := card_orb_le (σ * τ)
  unfold len
  omega

theorem len_le {α : Type} [Fintype α] (π σ : Perm α) : len σ ≤ len π + len (π⁻¹ * σ) := by
  have := len_mul_le π (π⁻¹ * σ)
  rwa [mul_inv_cancel_left] at this

theorem geo {α : Type} [Fintype α] (π σ : Perm α) (h : len π + len (π⁻¹ * σ) = len σ) (x : α) :
    σ.SameCycle x (π x) := by
  classical
  have h1 := dim_ineq π (π⁻¹ * σ)
  have h2 := inf_le π (π⁻¹ * σ)
  rw [mul_inv_cancel_left] at h2
  have h3 : Fix π ⊓ Fix (π⁻¹ * σ) = Fix σ := by
    refine Submodule.eq_of_le_of_finrank_le h2 ?_
    rw [finrank_fix]
    have := card_orb_le π
    have := card_orb_le (π⁻¹ * σ)
    have := card_orb_le σ
    unfold len at h
    omega
  have h4 : (fun y => if σ.SameCycle x y then (1:ℚ) else 0) ∈ Fix σ := by
    rw [mem_fix]
    intro y
    simp only [Perm.sameCycle_apply_right]
  rw [← h3] at h4
  have h5 := (mem_fix _ _).1 h4.1 x
  by_contra hc
  simp [hc, Perm.SameCycle.refl] at h5

/-! transport -/

theorem sc_permCongr {α β : Type} (e : α ≃ β) (σ : Perm α) (x y : β) :
    (e.permCongr σ).SameCycle x y ↔ σ.SameCycle (e.symm x) (e.symm y) := by
  have : ∀ k : ℤ, (e.permCongr σ) ^ k = e.permCongr (σ ^ k) := fun k =>
    (map_zpow (e.permCongrHom) σ k).symm
  unfold Perm.SameCycle
  simp only [this, Equiv.permCongr_apply, Equiv.apply_eq_iff_eq_symm_apply]

theorem mult_congr {R : Type} [CommRing R] (f : ℕ → R) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Perm α) : mult f (e.permCongr σ) = mult f σ := by
  classical
  rw [mult_eq f (e.permCongr σ) (fun x => (Quotient.mk _ (e.symm x) : Orb σ))
    (Quotient.mk_surjective.comp e.symm.surjective)
    (fun x y => by rw [sc_permCongr]; exact Quotient.eq)]
  unfold mult
  refine Finset.prod_congr (by ext; simp) ?_
  intro q _
  congr 1
  exact Nat.card_congr (e.symm.subtypeEquiv (fun x => Iff.rfl))

theorem len_congr {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Perm α) : len (e.permCongr σ) = len σ := by
  unfold len
  rw [card_orb_eq (e.permCongr σ) (fun x => (Quotient.mk _ (e.symm x) : Orb σ))
    (Quotient.mk_surjective.comp e.symm.surjective)
    (fun x y => by rw [sc_permCongr]; exact Quotient.eq), Fintype.card_congr e]

theorem conv_congr {R : Type} [CommRing R] (f g : ℕ → R) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Perm α) :
    conv (mult f) (mult g) (e.permCongr σ) = conv (mult f) (mult g) σ := by
  classical
  unfold conv
  symm
  refine Fintype.sum_equiv e.permCongr _ _ ?_
  intro π
  have : (e.permCongr π)⁻¹ * e.permCongr σ = e.permCongr (π⁻¹ * σ) := by
    have := map_mul e.permCongrHom π⁻¹ σ
    rw [map_inv] at this
    exact this.symm
  rw [this]
  simp only [len_congr, mult_congr]

/-! sigma types -/

theorem sc_sigma {ι : Type} {A : ι → Type} (s : ∀ i, Perm (A i)) (i j : ι) (x : A i) (y : A j) :
    (Perm.sigmaCongrRight s).SameCycle ⟨i, x⟩ ⟨j, y⟩ ↔
      (⟨i, Quotient.mk _ x⟩ : Σ i, Orb (s i)) = ⟨j, Quotient.mk _ y⟩ := by
  have : ∀ k : ℤ, (Perm.sigmaCongrRight s) ^ k = Perm.sigmaCongrRight (s ^ k) := fun k =>
    (map_zpow (Perm.sigmaCongrRightHom A) s k).symm
  unfold Perm.SameCycle
  simp only [this]
  constructor
  · rintro ⟨k, hk⟩
    change (⟨i, (s i ^ k) x⟩ : Σ i, A i) = ⟨j, y⟩ at hk
    obtain rfl : i = j := congrArg Sigma.fst hk
    have hk := eq_of_heq (Sigma.mk.inj hk).2
    rw [Sigma.mk.injEq]
    exact ⟨rfl, heq_of_eq (Quotient.sound ⟨k, hk⟩)⟩
  · intro h
    obtain rfl : i = j := congrArg Sigma.fst h
    obtain ⟨k, hk⟩ := Quotient.exact (eq_of_heq (Sigma.mk.inj h).2)
    refine ⟨k, ?_⟩
    change (⟨i, (s i ^ k) x⟩ : Σ i, A i) = ⟨i, y⟩
    rw [hk]

def sp {ι : Type} {A : ι → Type} (s : ∀ i, Perm (A i)) (x : Σ i, A i) : Σ i, Orb (s i) :=
  ⟨x.1, Quotient.mk _ x.2⟩

theorem sp_surj {ι : Type} {A : ι → Type} (s : ∀ i, Perm (A i)) : Function.Surjective (sp s) := by
  rintro ⟨i, q⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  exact ⟨⟨i, x⟩, rfl⟩

theorem mult_sigma {R : Type} [CommRing R] (f : ℕ → R) {ι : Type} [Fintype ι] {A : ι → Type}
    [∀ i, Fintype (A i)] (s : ∀ i, Perm (A i)) :
    mult f (Perm.sigmaCongrRight s) = ∏ i, mult f (s i) := by
  classical
  rw [mult_eq f _ (sp s) (sp_surj s) (fun x y => (sc_sigma s x.1 y.1 x.2 y.2).symm),
    Fintype.prod_sigma]
  unfold mult
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Finset.prod_congr (by ext; simp) fun q _ => ?_
  congr 1
  symm
  refine Nat.card_eq_of_bijective
    (fun a : {x : A i // (Quotient.mk _ x : Orb (s i)) = q} =>
      (⟨⟨i, a.1⟩, by unfold sp; rw [a.2]⟩ : {x : Σ i, A i // sp s x = ⟨i, q⟩})) ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h := congrArg Subtype.val h
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj h).2)
  · rintro ⟨⟨j, b⟩, hb⟩
    obtain rfl : j = i := congrArg Sigma.fst hb
    exact ⟨⟨b, eq_of_heq (Sigma.mk.inj hb).2⟩, rfl⟩

theorem len_sigma {ι : Type} [Fintype ι] {A : ι → Type}
    [∀ i, Fintype (A i)] (s : ∀ i, Perm (A i)) :
    len (Perm.sigmaCongrRight s) = ∑ i, len (s i) := by
  classical
  unfold len
  rw [card_orb_eq _ (sp s) (sp_surj s) (fun x y => (sc_sigma s x.1 y.1 x.2 y.2).symm),
    Nat.card_sigma, Fintype.card_sigma, Finset.sum_tsub_distrib]
  intro i _
  exact card_orb_le _

theorem exists_sigma {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)]
    (π : Perm (Σ i, A i)) (h : ∀ x, (π x).1 = x.1) :
    ∃ s : ∀ i, Perm (A i), Perm.sigmaCongrRight s = π := by
  have : ∀ i (a : A i), ∃ b : A i, π ⟨i, a⟩ = ⟨i, b⟩ := by
    intro i a
    have := h ⟨i, a⟩
    generalize π ⟨i, a⟩ = z at this
    obtain ⟨j, b⟩ := z
    obtain rfl : j = i := this
    exact ⟨b, rfl⟩
  choose t ht using this
  have inj : ∀ i, Function.Injective (t i) := by
    intro i a b hab
    have : π ⟨i, a⟩ = π ⟨i, b⟩ := by rw [ht, ht, hab]
    exact eq_of_heq (Sigma.mk.inj (π.injective this)).2
  refine ⟨fun i => Equiv.ofBijective (t i) (Finite.injective_iff_bijective.1 (inj i)), ?_⟩
  ext1 ⟨i, a⟩
  rw [ht]
  rfl

theorem conv_sigma {R : Type} [CommRing R] (f g : ℕ → R) {ι : Type} [Fintype ι] {A : ι → Type}
    [∀ i, Fintype (A i)] (s : ∀ i, Perm (A i)) :
    conv (mult f) (mult g) (Perm.sigmaCongrRight s) = ∏ i, conv (mult f) (mult g) (s i) := by
  classical
  unfold conv
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  symm
  refine Eq.trans ?_ (Eq.trans (Fintype.sum_of_injective (fun t : ∀ i, Perm (A i) => Perm.sigmaCongrRight t)
    (Perm.sigmaCongrRightHom_injective (β := A)) (fun t => ∏ i, if len (t i) + len ((t i)⁻¹ * s i) = len (s i) then
      mult f (t i) * mult g ((t i)⁻¹ * s i) else 0)
    (fun π => if len π + len (π⁻¹ * Perm.sigmaCongrRight s) = len (Perm.sigmaCongrRight s) then
      mult f π * mult g (π⁻¹ * Perm.sigmaCongrRight s) else 0) ?_ ?_) ?_)
  · refine Finset.sum_congr (by ext; simp) fun t _ => ?_
    rfl
  · intro π hπ
    rw [if_neg]
    intro hl
    apply hπ
    obtain ⟨t, ht⟩ := exists_sigma π (fun x => by
      have := geo π _ hl x
      have := (sc_sigma s x.1 (π x).1 x.2 (π x).2).1 this
      exact (congrArg Sigma.fst this).symm)
    exact ⟨t, ht⟩
  · intro t
    have e : (Perm.sigmaCongrRight t)⁻¹ * Perm.sigmaCongrRight s
        = Perm.sigmaCongrRight (fun i => (t i)⁻¹ * s i) := rfl
    rw [e, len_sigma, len_sigma, len_sigma, mult_sigma, mult_sigma, ← Finset.sum_add_distrib,
      ← Finset.prod_mul_distrib]
    by_cases h : ∀ i, len (t i) + len ((t i)⁻¹ * s i) = len (s i)
    · rw [if_pos (Finset.sum_congr rfl fun i _ => h i)]
      exact Finset.prod_congr rfl fun i _ => if_pos (h i)
    · rw [if_neg]
      · obtain ⟨i, hi⟩ := not_forall.1 h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      · intro hs
        apply h
        intro i
        exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => len_le (t i) (s i))).1 hs.symm i
          (Finset.mem_univ i)).symm
  · refine Finset.sum_congr (by ext; simp) fun t _ => rfl

/-! transitive permutations -/

theorem trans_conj {β : Type} [Fintype β] [Nonempty β] (σ : Perm β) (h : ∀ x y, σ.SameCycle x y) :
    ∃ e : β ≃ Fin (Fintype.card β), e.permCongr σ = finRotate _ := by
  classical
  let e0 := Fintype.equivFin β
  have h0 : ∀ x y, (e0.permCongr σ).SameCycle x y := fun x y => (sc_permCongr _ _ _ _).2 (h _ _)
  have hpos : 0 < Fintype.card β := Fintype.card_pos
  suffices H : ∀ n, 0 < n → ∀ τ : Perm (Fin n), (∀ x y, τ.SameCycle x y) → IsConj τ (finRotate n) by
    obtain ⟨c, hc⟩ := isConj_iff.1 (H _ hpos _ h0)
    refine ⟨e0.trans c, ?_⟩
    rw [← hc]
    ext x
    simp [Equiv.permCongr_apply]
  intro n hn τ hτ
  obtain _ | _ | n := n
  · omega
  · haveI : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
    rw [Subsingleton.elim τ (finRotate _)]
  · have hne : ∀ x, τ x ≠ x := by
      intro x hx
      obtain ⟨y, hy⟩ := exists_ne x
      exact hy ((hτ x y).eq_of_left hx).symm
    have hc : τ.IsCycle := ⟨0, hne 0, fun y _ => hτ 0 y⟩
    rw [Perm.isConj_iff_cycleType_eq, hc.cycleType, cycleType_finRotate]
    have : τ.support = Finset.univ := by ext x; simp [hne x]
    rw [this]; simp

theorem conv_trans {R : Type} [CommRing R] (f g : ℕ → R) {β : Type} [Fintype β] [Nonempty β]
    (σ : Perm β) (h : ∀ x y, σ.SameCycle x y) :
    conv (mult f) (mult g) σ = star f g (Nat.card β) := by
  obtain ⟨e, he⟩ := trans_conj σ h
  rw [← conv_congr f g e σ, he, Nat.card_eq_fintype_card]
  rfl

theorem conv_mult {R : Type} [CommRing R] (f g : ℕ → R) {α : Type} [Fintype α] (σ : Perm α) :
    conv (mult f) (mult g) σ = mult (star f g) σ := by
  classical
  let e := (Equiv.sigmaFiberEquiv (Quotient.mk _ : α → Orb σ)).symm
  have he : ∀ x, (e.symm x) = x.2.1 := fun x => rfl
  have he1 : ∀ a, (e a).1 = Quotient.mk _ a := fun x => rfl
  obtain ⟨s, hs⟩ := exists_sigma (e.permCongr σ) (fun x => by
    rw [Equiv.permCongr_apply, he1, he]
    exact (Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl σ _))).trans x.2.2)
  rw [← conv_congr f g e σ, ← hs, conv_sigma]
  unfold mult
  refine Finset.prod_congr (by ext; simp) fun q _ => ?_
  obtain ⟨a, ha⟩ := Quotient.mk_surjective q
  haveI : Nonempty {x : α // (Quotient.mk _ x : Orb σ) = q} := ⟨⟨a, ha⟩⟩
  refine conv_trans f g (s q) ?_
  intro x y
  have h1 : (e.permCongr σ).SameCycle ⟨q, x⟩ ⟨q, y⟩ := by
    rw [sc_permCongr, he, he]
    exact Quotient.exact (x.2.trans y.2.symm)
  rw [← hs, sc_sigma] at h1
  exact Quotient.exact (eq_of_heq (Sigma.mk.inj h1).2)

theorem conv_assoc {R : Type} [CommRing R] {α : Type} [Fintype α] (F G H : Perm α → R) (σ : Perm α) :
    conv (conv F G) H σ = conv F (conv G H) σ := by
  classical
  have L : conv (conv F G) H σ = ∑ π : Perm α, ∑ ρ : Perm α,
      if len ρ + len (ρ⁻¹ * π) + len (π⁻¹ * σ) = len σ then F ρ * G (ρ⁻¹ * π) * H (π⁻¹ * σ) else 0 := by
    unfold conv
    refine Finset.sum_congr (by ext; simp) fun π _ => ?_
    have h1 := len_le π σ
    split_ifs with h
    · rw [Finset.sum_mul]
      refine Finset.sum_congr (by ext; simp) fun ρ _ => ?_
      rw [ite_mul, zero_mul]
      refine if_congr ?_ rfl rfl
      omega
    · symm
      refine Finset.sum_eq_zero fun ρ _ => if_neg ?_
      have h2 := len_le ρ π
      omega
  have M : conv F (conv G H) σ = ∑ ρ : Perm α, ∑ π : Perm α,
      if len ρ + len (ρ⁻¹ * π) + len (π⁻¹ * σ) = len σ then F ρ * G (ρ⁻¹ * π) * H (π⁻¹ * σ) else 0 := by
    unfold conv
    refine Finset.sum_congr (by ext; simp) fun ρ _ => ?_
    have h1 := len_le ρ σ
    have e : ∀ π : Perm α, (ρ⁻¹ * π)⁻¹ * (ρ⁻¹ * σ) = π⁻¹ * σ := fun π => by group
    split_ifs with h
    · rw [Finset.mul_sum]
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft ρ⁻¹) _ _ fun π => ?_
      change _ = F ρ * (if len (ρ⁻¹ * π) + len ((ρ⁻¹ * π)⁻¹ * (ρ⁻¹ * σ)) = len (ρ⁻¹ * σ) then
        G (ρ⁻¹ * π) * H ((ρ⁻¹ * π)⁻¹ * (ρ⁻¹ * σ)) else 0)
      rw [e, mul_ite, mul_zero, mul_assoc]
      refine if_congr ?_ rfl rfl
      omega
    · symm
      refine Finset.sum_eq_zero fun π _ => if_neg ?_
      have h2 := len_le (ρ⁻¹ * π) (ρ⁻¹ * σ)
      rw [e] at h2
      omega
  rw [L, M, Finset.sum_comm]

theorem conv_comm {R : Type} [CommRing R] (f g : ℕ → R) {α : Type} [Fintype α] (σ : Perm α) :
    conv (mult f) (mult g) σ = conv (mult g) (mult f) σ := by
  classical
  unfold conv
  refine Fintype.sum_equiv ((Equiv.inv (Perm α)).trans (Equiv.mulRight σ)) _ _ fun π => ?_
  have e : (π⁻¹ * σ)⁻¹ * σ = (σ⁻¹ : Perm α).permCongr π := by
    ext x; simp [Equiv.permCongr_apply, Perm.mul_apply]
  change _ = if len (π⁻¹ * σ) + len ((π⁻¹ * σ)⁻¹ * σ) = _ then mult g (π⁻¹ * σ) * mult f ((π⁻¹ * σ)⁻¹ * σ) else 0
  rw [e, len_congr, mult_congr, add_comm, mul_comm]

/-! values -/

theorem mult_one {R : Type} [CommRing R] (f : ℕ → R) {α : Type} [Fintype α] :
    mult f (1 : Perm α) = f 1 ^ Fintype.card α := by
  classical
  rw [mult_eq f 1 id Function.surjective_id (fun x y => by simp)]
  simp

theorem len_one {α : Type} [Fintype α] : len (1 : Perm α) = 0 := by
  unfold len
  rw [card_orb_eq 1 id Function.surjective_id (fun x y => by simp)]
  simp

theorem finRotate_trans (n : ℕ) (x y : Fin n) : (finRotate n).SameCycle x y := by
  obtain _ | _ | n := n
  · exact x.elim0
  · haveI : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
    rw [Subsingleton.elim x y]
  · refine isCycle_finRotate.sameCycle ?_ ?_ <;>
    · rw [← Perm.mem_support, support_finRotate]; simp

theorem mult_rot {R : Type} [CommRing R] (f : ℕ → R) (hf : f 0 = 1) (n : ℕ) :
    mult f (finRotate n) = f n := by
  obtain _ | n := n
  · rw [Subsingleton.elim (finRotate 0) 1, mult_one, hf]; simp
  · rw [mult_eq f (finRotate (n+1)) (fun _ => ()) (fun _ => ⟨0, rfl⟩)
      (fun x y => by simp [finRotate_trans])]
    simp

theorem small {α : Type} [Fintype α] (σ : Perm α) (h : ∀ x : α, Nat.card {y : α // (Quotient.mk _ y : Orb σ) = Quotient.mk _ x} ≤ 1) : σ = 1 := by
  ext x
  have := (Finite.card_le_one_iff_subsingleton).1 (h x)
  have := @Subsingleton.elim _ this ⟨σ x, Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl σ _))⟩ ⟨x, rfl⟩
  exact congrArg Subtype.val this

theorem mult_unit {R : Type} [CommRing R] {α : Type} [Fintype α] (σ : Perm α) (h : σ ≠ 1) :
    mult (unit R) σ = 0 := by
  classical
  have : ∃ x : α, ¬ Nat.card {y : α // (Quotient.mk _ y : Orb σ) = Quotient.mk _ x} ≤ 1 := by
    by_contra hc
    exact h (small σ fun x => not_not.1 fun hx => hc ⟨x, hx⟩)
  obtain ⟨x, hx⟩ := this
  unfold mult
  exact Finset.prod_eq_zero (Finset.mem_univ (Quotient.mk _ x)) (if_neg hx)

theorem star_unit {R : Type} [CommRing R] (f : ℕ → R) (hf : f 0 = 1) : star f (unit R) = f := by
  classical
  funext n
  unfold OMA.S_mo_348592.star conv
  rw [Finset.sum_eq_single (finRotate n)]
  · rw [inv_mul_cancel, len_one, if_pos (by simp), mult_rot f hf, mult_one]
    simp [unit]
  · intro π _ hπ
    rw [mult_unit, mul_zero, ite_self]
    intro h
    exact hπ (inv_mul_eq_one.1 h)
  · simp

theorem star_sub {R : Type} [CommRing R] (f g : ℕ → R) (n : ℕ) (hn : n ≤ 1) :
    star f g n = f 1 ^ n * g 1 ^ n := by
  classical
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  unfold OMA.S_mo_348592.star conv
  rw [Finset.sum_eq_single 1 (fun π _ h => (h (Subsingleton.elim _ _)).elim) (by simp),
    Subsingleton.elim (1⁻¹ * finRotate n) 1, Subsingleton.elim (finRotate n) 1, len_one, if_pos rfl,
    mult_one, mult_one]
  simp

/-- an orbit of full size forces maximal length -/
theorem mult_lt {R : Type} [CommRing R] (g g' : ℕ → R) (n : ℕ) (h : ∀ k < n, g k = g' k)
    (π : Perm (Fin n)) (hπ : π ≠ 1) (hl : len π + len (π⁻¹ * finRotate n) = len (finRotate n)) :
    mult g (π⁻¹ * finRotate n) = mult g' (π⁻¹ * finRotate n) := by
  classical
  unfold mult
  refine Finset.prod_congr rfl fun q _ => ?_
  apply h
  by_contra hc
  have hc := not_lt.1 hc
  generalize π⁻¹ * finRotate n = τ at *
  obtain ⟨a, ha⟩ := Quotient.mk_surjective q
  have hall : ∀ x : Fin n, (Quotient.mk _ x : Orb τ) = q := by
    intro x
    by_contra hx
    have := Fintype.card_subtype_lt (p := fun x : Fin n => (Quotient.mk _ x : Orb τ) = q) hx
    rw [Nat.card_eq_fintype_card] at hc
    simp only [Fintype.card_fin] at this
    omega
  have h1 : Nat.card (Orb τ) = 1 := by
    rw [card_orb_eq τ (fun _ => ()) (fun _ => ⟨a, rfl⟩)
      (fun x y => by simp only [true_iff]; exact Quotient.exact ((hall x).trans (hall y).symm))]
    simp
  have h2 : Nat.card (Orb (finRotate n)) = 1 := by
    rw [card_orb_eq (finRotate n) (fun _ => ()) (fun _ => ⟨a, rfl⟩)
      (fun x y => by simp [finRotate_trans])]
    simp
  have h3 : len π = 0 := by
    unfold len at hl ⊢
    omega
  apply hπ
  apply small
  intro x
  have h4 : Fintype.card (Fin n) = Nat.card (Orb π) := by
    have := card_orb_le π
    unfold len at h3
    omega
  have hb : Function.Bijective (Quotient.mk _ : Fin n → Orb π) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨Quotient.mk_surjective, by rw [h4, Nat.card_eq_fintype_card]⟩
  rw [Finite.card_le_one_iff_subsingleton]
  exact ⟨fun u v => Subtype.ext (hb.1 (u.2.trans v.2.symm))⟩

open Classical in
noncomputable def invc {R : Type} [CommRing R] (f : ℕ → R) (n : ℕ) : R :=
  unit R n - ∑ π : Perm (Fin n), if π ≠ 1 ∧ len π + len (π⁻¹ * finRotate n) = len (finRotate n) then
    mult f π * mult (fun k => if h : k < n then invc f k else 0) (π⁻¹ * finRotate n) else 0
termination_by n

theorem inv_ex {R : Type} [CommRing R] (f : ℕ → R) (hf : IsChar f) :
    ∃ g : ℕ → R, IsChar g ∧ star f g = unit R := by
  classical
  have small1 : ∀ n ≤ 1, invc f n = 1 := by
    intro n hn
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
    rw [invc, Finset.sum_eq_zero]
    · simp [unit, hn]
    · intro π _
      rw [if_neg]
      intro h
      exact h.1 (Subsingleton.elim _ _)
  have h0 := small1 0 (by omega)
  refine ⟨invc f, ⟨h0, small1 1 le_rfl⟩, ?_⟩
  funext n
  have key := invc.eq_1 f n
  have split : ∀ F : Perm (Fin n) → R, ∑ π, F π = F 1 + ∑ π ∈ Finset.univ.erase 1, F π :=
    fun F => (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have : star f (invc f) n = invc f n + ∑ π : Perm (Fin n), if π ≠ 1 ∧ len π + len (π⁻¹ * finRotate n) = len (finRotate n) then
    mult f π * mult (fun k => if h : k < n then invc f k else 0) (π⁻¹ * finRotate n) else 0 := by
    unfold OMA.S_mo_348592.star conv
    refine Eq.trans ?_ ((split (fun π => if len π + len (π⁻¹ * finRotate n) = len (finRotate n) then
      mult f π * mult (invc f) (π⁻¹ * finRotate n) else 0)).trans ?_)
    · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    refine congrArg₂ (fun a b : R => a + b) ?_ ?_
    · beta_reduce
      rw [inv_one, one_mul, len_one, if_pos (by simp), mult_one, mult_rot _ h0, hf.2]
      simp
    · refine Eq.trans ?_ (Finset.sum_erase Finset.univ (a := (1 : Perm (Fin n))) ?_)
      · refine Finset.sum_congr rfl fun π hπ => ?_
        have hπ : π ≠ 1 := (Finset.mem_erase.1 hπ).1
        by_cases hl : len π + len (π⁻¹ * finRotate n) = len (finRotate n)
        · rw [if_pos hl, if_pos ⟨hπ, hl⟩, mult_lt _ _ n _ π hπ hl]
          intro k hk
          simp [hk]
        · rw [if_neg hl, if_neg (fun h => hl h.2)]
      · exact if_neg (fun h => h.1 rfl)
  rw [this]
  nth_rewrite 1 [key]
  convert sub_add_cancel _ _

end OMA_Helpers

open OMA.S_mo_348592 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_348592.main := by
  intro R _
  refine ⟨fun f g α _ σ => conv_mult f g σ, ?_, ?_, ?_, ⟨⟨by simp [unit], by simp [unit]⟩, fun f hf => star_unit f hf.1⟩,
    fun f hf => inv_ex f hf⟩
  · intro f g h
    funext n
    have e1 : (mult (star f g) : Equiv.Perm (Fin n) → R) = conv (mult f) (mult g) :=
      funext fun σ => (conv_mult f g σ).symm
    have e2 : (mult (star g h) : Equiv.Perm (Fin n) → R) = conv (mult g) (mult h) :=
      funext fun σ => (conv_mult g h σ).symm
    change conv (mult (star f g)) (mult h) (finRotate n) = conv (mult f) (mult (star g h)) (finRotate n)
    rw [e1, e2, conv_assoc]
  · intro f g
    funext n
    exact conv_comm f g _
  · intro f g hf hg
    constructor
    · rw [star_sub f g 0 (by omega)]; simp
    · rw [star_sub f g 1 le_rfl, hf.2, hg.2]; simp
