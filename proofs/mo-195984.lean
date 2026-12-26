import OMAStatements.S_mo_195984
import Mathlib

open Cardinal FirstOrder OMA.S_mo_195984

universe u

namespace OMA_Helpers

theorem exD {B : Type u} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hB : #B = Order.succ c) :
    ∃ D : B → Set B, (∀ x, #(D x) ≤ c) ∧ ∀ x y, x ∈ D y ∨ y ∈ D x := by
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq B
  refine ⟨fun x => insert x {y | r y x}, fun x => ?_, fun x y => ?_⟩
  · have h1 : #{y | r y x} ≤ c := by
      rw [← Order.lt_succ_iff, ← hB]
      exact (Ordinal.card_typein (r := r) x).symm.trans_lt (Cardinal.card_typein_lt x hr)
    refine (Cardinal.mk_insert_le).trans ?_
    exact Cardinal.add_le_of_le hc h1 (one_le_aleph0.trans hc)
  · rcases trichotomous_of r x y with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem bound {B : Type u} {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (D : B → Set B)
    (h1 : ∀ x, #(D x) ≤ c) (h2 : ∀ x y, x ∈ D y ∨ y ∈ D x) (S : Set B) (hS : #S = Order.succ c)
    (T : Set B) (hT : #T ≤ c) : ∃ s ∈ S, ∀ t ∈ T, t ∈ D s := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ ⋃ t ∈ T, D t := by
    intro s hs
    obtain ⟨t, ht, hts⟩ := hcon s hs
    exact Set.mem_biUnion ht ((h2 t s).resolve_left hts)
  have h3 : #S ≤ c := by
    refine (Cardinal.mk_le_mk_of_subset hsub).trans ((Cardinal.mk_biUnion_le _ _).trans ?_)
    refine (mul_le_mul' hT (ciSup_le' fun x => h1 _)).trans (Cardinal.mul_eq_self hc).le
  rw [hS] at h3
  exact absurd (Order.lt_succ c) (not_lt.mpr h3)

/-- one unary function -/
def L1 : FirstOrder.Language.{0, 0} := ⟨fun n => PLift (n = 1), fun _ => Empty⟩

def L2 (L : FirstOrder.Language.{0, 0}) : FirstOrder.Language.{0, 0} :=
  ⟨fun n => L.Functions n ⊕ (Bool × PLift (n = 2)), fun _ => Empty⟩

theorem not_finite {κ : Cardinal.{u}} (h : IsJonsson κ) : ℵ₀ ≤ κ := by
  by_contra hk
  push Not at hk
  let st : L1.Structure κ.out :=
    ⟨fun {n} (f : PLift (n = 1)) v => v (Fin.cast f.down.symm 0), fun f => nomatch f⟩
  obtain ⟨S, h1, h2⟩ := h κ.out (mk_out κ) L1 (fun n => by unfold L1; dsimp; infer_instance) st
  have hf : Finite κ.out := by rw [← Cardinal.lt_aleph0_iff_finite, mk_out]; exact hk
  apply h1
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ (Set.toFinite _)
  rw [Set.ncard_def, Set.ncard_def, Set.encard, Set.encard, ENat.card, ENat.card, h2]
  simp

theorem not_aleph0 : ¬ IsJonsson (ℵ₀ : Cardinal.{u}) := by
  intro h
  let st : L1.Structure (ULift.{u} ℕ) :=
    ⟨fun {n} (f : PLift (n = 1)) v => ⟨(v (Fin.cast f.down.symm 0)).down - 1⟩, fun f => nomatch f⟩
  obtain ⟨S, h1, h2⟩ := h (ULift.{u} ℕ) (by simp) L1
    (fun n => by unfold L1; dsimp; infer_instance) st
  have hcl : ∀ m : ℕ, (⟨m⟩ : ULift.{u} ℕ) ∈ S → (⟨m - 1⟩ : ULift.{u} ℕ) ∈ S := by
    intro m hm
    exact S.fun_mem (n := 1) (PLift.up rfl : PLift (1 = 1)) (fun _ => ⟨m⟩) (fun _ => hm)
  have hdown : ∀ k m : ℕ, (⟨m⟩ : ULift.{u} ℕ) ∈ S → (⟨m - k⟩ : ULift.{u} ℕ) ∈ S := by
    intro k
    induction k with
    | zero => intro m hm; exact hm
    | succ k ih => intro m hm; exact hcl _ (ih m hm)
  apply h1
  rw [Set.eq_univ_iff_forall]
  rintro ⟨n⟩
  by_contra hn
  have hsub : (S : Set (ULift.{u} ℕ)) ⊆ ULift.up '' Set.Iio n := by
    rintro ⟨m⟩ hm
    refine ⟨m, ?_, rfl⟩
    by_contra hmn
    have hmn : n ≤ m := by simpa using hmn
    apply hn
    have := hdown (m - n) m hm
    rwa [Nat.sub_sub_self hmn] at this
  have hfin : (S : Set (ULift.{u} ℕ)).Finite := ((Set.finite_Iio n).image _).subset hsub
  have := hfin.lt_aleph0
  rw [h2] at this
  exact lt_irrefl _ this

theorem gt_aleph0 {κ : Cardinal.{u}} (h : IsJonsson κ) : ℵ₀ < κ :=
  lt_of_le_of_ne (not_finite h) (fun e => not_aleph0 (e ▸ h))

theorem down (c : Cardinal.{u}) (h : IsJonsson (Order.succ c)) : IsJonsson c := by
  classical
  have hc : ℵ₀ ≤ c := Order.lt_succ_iff.mp (gt_aleph0 h)
  intro A hA L hL stA
  obtain ⟨B, hB⟩ : ∃ B : Type u, #B = Order.succ c := ⟨_, mk_out _⟩
  have : Infinite A := by rw [Cardinal.infinite_iff, hA]; exact hc
  obtain ⟨a0⟩ : Nonempty A := inferInstance
  obtain ⟨i⟩ : Nonempty (A ↪ B) := by
    change #A ≤ #B
    rw [hA, hB]; exact Order.le_succ c
  obtain ⟨D, h1, h2⟩ := exD hc hB
  have hf : ∀ x, ∃ f : B → A, Set.InjOn f (D x) := by
    intro x
    obtain ⟨e⟩ : Nonempty (D x ↪ A) := by
      change #(D x) ≤ #A
      rw [hA]; exact h1 x
    refine ⟨fun b => if hb : b ∈ D x then e ⟨b, hb⟩ else a0, fun b hb b' hb' he => ?_⟩
    simp only [hb, hb', dif_pos] at he
    exact congrArg Subtype.val (e.injective he)
  have hg : ∀ x, ∃ g : A → B, D x ⊆ Set.range g := by
    intro x
    obtain ⟨f, hf⟩ := hf x
    refine ⟨fun a => if ha : ∃ b ∈ D x, f b = a then ha.choose else x, fun b hb => ⟨f b, ?_⟩⟩
    have ha : ∃ b' ∈ D x, f b' = f b := ⟨b, hb, rfl⟩
    simp only [dif_pos ha]
    exact hf ha.choose_spec.1 hb ha.choose_spec.2
  choose f hf using hf
  choose g hg using hg
  let st : (L2 L).Structure B :=
    ⟨fun {n} (q : L.Functions n ⊕ (Bool × PLift (n = 2))) v => match q with
      | .inl q => if hw : ∃ w : Fin n → A, v = i ∘ w then
          i (Language.Structure.funMap q hw.choose) else i a0
      | .inr (true, p) => i (f (v (Fin.cast p.down.symm 0)) (v (Fin.cast p.down.symm 1)))
      | .inr (false, p) => Function.extend i (g (v (Fin.cast p.down.symm 0))) id
          (v (Fin.cast p.down.symm 1)),
      fun f => nomatch f⟩
  obtain ⟨S, hS1, hS2⟩ := h B hB (L2 L) (fun n => by unfold L2; dsimp; infer_instance) st
  have hF : ∀ x ∈ S, ∀ y ∈ S, i (f x y) ∈ S := by
    intro x hx y hy
    exact S.fun_mem (n := 2) (Sum.inr (true, ⟨rfl⟩) : L.Functions 2 ⊕ (Bool × PLift (2 = 2)))
      ![x, y] (fun j => by fin_cases j <;> assumption)
  have hG : ∀ x ∈ S, ∀ a, i a ∈ S → g x a ∈ S := by
    intro x hx a hy
    have := S.fun_mem (n := 2) (Sum.inr (false, ⟨rfl⟩) : L.Functions 2 ⊕ (Bool × PLift (2 = 2)))
      ![x, i a] (fun j => by fin_cases j <;> assumption)
    have h' : Function.extend i (g x) id (i a) ∈ S := this
    rwa [i.injective.extend_apply] at h'
  refine ⟨⟨{a | i a ∈ S}, ?_⟩, ?_, ?_⟩
  · intro n q w hw
    have := S.fun_mem (n := n) (Sum.inl q : L.Functions n ⊕ (Bool × PLift (n = 2)))
      (i ∘ w) hw
    have h' : (if hw : ∃ w' : Fin n → A, i ∘ w = i ∘ w' then
          i (Language.Structure.funMap q hw.choose) else i a0) ∈ S := this
    have hex : ∃ w' : Fin n → A, i ∘ w = i ∘ w' := ⟨w, rfl⟩
    rw [dif_pos hex] at h'
    have he : hex.choose = w := (i.injective.comp_left hex.choose_spec).symm
    rwa [he] at h'
  · intro hu
    have hu' : ∀ a, i a ∈ S := fun a => (Set.eq_univ_iff_forall.mp hu a)
    apply hS1
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨s, hs, hy⟩ := bound hc D h1 h2 S hS2 {y}
      (by rw [Cardinal.mk_singleton]; exact one_le_aleph0.trans hc)
    obtain ⟨a, rfl⟩ := hg s (hy y rfl)
    exact hG s hs a (hu' a)
  · apply le_antisymm
    · rw [← hA]; exact Cardinal.mk_set_le _
    · obtain ⟨S0, hS0, hcard⟩ := Cardinal.le_mk_iff_exists_subset.mp
        ((Order.le_succ c).trans hS2.ge)
      obtain ⟨s, hs, hy⟩ := bound hc D h1 h2 S hS2 S0 hcard.le
      rw [← hcard]
      refine Cardinal.mk_le_of_injective
        (f := fun b : S0 => (⟨f s b, hF s hs b (hS0 b.2)⟩ : {a | i a ∈ S})) ?_
      intro b b' he
      exact Subtype.ext (hf s (hy _ b.2) (hy _ b'.2) (congrArg Subtype.val he))

theorem cases {κ : Cardinal.{u}} (h : ℵ₀ < κ) (hf : ¬ IsAlephFixedPoint κ) :
    (∃ ν, κ = Order.succ ν) ∨ (κ.IsSingular ∧ κ < ℵ_ κ.ord) := by
  have hlt : κ < ℵ_ κ.ord := lt_of_le_of_ne (le_aleph_ord κ) (fun e => hf e.symm)
  obtain ⟨o, rfl⟩ := mem_range_aleph_iff.mpr h.le
  rcases Ordinal.zero_or_succ_or_isSuccLimit o with rfl | ⟨a, rfl⟩ | ho
  · simp at h
  · left; exact ⟨ℵ_ a, by simp⟩
  · right
    refine ⟨⟨h.le, ?_⟩, hlt⟩
    have h3 : o < (ℵ_ o).ord := aleph_lt_aleph.mp hlt
    rw [ord_aleph, Ordinal.cof_omega ho]
    exact ((Ordinal.cof_le_card o).trans_lt (Cardinal.lt_ord.mp h3)).ne

theorem ex_star (κ : Cardinal.{u}) : IsJonsson κ →
    (∀ μ : Cardinal.{u}, IsAlephFixedPoint μ → ∀ n : ℕ, κ ≠ Order.succ^[n] μ) →
    ∃ κ : Cardinal.{u}, Star κ := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro hj hn
    rcases cases (gt_aleph0 hj) (fun hf => hn κ hf 0 rfl) with ⟨ν, rfl⟩ | ⟨h1, h2⟩
    · refine ih ν (Order.lt_succ ν) (down ν hj) fun μ hμ n e => hn μ hμ (n + 1) ?_
      rw [Function.iterate_succ_apply', ← e]
    · exact ⟨κ, h1, hj, h2⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_195984.main := by
  refine ⟨⟨?_, ?_⟩, down, ?_, ?_⟩
  · rintro ⟨κ, h1, h2, h3⟩
    refine ⟨κ, h2, fun μ hμ n e => ?_⟩
    cases n with
    | zero =>
      simp only [Function.iterate_zero, id] at e
      subst e
      exact h3.ne hμ.symm
    | succ n =>
      have h0 : ℵ₀ ≤ Order.succ^[n] μ := by
        have hm : ℵ₀ ≤ μ := by
          have := aleph0_le_aleph μ.ord
          rwa [hμ] at this
        exact hm.trans (Order.le_succ_iterate n μ)
      rw [Function.iterate_succ_apply'] at e
      subst e
      exact h1.2 (isRegular_succ h0).cof_ord
  · rintro ⟨κ, h1, h2⟩
    exact ex_star κ h1 h2
  · intro κ hj hmin
    by_cases hf : IsAlephFixedPoint κ
    · exact Or.inr hf
    · rcases OMA_Helpers.cases (gt_aleph0 hj) hf with ⟨ν, rfl⟩ | ⟨h1, h2⟩
      · exact absurd (down ν hj) (hmin ν (Order.lt_succ ν))
      · exact Or.inl ⟨h1, hj, h2⟩
  · intro n
    induction n with
    | zero => simpa using not_aleph0
    | succ n ih =>
      intro h
      apply ih
      apply down
      simpa using h
