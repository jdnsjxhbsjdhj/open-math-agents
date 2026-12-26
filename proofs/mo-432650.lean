import OMAStatements.S_mo_432650
import Mathlib

open OMA.S_mo_432650

namespace W432650

variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]

lemma mulA (ρ : Representation K G V) (g h : G) (x : V) : ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul]; rfl

lemma d1_cons (ρ : Representation K G V) (b : Block G) (L : List (Block G))
    (z : Fin (b :: L).length → V × V) :
    d1 ρ (b :: L) z = b.d1 ρ (z (0 : Fin (L.length + 1))) +
      ρ b.word (d1 ρ L (fun i => z (Fin.succ i))) := rfl

lemma block_d (ρ : Representation K G V) (b : Block G) (v : V) :
    b.d1 ρ (b.d0 ρ v) = ρ b.word v - v := by
  cases b with
  | handle a b =>
    simp only [Block.d1, Block.d0, Block.word, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    have e1 : ρ (a * b * a⁻¹) (ρ a v) = ρ a (ρ b v) := by rw [← mulA, ← mulA]; congr 2; group
    have e2 : ρ (a * b * a⁻¹ * b⁻¹) (ρ b v) = ρ (a * b * a⁻¹) v := by
      rw [← mulA]; congr 2; group
    rw [e1, e2]
    abel
  | puncture c =>
    simp only [Block.d1, Block.d0, Block.word, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_neg]
    abel

lemma dd (ρ : Representation K G V) (L : List (Block G)) (v : V) :
    d1 ρ L (fun i => (L.get i).d0 ρ v) = ρ (L.map Block.word).prod v - v := by
  induction L with
  | nil => simp [d1]
  | cons b L ih =>
    rw [d1_cons]
    have : (fun i : Fin L.length => ((b :: L).get (Fin.succ i)).d0 ρ v) =
        fun i => (L.get i).d0 ρ v := rfl
    rw [this, ih]
    have e : ((b :: L).get (0 : Fin (L.length + 1))) = b := rfl
    rw [e, block_d, List.map_cons, List.prod_cons, mulA, map_sub]
    abel

/-- all differences lie in any stable complement of the invariants -/
lemma range_le (ρ : Representation K G V) (C : Submodule K V) (hC : ∀ g x, ρ g x - x ∈ C)
    (hs : ∀ g, ∀ w ∈ C, ρ g w ∈ C) (L : List (Block G)) (z) : d1 ρ L z ∈ C := by
  induction L with
  | nil => simp [d1]
  | cons b L ih =>
    rw [d1_cons]
    refine C.add_mem ?_ (hs _ _ (ih _))
    cases b with
    | handle a b =>
      simp only [Block.d1, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.sub_apply, LinearMap.id_apply]
      refine C.add_mem ?_ ?_
      · rw [← neg_sub]; exact C.neg_mem (hC _ _)
      · rw [← sub_sub_sub_cancel_right _ _ (z (0 : Fin (L.length + 1))).2]
        exact C.sub_mem (hC _ _) (hC _ _)
    | puncture c =>
      simp only [Block.d1, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [← neg_sub]; exact C.neg_mem (hC _ _)

lemma mem_mul (ρ : Representation K G V) (S : Submodule K V) {g h : G}
    (hg : ∀ x, ρ g x - x ∈ S) (hh : ∀ x, ρ h x - x ∈ S) (x : V) : ρ (g * h) x - x ∈ S := by
  rw [mulA, ← sub_add_sub_cancel _ (ρ h x)]
  exact S.add_mem (hg _) (hh _)

lemma mem_inv (ρ : Representation K G V) (S : Submodule K V) {g : G}
    (hg : ∀ x, ρ g x - x ∈ S) (x : V) : ρ g⁻¹ x - x ∈ S := by
  have := S.neg_mem (hg (ρ g⁻¹ x))
  rw [← mulA, mul_inv_cancel, map_one, neg_sub] at this
  exact this

lemma head (ρ : Representation K G V) (S : Submodule K V) (b : Block G)
    (h : ∀ z, b.d1 ρ z ∈ S) : (∀ g ∈ b.letters, ∀ x, ρ g x - x ∈ S) ∧ ∀ x, ρ b.word x - x ∈ S := by
  cases b with
  | handle a b =>
    have h1 : ∀ y, y - ρ (a * b * a⁻¹) y ∈ S := fun y => by
      simpa [Block.d1] using h (y, 0)
    have h2 : ∀ y, ρ a y - ρ (a * b * a⁻¹ * b⁻¹) y ∈ S := fun y => by
      simpa [Block.d1] using h (0, y)
    have h3 : ∀ x, ρ a x - ρ a (ρ b x) ∈ S := fun x => by
      have := h1 (ρ a x)
      rwa [← mulA, show a * b * a⁻¹ * a = a * b by group, mulA] at this
    have h4 : ∀ x, ρ a (ρ b x) - ρ (a * b * a⁻¹) x ∈ S := fun x => by
      have := h2 (ρ b x)
      rwa [← mulA ρ (a * b * a⁻¹ * b⁻¹), show a * b * a⁻¹ * b⁻¹ * b = a * b * a⁻¹ by group] at this
    have ha : ∀ x, ρ a x - x ∈ S := fun x => by
      have := S.sub_mem (S.add_mem (h3 x) (h4 x)) (h1 x)
      convert this using 1
      abel
    have hb : ∀ x, ρ b x - x ∈ S := fun x => by
      have := S.sub_mem (S.sub_mem (ha x) (h3 x)) (ha (ρ b x))
      convert this using 1
      abel
    refine ⟨?_, ?_⟩
    · intro g hg
      rcases hg with rfl | rfl
      · exact ha
      · exact hb
    · exact mem_mul ρ S (mem_mul ρ S (mem_mul ρ S ha hb) (mem_inv ρ S ha)) (mem_inv ρ S hb)
  | puncture c =>
    have h1 : ∀ x, ρ c x - x ∈ S := fun x => by
      have := S.neg_mem (h (x, 0))
      simpa [Block.d1] using this
    refine ⟨?_, h1⟩
    intro g hg
    rcases hg with rfl
    exact h1

lemma letters_mem (ρ : Representation K G V) (L : List (Block G)) :
    ∀ b ∈ L, ∀ g ∈ b.letters, ∀ x, ρ g x - x ∈ LinearMap.range (d1 ρ L) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have hh := head ρ (LinearMap.range (d1 ρ (b :: L))) b (fun z => by
      refine ⟨fun i => Fin.cases (motive := fun _ => V × V) z (fun _ => 0) (i : Fin (L.length + 1)), ?_⟩
      rw [d1_cons]
      have : (fun i : Fin L.length => Fin.cases (motive := fun _ => V × V) z (fun _ => 0)
        (Fin.succ i)) = (0 : Fin L.length → V × V) := by funext i; simp
      rw [this]
      simp)
    intro b' hb' g hg x
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact hh.1 g hg x
    · obtain ⟨z, hz⟩ := ih b' hb' g hg x
      have h1 : ρ b.word (ρ g x - x) ∈ LinearMap.range (d1 ρ (b :: L)) := by
        refine ⟨fun i => Fin.cases (motive := fun _ => V × V) 0 z (i : Fin (L.length + 1)), ?_⟩
        rw [d1_cons]
        have : (fun i : Fin L.length => Fin.cases (motive := fun _ => V × V) 0 z
          (Fin.succ i)) = z := by funext i; simp
        rw [this, hz]
        simp
      have := Submodule.sub_mem _ h1 (hh.2 (ρ g x - x))
      rwa [sub_sub_cancel] at this

lemma all_mem (ρ : Representation K G V) (L : List (Block G))
    (hL : Subgroup.closure (⋃ b ∈ L, b.letters) = ⊤) (g : G) (x : V) :
    ρ g x - x ∈ LinearMap.range (d1 ρ L) := by
  have hg : g ∈ Subgroup.closure (⋃ b ∈ L, b.letters) := by rw [hL]; trivial
  revert x
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    simp only [Set.mem_iUnion] at hg
    obtain ⟨b, hb, hg⟩ := hg
    exact letters_mem ρ L b hb g hg
  | one => intro x; simp
  | mul g h _ _ h1 h2 => exact mem_mul ρ _ h1 h2
  | inv g _ h1 => exact mem_inv ρ _ h1

lemma bij (ρ : Representation K G V) (L : List (Block G))
    (hL : Subgroup.closure (⋃ b ∈ L, b.letters) = ⊤) (hs : IsSemisimple ρ) (vol : K)
    (hv : vol ≠ 0) : Function.Bijective (lefschetz ρ L vol) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv0
    have h1 : vol • (v : V) ∈ LinearMap.range (d1 ρ L) := by
      exact (Submodule.Quotient.mk_eq_zero _).1 hv0
    obtain ⟨C, hC, hc⟩ := hs ρ.invariants (fun g w hw => by rw [hw g]; exact hw)
    have h2 : ∀ g x, ρ g x - x ∈ C := by
      intro g x
      have hx : x ∈ ρ.invariants ⊔ C := by rw [hc.sup_eq_top]; trivial
      obtain ⟨i, hi, c, hc', rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add, hi g, add_sub_add_left_eq_sub]
      exact C.sub_mem (hC g c hc') hc'
    obtain ⟨z, hz⟩ := h1
    have h3 := range_le ρ C h2 hC L z
    rw [hz] at h3
    have h4 : vol • (v : V) ∈ ρ.invariants ⊓ C := ⟨ρ.invariants.smul_mem _ v.2, h3⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at h4
    exact Subtype.ext ((smul_eq_zero.1 h4).resolve_left hv)
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    have hr := all_mem ρ L hL
    obtain ⟨B, hB, hc⟩ := hs (LinearMap.range (d1 ρ L)) (fun g w hw => by
      have := Submodule.add_mem _ (hr g w) hw
      rwa [sub_add_cancel] at this)
    have hx : x ∈ LinearMap.range (d1 ρ L) ⊔ B := by rw [hc.sup_eq_top]; trivial
    obtain ⟨r, hr', b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have hbi : b ∈ ρ.invariants := by
      intro g
      have : ρ g b - b ∈ LinearMap.range (d1 ρ L) ⊓ B := ⟨hr g b, B.sub_mem (hB g b hb) hb⟩
      rw [hc.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at this
      exact this
    refine ⟨vol⁻¹ • ⟨b, hbi⟩, ?_⟩
    have e : lefschetz ρ L vol (vol⁻¹ • ⟨b, hbi⟩) = (LinearMap.range (d1 ρ L)).mkQ b := by
      simp [lefschetz, smul_smul, hv]
    have e2 : (LinearMap.range (d1 ρ L)).mkQ r = 0 := (Submodule.Quotient.mk_eq_zero _).2 hr'
    rw [e, map_add, e2, zero_add]

/-- a nontrivial unipotent representation of the integers -/
noncomputable def uni : Representation ℂ (Multiplicative ℤ) (ℂ × ℂ) where
  toFun g := LinearMap.id + ((Multiplicative.toAdd g : ℤ) : ℂ) •
    (LinearMap.inl ℂ ℂ ℂ ∘ₗ LinearMap.snd ℂ ℂ ℂ)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [add_comm]

end W432650

open W432650 in
theorem OMA.solution : type_of% @OMA.S_mo_432650.main := by
  refine ⟨?_, ?_⟩
  · intro K G V _ _ _ _ ρ L hrel hgen
    refine ⟨fun v => ?_, fun hs vol hv => bij ρ L hgen hs vol hv⟩
    rw [dd, hrel, map_one]
    simp
  · refine ⟨Multiplicative ℤ, inferInstance, Multiplicative.ofAdd 1, 1, uni, ?_, ?_, ?_⟩
    · simp [Block.word]
    · rw [eq_top_iff]
      intro g _
      have h1 : Multiplicative.ofAdd (1 : ℤ) ∈
          Subgroup.closure ({Multiplicative.ofAdd 1, 1} : Set (Multiplicative ℤ)) :=
        Subgroup.subset_closure (by simp)
      have h2 := Subgroup.zpow_mem _ h1 (Multiplicative.toAdd g)
      rwa [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd] at h2
    · intro vol h
      have hi : ((1, 0) : ℂ × ℂ) ∈ uni.invariants := by
        intro g; simp [uni]
      have h0 : lefschetz uni [Block.handle (Multiplicative.ofAdd (1 : ℤ)) 1] vol ⟨_, hi⟩ = 0 := by
        have : (vol • ((1, 0) : ℂ × ℂ)) ∈
            LinearMap.range (d1 uni [Block.handle (Multiplicative.ofAdd (1 : ℤ)) 1]) := by
          refine ⟨fun _ => (0, (0, vol)), ?_⟩
          rw [d1_cons]
          simp [Block.d1, d1, uni]
        exact (Submodule.Quotient.mk_eq_zero _).2 this
      have := h.1 (h0.trans (map_zero _).symm)
      simpa using congrArg Subtype.val this
