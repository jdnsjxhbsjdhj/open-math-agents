import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

private theorem pow_ne_one_of_order {G : Type} [Group G] {x : G} {p r t : ℕ}
    (hp : p.Prime) (h : r ≤ t) (ho : orderOf x = p ^ (t + 1)) :
    x ^ p ^ r ≠ 1 := by
  intro hx
  have hd := orderOf_dvd_of_pow_eq_one hx
  rw [ho] at hd
  have hlt : p ^ r < p ^ (t + 1) :=
    Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_of_le h)
  exact (not_lt_of_ge (Nat.le_of_dvd (pow_pos hp.pos _) hd)) hlt

-- Each chosen generator has an order threshold for the first element.
-- Above that threshold, the subgroups containing the first element and
-- omitting the chosen generator have a common exponent bound.
def H1 : Prop :=
  ∃ (p : ℕ) (G : Type) (_ : Group G) (S : Set G),
    p.Prime ∧ IsPGroup p G ∧ (∀ H : Subgroup G, H.FG → Finite H) ∧
      Monoid.exponent (Subgroup.closure S) = 0 ∧
      ∀ a ∈ S, a ^ p = 1 ∧
        ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → ∃ s : ℕ,
          ∀ H : Subgroup G, x ∈ H → a ∉ H → Monoid.exponent H ∣ p ^ s

def H2 : Prop :=
  ∀ (G : Type) [Group G] (S : Set G), Monoid.exponent (Subgroup.closure S) = 0 →
    ∀ k > 0, ∃ T : Finset G, (↑T : Set G) ⊆ S ∧
      ∃ x : Subgroup.closure (↑T : Set G), x ^ k ≠ 1

theorem main : H1 → H2 → OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨p, G, hG, S, hp, hpG, hloc, hS, hmark⟩ hfinite
  choose T hTS witness hwitness using fun i : ℕ => hfinite G S hS (i + 1) (Nat.succ_pos i)
  let U (i : ℕ) := (Finset.range (i + 1)).biUnion T
  have hTU (i : ℕ) : T i ⊆ U i := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), ha⟩
  have hUS (i : ℕ) : (↑(U i) : Set G) ⊆ S := by
    intro a ha
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ha
    exact hTS j hj
  have hUmono : Monotone U := by
    intro i j hij a ha
    obtain ⟨k, hk, hka⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.range_mono (Nat.succ_le_succ hij) hk, hka⟩
  let K (i : ℕ) := Subgroup.closure (↑(U i) : Set G)
  have hKmono : Monotone K := fun _ _ h => Subgroup.closure_mono (hUmono h)
  let (i : ℕ) : Finite (K i) := hloc _ ⟨U i, rfl⟩
  have bounds (a : G) : ∃ r : ℕ, ∀ x : G, x ^ p ^ r ≠ 1 → ∃ s : ℕ,
      ∀ H : Subgroup G, x ∈ H → a ∈ S → a ∉ H → Monoid.exponent H ∣ p ^ s := by
    by_cases ha : a ∈ S
    · obtain ⟨r, hr⟩ := (hmark a ha).2
      refine ⟨r, fun x hx => ?_⟩
      obtain ⟨s, hs⟩ := hr x hx
      exact ⟨s, fun H hH _ hna => hs H hH hna⟩
    · exact ⟨0, fun _ _ => ⟨0, fun _ _ h => (ha h).elim⟩⟩
  choose r' hr' using bounds
  have bounds' (a x : G) : ∃ s : ℕ,
      ∀ H : Subgroup G, x ∈ H → a ∈ S → a ∉ H → x ^ p ^ r' a ≠ 1 →
        Monoid.exponent H ∣ p ^ s := by
    by_cases hx : x ^ p ^ r' a = 1
    · exact ⟨0, fun _ _ _ _ hn => (hn hx).elim⟩
    · obtain ⟨s, hs⟩ := hr' a x hx
      exact ⟨s, fun H hH hS hna _ => hs H hH hS hna⟩
  choose s' hs' using bounds'
  let (i : ℕ) : Fintype (K i) := Fintype.ofFinite _
  let r (i : ℕ) := (U i).sup r'
  let s (i : ℕ) := (U i).sup fun a => (Finset.univ : Finset (K i)).sup fun x => s' a x.val
  refine ⟨p, fun i => Nat.card (K i), r, s, hp, fun N => ?_⟩
  refine ⟨K N, inferInstance, inferInstance, fun i => ?_, ?_, hpG.to_subgroup _, ?_, ?_, ?_, ?_⟩
  · exact (K i).comap (K N).subtype
  · exact fun i j h => Subgroup.comap_mono (hKmono h)
  · intro i
    have eqv : ((K i).comap (K N).subtype) ≃ K i := by
      have hle : K i ≤ K N := hKmono (Nat.le_of_lt_succ i.isLt)
      exact
        { toFun := fun z => ⟨z.val.val, z.property⟩
          invFun := fun z => ⟨⟨z.val, hle z.property⟩, z.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    exact (Nat.card_congr eqv).le
  · intro i
    have hle : K i ≤ K N := hKmono (Nat.le_of_lt_succ i.isLt)
    let C := Subgroup.closure {x : (K i).comap (K N).subtype | x ^ p = 1}
    let f := (K N).subtype.comp ((K i).comap (K N).subtype).subtype
    apply top_unique
    intro z _
    have hK : K i ≤ C.map f := by
      apply (Subgroup.closure_le (K := C.map f)).mpr
      intro a ha
      have haK : a ∈ K i := Subgroup.subset_closure ha
      let t : (K i).comap (K N).subtype := ⟨⟨a, hle haK⟩, haK⟩
      refine ⟨t, Subgroup.subset_closure ?_, rfl⟩
      exact Subtype.ext (Subtype.ext (hmark a (hUS i ha)).1)
    obtain ⟨w, hw, hzw⟩ := hK z.property
    have hwz : w = z := Subtype.ext (Subtype.ext hzw)
    exact hwz ▸ hw
  · intro i
    have hi : Subgroup.closure (↑(T i) : Set G) ≤ K i :=
      Subgroup.closure_mono (hTU i)
    let x : (K i).comap (K N).subtype :=
      ⟨⟨(witness i).val, hKmono (Nat.le_of_lt_succ i.isLt) (hi (witness i).property)⟩,
        hi (witness i).property⟩
    refine ⟨x, fun h => hwitness i ?_⟩
    exact Subtype.ext (congrArg (fun z => z.val.val) h)
  · intro i j hij x hx hox y hoy
    let H : Subgroup (K N) := Subgroup.closure {x, y}
    let P : Subgroup G := H.map (K N).subtype
    have hKP : K i ≤ P := by
      apply (Subgroup.closure_le (K := P)).mpr
      intro a ha
      by_contra hn
      have hax : r' a ≤ r i := Finset.le_sup (f := r') ha
      have hox' : orderOf x.val = p ^ (r i + 1) := by
        change orderOf ((K N).subtype _) = _
        rw [orderOf_injective _ (K N).subtype_injective]
        exact hox
      have hx' := pow_ne_one_of_order hp hax hox'
      have hs : s' a x.val ≤ s j := by
        have haj : a ∈ U j := hUmono hij ha
        let z : K j := ⟨x.val, hx⟩
        have h₁ : s' a z.val ≤ (Finset.univ : Finset (K j)).sup (fun w => s' a w.val) :=
          Finset.le_sup (f := fun w => s' a w.val) (Finset.mem_univ z)
        have h₂ : (Finset.univ : Finset (K j)).sup (fun w => s' a w.val) ≤ s j :=
          Finset.le_sup (f := fun b => (Finset.univ : Finset (K j)).sup fun w => s' b w.val) haj
        exact h₁.trans h₂
      have hxP : x.val ∈ P := ⟨x, Subgroup.subset_closure (by simp), rfl⟩
      have hyP : y.val ∈ P := ⟨y, Subgroup.subset_closure (by simp), rfl⟩
      have hd := hs' a x.val P hxP (hUS i ha) hn hx'
      have hy' := (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
        (hd.trans (pow_dvd_pow p hs))) (⟨y.val, hyP⟩ : P)
      have hoy' : orderOf y.val = p ^ (s j + 1) := by
        change orderOf ((K N).subtype _) = _
        rw [orderOf_injective _ (K N).subtype_injective]
        exact hoy
      exact pow_ne_one_of_order hp (le_refl (s j)) hoy' (congrArg Subtype.val hy')
    intro z hz
    obtain ⟨w, hw, heq⟩ := hKP hz
    exact (Subtype.ext heq : w = z) ▸ hw

end OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
