import OMAStatements.S_mo_401279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401279.main := by
  intro G _ H
  constructor
  · constructor
    · intro hsurj N hN hfin
      have : N.Normal := hN
      have : N.FiniteIndex := hfin
      have hpos : 0 < Nat.card (G ⧸ N) := by
        rw [← Subgroup.index_eq_card]
        exact Nat.pos_of_ne_zero hfin.index_ne_zero
      have : Finite (G ⧸ N) := (Nat.card_pos_iff.mp hpos).2
      rw [eq_top_iff]
      intro g _
      obtain ⟨h, hh, hpi⟩ := hsurj (G ⧸ N) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) (QuotientGroup.mk' N g)
      have hmemN : h⁻¹ * g ∈ N := (QuotientGroup.eq).mp hpi
      have hg : g = h * (h⁻¹ * g) := by group
      rw [hg]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hmemN)
    · intro hsup Q _ hQ π hπ q
      have hfin : π.ker.FiniteIndex := by
        refine ⟨?_⟩
        rw [Subgroup.index_eq_card]
        have hcard : Nat.card (G ⧸ π.ker) = Nat.card Q :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv
        rw [hcard]
        exact (Nat.card_pos (α := Q)).ne'
      obtain ⟨g, rfl⟩ := hπ q
      have hmem : g ∈ Subgroup.closure ((H : Set G) ∪ (π.ker : Set G)) := by
        have htop := hsup π.ker inferInstance hfin
        rw [Subgroup.sup_eq_closure] at htop
        rw [htop]; trivial
      induction hmem using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with hxH | hxK
        · exact ⟨x, hxH, rfl⟩
        · exact ⟨1, H.one_mem, by rw [map_one, MonoidHom.mem_ker.mp hxK]⟩
      | one => exact ⟨1, H.one_mem, rfl⟩
      | mul x y _ _ ihx ihy =>
        obtain ⟨hx, hxm, hxe⟩ := ihx
        obtain ⟨hy, hym, hye⟩ := ihy
        exact ⟨hx * hy, H.mul_mem hxm hym, by rw [map_mul, map_mul, hxe, hye]⟩
      | inv x _ ihx =>
        obtain ⟨hx, hxm, hxe⟩ := ihx
        exact ⟨hx⁻¹, H.inv_mem hxm, by rw [map_inv, map_inv, hxe]⟩
  · intro hsup hfin
    have : H.FiniteIndex := hfin
    have hcore_fin : H.normalCore.FiniteIndex := inferInstance
    have htop := hsup H.normalCore inferInstance hcore_fin
    have hle : H ⊔ H.normalCore = H := sup_eq_left.mpr (Subgroup.normalCore_le H)
    rw [← hle, htop]
