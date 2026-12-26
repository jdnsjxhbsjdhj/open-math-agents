import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1_H2_R1.H1 := by
  intro k c q r a S ha _hq hr bounds sep
  let f : ℕ × Fin k → ℤ := fun p => a p.2 + (p.1 : ℤ) * q
  have ordered (m n : ℕ) (i l : Fin k) (hi : i ∈ S) (hl : l ∈ S)
      (hm : m < r) (he : f (m,i) = f (n,l)) : m ≤ n := by
    by_contra! h
    apply sep i hi l hl (m - n) (by omega) (by omega)
    change a i + (m : ℤ) * q = a l + (n : ℤ) * q at he
    rw [Nat.cast_sub h.le, sub_mul]
    omega
  calc
    r * S.card = ((range r) ×ˢ S).card := by rw [card_product, card_range]
    _ ≤ (Ico (c : ℤ) (3 * c)).card := by
      apply card_le_card_of_injOn f
      · rintro ⟨m,i⟩ hp
        obtain ⟨hm,hi⟩ := mem_product.mp hp
        have hb := bounds i hi
        have hmq : (m : ℤ) * q ≤ c := by
          exact_mod_cast (Nat.mul_le_mul_right q (mem_range.mp hm).le).trans hr
        have hn : 0 ≤ (m : ℤ) * q := by positivity
        change a i + (m : ℤ) * q ∈ Ico (c : ℤ) (3 * c)
        rw [mem_Ico]
        omega
      · rintro ⟨m,i⟩ hp ⟨n,l⟩ ht he
        obtain ⟨hm,hi⟩ := mem_product.mp hp
        obtain ⟨hn,hl⟩ := mem_product.mp ht
        have hmn := le_antisymm (ordered m n i l hi hl (mem_range.mp hm) he)
          (ordered n m l i hl hi (mem_range.mp hn) he.symm)
        subst n
        change a i + (m : ℤ) * q = a l + (m : ℤ) * q at he
        exact Prod.ext rfl (ha (add_right_cancel he))
    _ = 2 * c := by rw [Int.card_Ico]; omega
