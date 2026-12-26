import OMAReductions.R_Erdos78_erdos_78_R2

/-! Separate the two sides by a cut, then count smaller subrectangles.
The oracle can be upper triangular and may have exceptional ordered
rectangles for each colour. -/
namespace OMA.R_Erdos78_erdos_78_R2_H2_R2

open Filter Real ComplexityTheory Erdos78

/-- Compare the middle order statistics of the two sets. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (A B : Finset (Fin n)), A.card = k → B.card = k → Disjoint A B →
    ∃ X Y : Finset (Fin n), X.card = k / 2 ∧ Y.card = k / 2 ∧
      (∀ x ∈ X, ∀ y ∈ Y, x < y) ∧
      ((X ⊆ A ∧ Y ⊆ B) ∨ (X ⊆ B ∧ Y ⊆ A))

/-- Bound the total number of ordered rectangles missing a specified bit
by less than the number of subrectangles in a single separated block. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∃ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ n : ℕ in atTop,
      let m := ⌈c * log n⌉₊ / 2 / 2
      let r := m / 2
      let bit := fun x y : Fin n => f (List.replicate n true, x.val, y.val)
      (∀ x y : Fin n, x < y → bit y x = false) ∧
      ∀ b : Bool, ∃ E : Finset (Finset (Fin n) × Finset (Fin n)),
        E.card < m.choose r * m.choose r ∧
        ∀ U V : Finset (Fin n), U.card = r → V.card = r →
          (∀ x ∈ U, ∀ y ∈ V, x < y) →
          (¬ ∃ x ∈ U, ∃ y ∈ V, bit x y = b) → (U, V) ∈ E

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R2.H2 := by
  rintro cut ⟨c, hc, f, ht, h⟩
  refine ⟨c, hc, f, ht, ?_⟩
  filter_upwards [h] with n hn
  intro k A B hA hB hd
  obtain ⟨X, Y, hX, hY, sep, sides⟩ := cut n k A B hA hB hd
  obtain ⟨lower, count⟩ := hn
  let r := k / 2 / 2
  have hits (b : Bool) : ∃ x ∈ X, ∃ y ∈ Y,
      f (List.replicate n true, x.val, y.val) = b := by
    by_contra miss
    obtain ⟨E, small, cover⟩ := count b
    have sub : X.powersetCard r ×ˢ Y.powersetCard r ⊆ E := by
      rintro ⟨U,V⟩ hp
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
      obtain ⟨su,cu⟩ := Finset.mem_powersetCard.mp hu
      obtain ⟨sv,cv⟩ := Finset.mem_powersetCard.mp hv
      apply cover U V cu cv (fun x hx y hy => sep x (su hx) y (sv hy))
      rintro ⟨x,hx,y,hy,e⟩
      exact miss ⟨x,su hx,y,sv hy,e⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      hX, hY] at bound
    exact (not_lt_of_ge bound) small
  obtain ⟨x,hx,y,hy,e⟩ := hits true
  obtain ⟨u,hu,v,hv,d⟩ := hits false
  have edge : (explicitGraph f n).Adj x y := ⟨(sep x hx y hy).ne, Or.inl e⟩
  have rev := lower u v (sep u hu v hv)
  have nonedge : ¬ (explicitGraph f n).Adj u v := by
    rintro ⟨_, h' | h'⟩
    · exact Bool.false_ne_true (d.symm.trans h')
    · exact Bool.false_ne_true (rev.symm.trans h')
  rcases sides with ⟨s,t⟩ | ⟨s,t⟩
  · exact ⟨⟨x,s hx,y,t hy,edge⟩, ⟨u,s hu,v,t hv,nonedge⟩⟩
  · exact ⟨⟨y,t hy,x,s hx,edge.symm⟩, ⟨v,t hv,u,s hu,fun a => nonedge a.symm⟩⟩

end OMA.R_Erdos78_erdos_78_R2_H2_R2
