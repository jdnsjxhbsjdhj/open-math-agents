import OMAReductions.R_Erdos107_erdos_107_R3

open Finset Filter
open scoped Topology Classical

namespace OMA.R_Erdos107_erdos_107_R3_H2_R1

private lemma approximate (I : Type) [Fintype I] (x : I → ℝ × ℝ) :
    let area := fun a b c : ℝ × ℝ =>
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
    let orient := fun a b c : ℚ × ℚ =>
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
    ∃ p : I → ℚ × ℚ, ∀ i j k : I,
      0 < area (x i) (x j) (x k) → 0 < orient (p i) (p j) (p k) := by
  intro area orient
  let cast : ℚ × ℚ → ℝ × ℝ := Prod.map (fun r : ℚ => (r : ℝ)) (fun r : ℚ => (r : ℝ))
  have hd : DenseRange cast := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hp : DenseRange (fun p : I → ℚ × ℚ => fun i => cast (p i)) :=
    DenseRange.piMap (f := fun _ : I => cast) (fun _ => hd)
  have he : ∀ᶠ y : I → ℝ × ℝ in 𝓝 x, ∀ i j k : I,
      0 < area (x i) (x j) (x k) → 0 < area (y i) (y j) (y k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => ?_
    by_cases h : 0 < area (x i) (x j) (x k)
    · have hc : Continuous (fun y : I → ℝ × ℝ => area (y i) (y j) (y k)) := by
        unfold area
        fun_prop
      exact (hc.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ hx => (h hx).elim
  obtain ⟨p, hy⟩ := hp.mem_nhds he
  refine ⟨p, fun i j k h => ?_⟩
  have ht : 0 < area (cast (p i)) (cast (p j)) (cast (p k)) := hy i j k h
  simp only [cast, Prod.map, area] at ht
  unfold orient
  exact_mod_cast ht

def H1 : Prop :=
  let orient := fun a b c : ℚ × ℚ =>
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
  ∀ (I : Type) [Fintype I], Fintype.card I = 9 →
  ∀ p : I → ℚ × ℚ,
    (∀ i j k : I, i ≠ j → j ≠ k → i ≠ k → orient (p i) (p j) (p k) ≠ 0) →
    ∃ T : Finset I, T.card = 5 ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ r ∈ T, ∃ e ∈ T,
        (i = r ∨ i = e) ∧ 0 < orient (p r) (p e) (p j) ∧
        ∀ k ∈ T, 0 ≤ orient (p r) (p e) (p k)

def H2 : Prop := ∀ n : ℕ, 6 ≤ n →
  let orient := fun a b c : ℚ × ℚ =>
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
  ∀ (I : Type) [Fintype I], Fintype.card I = 2 ^ (n - 2) + 1 →
  ∀ p : I → ℚ × ℚ,
    (∀ i j k : I, i ≠ j → j ≠ k → i ≠ k → orient (p i) (p j) (p k) ≠ 0) →
    ∃ T : Finset I, T.card = n ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ r ∈ T, ∃ e ∈ T,
        (i = r ∨ i = e) ∧ 0 < orient (p r) (p e) (p j) ∧
        ∀ k ∈ T, 0 ≤ orient (p r) (p e) (p k)

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R3.H2 := by
  intro h₅ h₆ n hn S hs hg
  let area := fun a b c : ℝ × ℝ =>
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
  let orient := fun a b c : ℚ × ℚ =>
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
  have swap (a b c : ℝ × ℝ) : area a c b = -area a b c := by unfold area; ring
  have flip (a b c : ℚ × ℚ) : orient a c b = -orient a b c := by unfold orient; ring
  have bound :
  ∀ (I : Type) [Fintype I], Fintype.card I = 2 ^ (n - 2) + 1 →
  ∀ p : I → ℚ × ℚ,
    (∀ i j k : I, i ≠ j → j ≠ k → i ≠ k → orient (p i) (p j) (p k) ≠ 0) →
    ∃ T : Finset I, T.card = n ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ r ∈ T, ∃ e ∈ T,
        (i = r ∨ i = e) ∧ 0 < orient (p r) (p e) (p j) ∧
        ∀ k ∈ T, 0 ≤ orient (p r) (p e) (p k) := by
    rcases hn.eq_or_lt with h | h
    · subst n
      exact h₅
    · exact h₆ n h
  obtain ⟨p, hp⟩ := approximate S Subtype.val
  change ∀ i j k : S, 0 < area i.val j.val k.val → 0 < orient (p i) (p j) (p k) at hp
  have gp (i j k : S) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      orient (p i) (p j) (p k) ≠ 0 := by
    have h : area i.val j.val k.val ≠ 0 :=
      hg i i.property j j.property k k.property (mt Subtype.ext hij)
        (mt Subtype.ext hjk) (mt Subtype.ext hik)
    rcases lt_or_gt_of_ne h with h | h
    · have ht := hp i k j (by rw [swap]; exact neg_pos.mpr h)
      rw [flip] at ht
      exact (neg_pos.mp ht).ne
    · exact (hp i j k h).ne'
  obtain ⟨T, ht, hedge⟩ := bound S (by simpa using hs) p gp
  refine ⟨T.image Subtype.val, ?_, (card_image_of_injective _ Subtype.val_injective).trans ht, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact i.property
  rintro ⟨a, ha, b, hb, c, hc, d, hd, hda, _, _, u, v, w, hu, hv, hw, hsum, hx, hy⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
  obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hc
  obtain ⟨r, _, e, _, hline, hjpos, hall⟩ := hedge i hi j hj (mt (congrArg Subtype.val) hda)
  have nn (t : S) (ht' : t ∈ T) : 0 ≤ area r.val e.val t.val := by
    by_contra! h
    have hh := hp r t e (by rw [swap]; exact neg_pos.mpr h)
    rw [flip] at hh
    exact (neg_pos.mp hh).not_ge (hall t ht')
  have pos : 0 < area r.val e.val j.val := by
    refine (nn j hj).lt_of_ne ?_
    intro h
    have hie : r.val ≠ e.val := by
      intro he
      rw [show r = e from Subtype.ext he] at hjpos
      simp [orient] at hjpos
    have hej : e.val ≠ j.val := by
      intro he
      rw [show e = j from Subtype.ext he] at hjpos

      simp [orient, mul_comm] at hjpos
    have hrj : r.val ≠ j.val := by
      intro he
      rw [show r = j from Subtype.ext he] at hjpos
      simp [orient] at hjpos
    exact hg r r.property e e.property j j.property hie hej hrj h.symm
  have hp' := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hu pos) (mul_nonneg hv.le (nn k hk)))
    (mul_nonneg hw.le (nn l hl))
  unfold area at hp'
  apply hp'.ne
  have hz : area r.val e.val i.val = 0 := by
    rcases hline with h | h <;> rw [h] <;> unfold area <;> ring
  unfold area at hz
  linear_combination
    (e.val.1 - r.val.1) * hy - (e.val.2 - r.val.2) * hx +
    ((e.val.1 - r.val.1) * r.val.2 - (e.val.2 - r.val.2) * r.val.1) * hsum - hz

end OMA.R_Erdos107_erdos_107_R3_H2_R1
