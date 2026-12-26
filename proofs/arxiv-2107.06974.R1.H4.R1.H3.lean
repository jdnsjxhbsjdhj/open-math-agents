import OMAReductions.R_arxiv_2107_06974_R1_H4_R1

section

open OMA.S_arxiv_2107_06974 Finset Equiv

theorem OMA.solution : OMA.R_arxiv_2107_06974_R1_H4_R1.H3 := by
  intro n r m w D L π hr hw budget pick
  have cap (b : ℕ) : (univ.filter fun x => ↑(π x) / w = b).card ≤ w := by
    refine (card_le_card_of_injOn (fun x => (π x).1) (t := Ico (b*w) (b*w+w)) ?_
      fun x _ y _ e => π.injective (Fin.ext e)).trans (by simp)
    intro x hx
    obtain rfl := (mem_filter.1 hx).2
    simp [Nat.div_mul_le_self, Nat.lt_div_mul_add hw]
  suffices ∀ k (T : Finset (Fin n)), (D + m*w)*k ≤ T.card →
      ∃ z : Fin r → Fin (m*k) → Fin n, ((∀ a, StrictMono (z a)) ∧
        Function.Injective (fun u : Fin r × Fin (m*k) => z u.1 u.2) ∧
        ∀ a b i j, π (z a i) < π (z a j) ↔ π (z b i) < π (z b j)) ∧
        (∀ a i, z a i ∈ T) ∧ ∀ a b i, ↑(π (z a i)) / w = ↑(π (z b i)) / w by
    exact (this L univ (by simpa using budget)).imp fun _ => And.left
  intro k
  induction k with
  | zero =>
    exact fun T _ => ⟨fun _ i => i.elim0, ⟨fun _ i => i.elim0, fun u => u.2.elim0,
      fun _ _ i => i.elim0⟩, fun _ i => i.elim0, fun _ _ i => i.elim0⟩
  | succ k ih =>
    intro T ht
    rw [Nat.mul_succ, Nat.add_comm] at ht ⊢
    have d : D ≤ T.card := by omega
    let e := T.orderEmbOfFin rfl
    let S := univ.image (e ∘ Fin.castLE d)
    have sz : S.card = D := by
      rw [card_image_of_injective _ (e.injective.comp (Fin.castLE_injective d))]
      simp
    have sub : S ⊆ T := image_subset_iff.2 fun _ _ => T.orderEmbOfFin_mem rfl _
    obtain ⟨p,pm,po,pi,pp,pb⟩ := pick S sz
    let U := univ.biUnion fun i => univ.filter fun x => ↑(π x) / w = ↑(π (p ⟨0,hr⟩ i)) / w
    obtain ⟨y,⟨yo,yi,yp⟩,ym,yb⟩ := ih (T \ (S ∪ U)) (by
      have := card_union_le S U
      have := le_card_sdiff (S ∪ U) T
      have : U.card ≤ _ := card_biUnion_le_card_mul _ _ _ fun i _ => cap _
      simp at this
      omega)
    have sep {u v} (hu : u ∈ S) (hv : v ∈ T \ (S ∪ U)) : u < v := by
      obtain ⟨i,_,rfl⟩ := mem_image.1 hu
      obtain ⟨hv,out⟩ := mem_sdiff.1 hv
      obtain ⟨j,rfl⟩ : v ∈ Set.range e := by simpa [e]
      exact e.strictMono (show i.1 < j.1 from i.2.trans_le (not_lt.1 fun h =>
        out (mem_union_left _ (mem_image.2 ⟨⟨j,h⟩,mem_univ _,rfl⟩))))
    have cmp {u v : Fin n} (h : ↑(π u) / w ≠ ↑(π v) / w) :
        π u < π v ↔ ↑(π u) / w < ↑(π v) / w :=
      ⟨fun l => (Nat.div_le_div_right l.le).lt_of_ne h, Nat.lt_of_div_lt_div⟩
    have dif {a i j} : ↑(π (p a i)) / w ≠ ↑(π (y a j)) / w := fun h =>
      (mem_sdiff.1 (ym a j)).2 (mem_union_right _ (mem_biUnion.2 ⟨i,by simp [← h,pb a ⟨0,hr⟩]⟩))
    refine ⟨fun a => Fin.append (p a) (y a),⟨fun a i j => ?_,fun ⟨a,i⟩ ⟨b,j⟩ => ?_,fun a b i j => ?_⟩,
      fun a i => ?_,fun a b i => ?_⟩ <;> cases i using Fin.addCases <;> try cases j using Fin.addCases
    all_goals simp only [Fin.append_left,Fin.append_right,cmp dif,cmp dif.symm,
      sub (pm _ _),(mem_sdiff.1 (ym _ _)).1]
    exacts [fun h => po a h, fun _ => sep (pm _ _) (ym _ _),
      fun h => by simp [Fin.lt_def] at h; omega, fun h => yo a (by simpa using h),
      fun h => by cases @pi (a,_) (b,_) h; rfl, fun h => absurd h (sep (pm _ _) (ym _ _)).ne,
      fun h => absurd h (sep (pm _ _) (ym _ _)).ne', fun h => by cases @yi (a,_) (b,_) h; rfl,
      pp .., by rw [pb a b, yb a b], by rw [pb a b, yb a b], yp .., pb .., yb ..]

end
