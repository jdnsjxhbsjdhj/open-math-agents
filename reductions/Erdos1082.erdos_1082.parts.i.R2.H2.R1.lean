import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R2

/-! Encode each point by its squared distances to three fixed points. -/

namespace OMA.R_Erdos1082_erdos_1082_parts_i_R2_H2_R1

open Finset

/-- Reconstruction from a nonsingular two-vector block. -/
def H1 : Prop :=
  -- The two inner products with the chosen equal-length vectors, doubled.
  let U (r : ℝ) (x : (ℝ × ℝ × ℝ)) := r + x.1 - x.2.1
  let V (r : ℝ) (x : (ℝ × ℝ × ℝ)) := r + x.1 - x.2.2
  -- Invert the two-vector Gram block with diagonal 2r and off-diagonal 2r-s.
  let gap (r s : ℝ) (x y : (ℝ × ℝ × ℝ)) : ℝ :=
    x.1 + y.1 -
      (2*r*(U r x * U r y + V r x * V r y) -
        (2*r-s)*(U r x * V r y + V r x * U r y)) / (4*r*r - (2*r-s)^2)
  ∀ (n : ℕ) (G : Matrix (Fin n) (Fin n) ℝ), G.rank ≤ 2 →
    ∀ (a b i j : Fin n) (r s : ℝ) (x y : (ℝ × ℝ × ℝ)),
    0 < 4*r*r - (2*r-s)^2 →
    G a a = 2*r → G b b = 2*r → G a b = 2*r-s → G b a = 2*r-s →
    G i a = U r x → G i b = V r x → G a j = U r y → G b j = V r y →
    x.1 + y.1 - G i j = gap r s x y

theorem reconstruction : H1 := by
  unfold H1
  intro U V gap n G hg a b i j r s x y hp haa hbb hab hba hia hib haj hbj
  have hdet : (G.submatrix ![a,b,i] ![a,b,j]).det = 0 := by
    by_contra h
    have hle := (G.rank_submatrix_le ![a,b,i] ![a,b,j]).trans hg
    rw [Matrix.rank_of_det_ne_zero h] at hle
    simp at hle
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.submatrix_apply] at hdet
  simp [haa, hbb, hab, hba,
    hia, hib, haj, hbj] at hdet
  unfold gap
  congr 1
  apply (eq_div_iff hp.ne').2
  linear_combination hdet

/-- Bound the size of a compatible subset of the finite label grid.
The three frame codes and a third neighbor on the same circle are required. -/
def H2 : Prop :=
  -- The two inner products with the chosen equal-length vectors, doubled.
  let U (r : ℝ) (x : (ℝ × ℝ × ℝ)) := r + x.1 - x.2.1
  let V (r : ℝ) (x : (ℝ × ℝ × ℝ)) := r + x.1 - x.2.2
  -- Invert the two-vector Gram block with diagonal 2r and off-diagonal 2r-s.
  let gap (r s : ℝ) (x y : (ℝ × ℝ × ℝ)) : ℝ :=
    x.1 + y.1 -
      (2*r*(U r x * U r y + V r x * V r y) -
        (2*r-s)*(U r x * V r y + V r x * U r y)) / (4*r*r - (2*r-s)^2)
  ∀ (S : Finset ℝ), (∀ t ∈ S, IsAlgebraic ℚ t) →
    ∀ r ∈ S, ∀ s ∈ S, 0 < r → 0 < s → 0 < 4*r*r - (2*r-s)^2 →
    ∀ C : Finset (ℝ × ℝ × ℝ),
      (∀ x ∈ C, x.1 ∈ insert 0 S ∧ x.2.1 ∈ insert 0 S ∧ x.2.2 ∈ insert 0 S) →
      (0,r,r) ∈ C → (r,0,s) ∈ C → (r,s,0) ∈ C →
      (∃ x ∈ C, x.1 = r ∧ 0 < x.2.1 ∧ 0 < x.2.2) →
      (∀ x ∈ C, gap r s x x = 0) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → gap r s x y ∈ S ∧ 0 < gap r s x y) →
      (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → y ≠ z → x ≠ z →
        0 < 4 * gap r s x y * gap r s x z -
          (gap r s x y + gap r s x z - gap r s y z)^2) →
      C.card ≤ 2*S.card + 1

theorem main : H1 → H2 → OMA.R_Erdos1082_erdos_1082_parts_i_R2.H2 := by
  classical
  intro recov bound d S hs alg D diag symmD entry tri
  by_contra! low
  let T := (univ : Finset (Fin (2*d+2))).erase 0
  have ht (i) (hi : i ∈ T) : 0 ≠ i := (mem_erase.mp hi).1.symm
  have size : S.card * 2 < T.card := by
    simp [T, card_erase_of_mem]
    omega
  obtain ⟨r,hr,hfiber⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := D 0) (fun i hi => (entry 0 i (ht i hi)).1) size
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp hfiber
  obtain ⟨ta,ra⟩ := mem_filter.mp ha
  obtain ⟨tb,rb⟩ := mem_filter.mp hb
  obtain ⟨tc,rc⟩ := mem_filter.mp hc
  -- The two inner products with the chosen equal-length vectors, doubled.
  let U (r : ℝ) (x : (ℝ × ℝ × ℝ)) := r + x.1 - x.2.1
  let V (r : ℝ) (x : (ℝ × ℝ × ℝ)) := r + x.1 - x.2.2
  -- Invert the two-vector Gram block with diagonal 2r and off-diagonal 2r-s.
  let gap (r s : ℝ) (x y : (ℝ × ℝ × ℝ)) : ℝ :=
    x.1 + y.1 -
      (2*r*(U r x * U r y + V r x * V r y) -
        (2*r-s)*(U r x * V r y + V r x * U r y)) / (4*r*r - (2*r-s)^2)
  let s := D a b
  have pos : 0 < 4*r*r - (2*r-s)^2 := by
    simpa [ra,rb,two_mul,s] using tri 0 a b (ht a ta) ab (ht b tb)
  let f := fun i => (D 0 i, D a i, D b i)
  let G := Matrix.of fun i j => D 0 i + D 0 j - D i j
  have eq (i j) : gap r s (f i) (f j) = D i j := by
    have h := recov _ G low a b i j r s (f i) (f j) pos
      (by simp [G,ra,diag,two_mul]) (by simp [G,rb,diag,two_mul])
      (by simp [G,ra,rb,two_mul,s]) (by simp [G,ra,rb,two_mul,s,symmD b a])
      (by simp [G,f,ra,symmD i a,add_comm])
      (by simp [G,f,rb,symmD i b,add_comm])
      (by simp [G,f,ra]) (by simp [G,f,rb])
    change (f i).1 + (f j).1 - G i j = gap r s (f i) (f j) at h
    rw [← h]
    simp [G,f]
  have inj : Function.Injective f := by
    intro i j h
    by_contra ne
    have hp := (entry i j ne).2
    rw [← eq i j,h,eq,diag] at hp
    exact lt_irrefl _ hp
  have grid (i j) : D i j ∈ insert 0 S := by
    by_cases h : i = j
    · simp [h,diag]
    exact mem_insert_of_mem (entry i j h).1
  have h := bound S alg r hr s (entry a b ab).1 (ra ▸ (entry 0 a (ht a ta)).2)
    (entry a b ab).2 pos (univ.image f)
  have lim : (univ.image f).card ≤ 2*S.card + 1 := by
    apply h
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨grid _ _,grid _ _,grid _ _⟩
    · exact mem_image.mpr ⟨0,mem_univ _,by simp [f,diag,symmD a 0,symmD b 0,ra,rb]⟩
    · exact mem_image.mpr ⟨a,mem_univ _,by simp [f,diag,symmD b a,ra,s]⟩
    · exact mem_image.mpr ⟨b,mem_univ _,by simp [f,diag,rb,s]⟩
    · exact ⟨f c,mem_image_of_mem _ (mem_univ _),rc,(entry a c ac).2,(entry b c bc).2⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      change gap r s (f i) (f i) = 0
      rw [eq,diag]
    · intro x hx y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      change f i ≠ f j → gap r s (f i) (f j) ∈ S ∧ 0 < gap r s (f i) (f j)
      rw [eq]
      exact fun ne => entry i j (ne ∘ congrArg f)
    · intro x hx y hy z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      obtain ⟨k,_,rfl⟩ := mem_image.mp hz
      change f i ≠ f j → f j ≠ f k → f i ≠ f k →
        0 < 4 * gap r s (f i) (f j) * gap r s (f i) (f k) -
          (gap r s (f i) (f j) + gap r s (f i) (f k) - gap r s (f j) (f k))^2
      simp only [eq]
      exact fun ij jk ik => tri i j k (ij ∘ congrArg f) (jk ∘ congrArg f) (ik ∘ congrArg f)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at lim
  omega

end OMA.R_Erdos1082_erdos_1082_parts_i_R2_H2_R1
