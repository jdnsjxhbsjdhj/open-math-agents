import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R2

namespace OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R2_H2_R1

/-- A supporting line on a long suffix. Maximize a(i) - C*i over i ≥ L.
The height bound forces the maximizer to lie before 2*L. -/
def H1 : Prop :=
  ∀ (C L k : ℕ), 0 < L → 3 * L ≤ k →
    ∀ a : Fin k → ℕ, (∀ i, a i < C * L) →
    ∃ s : Fin k, L ≤ s.val ∧ s.val < 2 * L ∧
      ∀ j : Fin k, s ≤ j → a j ≤ a s + C * (j.val - s.val)

/-- Convex rulers with controlled gaps cannot be Sidon. The first gap is
at least the length, and the excess of gap i over it lies in [i,C*i].
Only collisions of disjoint stretches need be found. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ B : ℕ, ∀ L ≥ B, ∀ f : ℕ → ℕ,
    (∀ i < L, f i < f (i+1)) →
    (let d := fun i : ℕ => f (i+1) - f i
     L ≤ d 0 ∧ d 0 < C * L ∧
     (∀ i j : ℕ, i < j → j < L → d i < d j) ∧
     (∀ i < L, d i ≤ d 0 + C * i)) →
    ∃ p q r t : ℕ, p < q ∧ q ≤ r ∧ r < t ∧ t ≤ L ∧ f p + f t = f q + f r

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R2.H2 := by
  intro line ruler M hM
  obtain ⟨B, hb⟩ := ruler (6*M) (by omega)
  refine ⟨M * (3*(B+1)), ?_⟩
  intro n hn k hk a ha bounds
  have hK : 3*(B+1) < k := Nat.lt_of_mul_lt_mul_left (hn.trans_lt hk)
  let L := k / 3
  have hL : B < L := by unfold L; omega
  have h3 : 3*L ≤ k := by unfold L; omega
  have h6 : k ≤ 6*L := by unfold L; omega
  have upper : ∀ i, a i < 6*M*L := by
    intro i
    calc
      a i ≤ n := (bounds i).2
      _ < M*k := hk
      _ ≤ M*(6*L) := Nat.mul_le_mul_left _ h6
      _ = _ := by ring
  by_contra bad
  have strict : StrictMono a := by
    intro i j hij
    apply lt_of_le_of_ne (ha hij.le)
    intro he
    exact bad ⟨i,i,j,j,le_rfl,le_rfl,Or.inl hij.ne,by simp [he]⟩
  obtain ⟨s, hs, hs', slope⟩ := line (6*M) L k (by omega) h3 a upper
  have low : L ≤ a s := by
    have aux : ∀ m : ℕ, ∀ h : m < k, m ≤ a ⟨m,h⟩ := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro h
        have hm : m < k := by omega
        exact Nat.succ_le_of_lt ((ih hm).trans_lt (strict (show (⟨m,hm⟩ : Fin k) < ⟨m+1,h⟩ from Nat.lt_succ_self m)))
    exact hs.trans (aux s.val s.isLt)
  let S := fun m : ℕ => Finset.univ.filter (fun i : Fin k => i.val < s.val + m)
  let f := fun m : ℕ => ∑ i ∈ S m, a i
  have stretch (p q : ℕ) (hp : p < q) (hq : q ≤ L) :
      f q = f p + ∑ i ∈ Finset.Icc (⟨s.val+p, by omega⟩ : Fin k)
        ⟨s.val+q-1, by omega⟩, a i := by
    let T := Finset.Icc (⟨s.val+p, by omega⟩ : Fin k) ⟨s.val+q-1, by omega⟩
    have eq : S q = S p ∪ T := by
      ext i
      simp [S,T,Fin.le_def]
      omega
    have dis : Disjoint (S p) T := by
      rw [Finset.disjoint_left]
      intro i
      simp [S,T,Fin.le_def]
      omega
    exact (congrArg (fun U : Finset (Fin k) => ∑ i ∈ U, a i) eq).trans (Finset.sum_union dis)
  have step (i : ℕ) (hi : i < L) :
      f (i+1) = f i + a ⟨s.val+i, by omega⟩ := by
    simpa [← Nat.add_assoc] using stretch i (i+1) (by omega) hi
  have gap (i : ℕ) (hi : i < L) :
      f (i+1) - f i = a ⟨s.val+i, by omega⟩ := by rw [step i hi, Nat.add_sub_cancel_left]
  have inc : ∀ i < L, f i < f (i+1) := by
    intro i hi
    rw [step i hi]
    exact Nat.lt_add_of_pos_right (bounds _).1
  specialize hb L hL.le f inc
  dsimp only at hb
  rw [gap 0 (by omega)] at hb
  obtain ⟨p,q,r,t,hp,hq,hr,ht,e⟩ := hb ⟨low,upper s,by
    intro i j hij hj
    rw [gap i (by omega), gap j hj]
    exact strict (Fin.mk_lt_mk.mpr (by omega)),by
    intro i hi
    rw [gap i hi]
    simpa using slope ⟨s.val+i, by omega⟩ (by simp [Fin.le_def])⟩
  have e1 := stretch p q hp (by omega)
  have e2 := stretch r t hr ht
  refine bad ⟨⟨s.val+p,by omega⟩,⟨s.val+q-1,by omega⟩,
    ⟨s.val+r,by omega⟩,⟨s.val+t-1,by omega⟩,?_,?_,Or.inl ?_,?_⟩
  · simp only [Fin.le_def]; omega
  · simp only [Fin.le_def]; omega
  · simp; omega
  · omega

end OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R2_H2_R1
