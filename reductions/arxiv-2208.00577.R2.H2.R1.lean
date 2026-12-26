import OMAReductions.R_arxiv_2208_00577_R2

/-!
One-cell deletion for the nonmaximal part of Hawkes, arXiv:2208.00577, §9.
The hook formulation is motivated by Blasiak, Haiman, Morse, Pun and
Seelinger, arXiv:2102.07931, Corollary 5.5.5, as suggested in the parent.
Here both the hook conversion and the geometric symmetry are explicit
remaining hypotheses. The shift of area is proved from the prefix heights.
-/

-- Credit: @kumagi

namespace OMA.R_arxiv_2208_00577_R2_H2_R1

open OMA.S_arxiv_2208_00577 Finset

/-- A local identity for one path. Each box is accounted for either
by the degree statistic or by the strict arm and leg inequalities. -/
def H1 : Prop :=
  ∀ r s : ℕ, 1 ≤ r → 2 ≤ s → Nat.Coprime r s →
    let good := fun x : Steps r s =>
      ∑ j : Fin s, if j.val+1 < s then
        ∑ c ∈ range (heightThrough x j),
          let arm := heightThrough x j - 1 - c
          let leg := (univ.filter (fun i : Fin s => i < j ∧ c < heightThrough x i)).card
          if s*arm < r*(leg+1) ∧ r*leg < s*(arm+1) then 1 else 0
      else 0
    ∀ x ∈ paths r s, degree x + good x = ∑ j : Fin s, (x j).val * (s-1-j.val)

/-- Symmetry on the smaller triangle, with its own area and hook statistics. -/
def H2 : Prop :=
  ∀ r s : ℕ, 1 ≤ r → 2 ≤ s → Nat.Coprime r s →
    let inside := fun x : Steps r s =>
      ∀ i : Fin s, i.val+1 < s → s * heightThrough x i + 2 ≤ r * (i.val+1)
    let gap := fun x : Steps r s =>
      ∑ i : Fin s, if i.val+1 < s then (r*(i.val+1)-2)/s - heightThrough x i else 0
    let good := fun x : Steps r s =>
      ∑ j : Fin s, if j.val+1 < s then
        ∑ c ∈ range (heightThrough x j),
          let arm := heightThrough x j - 1 - c
          let leg := (univ.filter (fun i : Fin s => i < j ∧ c < heightThrough x i)).card
          if s*arm < r*(leg+1) ∧ r*leg < s*(arm+1) then 1 else 0
      else 0
    (∑ x ∈ (paths r s).filter inside, qtMonomial (gap x) (good x)) =
      ∑ x ∈ (paths r s).filter inside, qtMonomial (good x) (gap x)

theorem special {r s : ℕ} (hs : 2 ≤ s) (co : Nat.Coprime r s) :
    ∃ p : Fin s, p.val+1 < s ∧ ∀ i : Fin s, i.val+1 < s →
      (r*(i.val+1))%s ≠ 0 ∧ ((r*(i.val+1))%s = 1 ↔ i = p) := by
  let f : Fin s → Fin s := fun i => ⟨(r*i.val)%s, Nat.mod_lt _ (by omega)⟩
  have inj : Function.Injective f := by
    intro i j e
    have he : r*i.val ≡ r*j.val [MOD s] := congrArg Fin.val e
    exact Fin.ext ((he.cancel_left_of_coprime co.symm).eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective inj ⟨1,by omega⟩
  have one : (r*k.val)%s = 1 := congrArg Fin.val hk
  have kp : 0 < k.val := by
    by_contra! h
    rw [show k.val = 0 by omega] at one
    simp at one
  refine ⟨⟨k.val-1, by omega⟩, by simp; omega, ?_⟩
  intro i hi
  constructor
  · intro e
    have eq : f ⟨i.val+1,hi⟩ = f ⟨0,by omega⟩ := by
      apply Fin.ext
      simpa [f] using e
    have := congrArg Fin.val (inj eq)
    simp at this
  · constructor
    · intro e
      have eq : f ⟨i.val+1,hi⟩ = f k := Fin.ext (e.trans one.symm)
      have hh : i.val+1 = k.val := congrArg Fin.val (inj eq)
      apply Fin.ext
      simp [← hh]
    · rintro rfl
      change r*(k.val-1+1)%s = 1
      rwa [Nat.sub_add_cancel kp]

theorem weights {r s : ℕ} (hs : 2 ≤ s) (x : Steps r s) :
    (∑ i : Fin s, if i.val+1 < s then heightThrough x i else 0) =
      ∑ j : Fin s, (x j).val * (s-1-j.val) := by
  let last : Fin s := ⟨s-1,by omega⟩
  have row (i : Fin s) :
      (if i.val+1 < s then heightThrough x i else 0) =
      ∑ j : Fin s, if i.val+1 < s then (if j ≤ i then (x j).val else 0) else 0 := by
    rw [sum_ite_irrel]
    simp [heightThrough]
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have eq : (∑ i : Fin s, if i.val+1 < s then (if j ≤ i then (x j).val else 0) else 0) =
      ∑ _i ∈ Ico j last, (x j).val := by
    have hh : Ico j last = univ.filter (fun i : Fin s => i.val+1 < s ∧ j ≤ i) := by
      apply Finset.ext
      intro i
      simp only [mem_Ico, mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def, last]
      omega
    rw [hh, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val+1 < s <;> simp [h]
  rw [eq, sum_const, smul_eq_mul, Fin.card_Ico, mul_comm]

theorem oneCell {s n h : ℕ} (hs : 2 ≤ s) (room : s*h+2 ≤ n) (rem : n%s ≠ 0) :
    n/s = h + ((n-2)/s-h) + (if n%s = 1 then 1 else 0) := by
  have low : h ≤ (n-2)/s := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [mul_comm]; omega)
  rw [Nat.add_sub_of_le low]
  have d := Nat.div_add_mod n s
  have e := Nat.mod_lt n (show 0 < s by omega)
  split
  · have a : 1 ≤ n/s := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [one_mul]
      by_contra! h'
      rw [Nat.mod_eq_of_lt h'] at *
      omega)
    have eq : (n-2)/s = n/s-1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.sub_mul, one_mul, mul_comm]
        omega
      · rw [Nat.sub_add_cancel a, mul_comm]
        omega
    omega
  · have eq : (n-2)/s = n/s := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm]; omega
      · rw [Nat.add_mul, one_mul, mul_comm]; omega
    omega

theorem shift {r s : ℕ} (hs : 2 ≤ s) (co : Nat.Coprime r s) (x : Steps r s)
    (hx : ∀ i : Fin s, i.val+1 < s → s * heightThrough x i + 2 ≤ r * (i.val+1)) :
    triangleCells r s = (∑ j : Fin s, (x j).val * (s-1-j.val)) +
      (∑ i : Fin s, if i.val+1 < s then (r*(i.val+1)-2)/s - heightThrough x i else 0) + 1 := by
  obtain ⟨p,hp,uni⟩ := special hs co
  have single : (∑ i : Fin s, if i = p then 1 else 0 : ℕ) = 1 := by simp
  rw [← weights hs x]
  unfold triangleCells
  conv_rhs => rhs; rw [← single]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val+1 < s
  · obtain ⟨nz,eq⟩ := uni i hi
    simp only [if_pos hi]
    rw [oneCell hs (hx i hi) nz]
    simp only [eq]
  · have ne : i ≠ p := by rintro rfl; contradiction
    simp [hi,ne]

theorem main : H1 → H2 → OMA.R_arxiv_2208_00577_R2.H2 := by
  classical
  intro hooks symm r s hr hs co
  let inside := fun x : Steps r s =>
      ∀ i : Fin s, i.val+1 < s → s * heightThrough x i + 2 ≤ r * (i.val+1)
  let gap := fun x : Steps r s =>
      ∑ i : Fin s, if i.val+1 < s then (r*(i.val+1)-2)/s - heightThrough x i else 0
  let good := fun x : Steps r s =>
      ∑ j : Fin s, if j.val+1 < s then
        ∑ c ∈ range (heightThrough x j),
          let arm := heightThrough x j - 1 - c
          let leg := (univ.filter (fun i : Fin s => i < j ∧ c < heightThrough x i)).card
          if s*arm < r*(leg+1) ∧ r*leg < s*(arm+1) then 1 else 0
      else 0
  let U := (paths r s).filter inside
  have mem : paths r s \ maximalPaths r s = U := by
    apply Finset.ext
    intro x
    simp only [maximalPaths, U, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨path, no⟩
      have dyck : IsDyck x := (mem_filter.mp path).2
      refine ⟨path, ?_⟩
      intro i hi
      have lt := dyck.2 i hi
      by_contra! h
      exact no ⟨path, i, hi, by omega⟩
    · rintro ⟨path, bound⟩
      refine ⟨path, ?_⟩
      rintro ⟨_, i, hi, e⟩
      have := bound i hi
      omega
  have stats (x : Steps r s) (hx : x ∈ U) :
      area x = gap x + 1 ∧ dinv x = good x := by
    obtain ⟨path, bound⟩ := mem_filter.mp hx
    have eq : triangleCells r s =
        (∑ j : Fin s, (x j).val * (s-1-j.val)) + gap x + 1 := shift hs co x bound
    have count : degree x + good x =
        ∑ j : Fin s, (x j).val * (s-1-j.val) := hooks r s hr hs co x path
    unfold dinv area
    omega
  have symmetry : (∑ x ∈ U, qtMonomial (gap x) (good x)) =
      ∑ x ∈ U, qtMonomial (good x) (gap x) := symm r s hr hs co
  have lhs : (∑ x ∈ U, qtMonomial (area x) (dinv x)) =
      MvPolynomial.X 0 * (∑ x ∈ U, qtMonomial (gap x) (good x)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [(stats x hx).1, (stats x hx).2]
    simp only [qtMonomial, pow_succ]
    ring
  have rhs : (∑ x ∈ U, qtMonomial (dinv x) (area x)) =
      MvPolynomial.X 1 * (∑ x ∈ U, qtMonomial (good x) (gap x)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [(stats x hx).1, (stats x hx).2]
    simp only [qtMonomial, pow_succ]
    ring
  rw [mem, lhs, rhs, symmetry, mul_left_comm]

end OMA.R_arxiv_2208_00577_R2_H2_R1
