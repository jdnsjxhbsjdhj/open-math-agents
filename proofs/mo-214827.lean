import OMAStatements.S_mo_214827
open OMA.S_mo_214827

private theorem spanChart {R : Type} [CommRing R] (u v t s r : R)
    (hi : incidence u v t 1 s) (hs : s*r = 1) (c : ℕ × ℕ × ℕ →₀ ℤ) :
    ∃ x ∈ Subring.closure ({u,s} : Set R),
      ∃ y ∈ Subring.closure ({v,r} : Set R), chart u s r c = x-y := by
  let A := Subring.closure ({u,s} : Set R)
  let B := Subring.closure ({v,r} : Set R)
  have hA : u ∈ A := Subring.subset_closure (by simp)
  have hS : s ∈ A := Subring.subset_closure (by simp)
  have hV : v ∈ B := Subring.subset_closure (by simp)
  have hR : r ∈ B := Subring.subset_closure (by simp)
  obtain ⟨_,ht,hv⟩ := hi
  have hU : u ∈ B := by
    have e : u = (v*r+2)*r := by
      linear_combination -r * ht - r^2 * hv - (u + (t-2)*r) * hs
    rw [e]
    exact B.mul_mem (B.add_mem (B.mul_mem hV hR) (by simp)) hR
  unfold chart Finsupp.sum
  generalize c.support = S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,A.zero_mem,0,B.zero_mem,by simp⟩
  | @insert n S hn ih =>
    rw [Finset.sum_insert hn]
    obtain ⟨x,hx,y,hy,hxy⟩ := ih
    rw [hxy]
    dsimp only
    rw [mul_assoc _ (s^n.2.1)]
    rcases le_total n.2.2 n.2.1 with h|h
    · have e : s^n.2.1 * r^n.2.2 = s^(n.2.1 - n.2.2) := by
        calc
          _ = s^(n.2.1 - n.2.2) * (s*r)^n.2.2 := by
            rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
          _ = _ := by simp [hs]
      rw [e]
      exact ⟨_,A.add_mem (A.mul_mem (A.mul_mem (intCast_mem A (c n)) (A.pow_mem hA n.1))
        (A.pow_mem hS (n.2.1-n.2.2))) hx,y,hy,by ring⟩
    · have e : s^n.2.1 * r^n.2.2 = r^(n.2.2 - n.2.1) := by
        calc
          _ = (s*r)^n.2.1 * r^(n.2.2 - n.2.1) := by
            rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le h]
          _ = _ := by simp [hs]
      rw [e]
      exact ⟨x,hx,_,B.sub_mem hy (B.mul_mem (B.mul_mem (intCast_mem B (c n))
        (B.pow_mem hU n.1)) (B.pow_mem hR (n.2.2-n.2.1))),by ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_214827.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro R inst u v t s r
    unfold incidence
    simp only [mul_one]
    constructor
    · constructor
      · rintro ⟨_,rfl,h⟩
        exact ⟨rfl,h⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨by ring,rfl,rfl⟩
    · constructor
      · rintro ⟨_,hu,hv⟩
        have e : t = v*r+2 := by linear_combination -hv
        rw [e] at hu
        exact ⟨e,hu.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨by ring,rfl,by ring⟩
  · intro R inst u v t h hh he
    refine ⟨by linear_combination hh,?_,?_,?_⟩
    · intro k hk
      exact ⟨he,by linear_combination u * hk,by linear_combination k*he + (t-2)*hk⟩
    · intro k hk
      exact ⟨he,by linear_combination -k*he - t*hk,by linear_combination -v*hk⟩
    · rintro a b c d ⟨_,ha,hb⟩ ⟨_,hc,hd⟩
      have ht : t*(a*d-b*c) = 0 := by linear_combination d*ha - b*hc
      have hv : (t-2)*(a*d-b*c) = 0 := by linear_combination c*hb - a*hd
      linear_combination h*ht - h*hv - (a*d-b*c)*hh
  · intro R inst u v t s r hi hs c
    exact spanChart u v t s r hi hs c
  · intro R inst a b
    have h : (2:R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
    simp [incidence,h]
  · refine ⟨Finsupp.single 0 1,?_,by simp⟩
    intro i hi
    simp [ne_of_lt hi]
  · intro f
    refine ⟨f.filter (0 ≤ ·), -(f.filter (· < 0)), ?_, ?_, ?_⟩
    · intro i hi
      simp [not_le.mpr hi]
    · intro i hi
      simp [not_lt.mpr hi]
    · ext i
      rcases lt_or_ge i 0 with h|h
      · simp [h,not_le.mpr h]
      · simp [h,not_lt.mpr h]
  · intro x y hx hy h
    obtain rfl := sub_eq_zero.mp h
    have e : x = 0 := by
      ext i
      exact (lt_or_ge i 0).elim (hx i) (hy i)
    exact ⟨e,e⟩
