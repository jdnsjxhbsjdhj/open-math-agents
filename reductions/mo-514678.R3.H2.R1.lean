import OMAReductions.R_mo_514678_R3

/-!
# Counting completions by deleting labels

Credit: @GTXFerrari
Source: https://mathoverflow.net/questions/514678
Source: https://github.com/lefttosolve2/open-math-agents/pull/327127
Credit: @Qwert-ly for the rows, scaled tail and the boundary conditions

Fix the four integers specifying the rows and the tail. Form the finite
set A of labels that neither part visits. For each B ⊆ A, forbid the
labels in B. Count walks on ordered pairs, allowing repetitions. A step
from (x,y) to (y,z) tests just one discriminant, with either sign allowed.
The terminal weight checks the two turns into the scaled tail.

The alternating sum over B cancels walks that miss a required label.
H1 is the finite sum identity for taking one step in this sieve. H2 is
a scalar nonvanishing problem with no unknown ordering. For each banned
set the recurrence only needs the previous layer of pair counts. Thus
with s labels and l steps the scalar can be evaluated in polynomial space
and O(2^s (l+1) (s+2)^3) arithmetic operations once the turns are tabulated.

The proof extracts one label at a time from a nonzero signed sum. A label
already used remains available in the walk count, but is removed from
the set still required. This distinction matters for the cancellation.
-/

namespace OMA.R_mo_514678_R3_H2_R1

/-- Move the first choice outside the inclusion-exclusion sum. -/
def H1 : Prop := ∀ (A U : Finset ℤ) (w : Finset ℤ → ℤ → ℤ),
  (∑ B ∈ U.powerset, (-1:ℤ)^B.card * ∑ z ∈ A \ B, w B z) =
    ∑ z ∈ A, ∑ B ∈ (U.erase z).powerset, (-1:ℤ)^B.card * w B z

open scoped Classical in
/-- For some row and tail parameters the signed walk count does not vanish. -/
def H2 : Prop := ∀ m : ℕ, 129 < m → ¬ 3 ∣ m →
  ∃ a r d k : ℕ,
    (a ∈ [0,11,12,16,18,23,32,36,64] ∨ (129 < a ∧ 3 ∣ a)) ∧
    let l := 2*m-(3*r+2*a)
    0 < r ∧ 0 < d ∧ (k = 0 ↔ a = 0) ∧ 3*r+2*a ≤ 2*m ∧ 2*l ≤ 3*m ∧
    let t := (m:ℤ)-3*r*d
    let u := k*(2*(a:ℤ))
    let v := k*((a:ℤ)-2)
    let A := (Finset.Icc 1 (2*(m:ℤ))).filter fun x =>
      (∀ i : ℕ, i < r → let q := (m:ℤ)-3*i*d;
        x ≠ 2*q ∧ x ≠ q-2*d ∧ x ≠ q-d) ∧
      (∀ y : ℤ, 1 ≤ y → y ≤ 2*(a:ℤ) → x ≠ k*y)
    let ok := fun x y z : ℤ => IsSquare (y^2-4*x*z) ∨ IsSquare (y^2+4*x*z)
    let count := Nat.rec (motive := fun _ => Finset ℤ → ℤ → ℤ → ℤ)
      (fun _ x y => if ok x y u ∧ ok y u v then 1 else 0)
      (fun _ f S x y => ∑ z ∈ S, if ok x y z then f S y z else 0)
    (∑ B ∈ A.powerset, (-1:ℤ)^B.card * count l (A \ B) (t+d) (t+2*d)) ≠ 0

open scoped Classical in
theorem extract_walk (hs : H1) (ok : ℤ → ℤ → ℤ → Prop)
    [∀ x y z, Decidable (ok x y z)] (u v : ℤ)
    (A U : Finset ℤ) (l : ℕ) (x y : ℤ)
    (h :
      let count := Nat.rec (motive := fun _ => Finset ℤ → ℤ → ℤ → ℤ)
        (fun _ a b => if ok a b u ∧ ok b u v then 1 else 0)
        (fun _ f S a b => ∑ z ∈ S, if ok a b z then f S b z else 0)
      (∑ B ∈ U.powerset, (-1:ℤ)^B.card * count l (A \ B) x y) ≠ 0) :
    ∃ c : ℕ → ℤ, c 0 = x ∧ c 1 = y ∧ c (l+2) = u ∧ c (l+3) = v ∧
      (∀ p ∈ U, ∃ i < l, c (i+2) = p) ∧
      (∀ i < l, c (i+2) ∈ A) ∧
      ∀ i < l+2, ok (c i) (c (i+1)) (c (i+2)) := by
  let F := Nat.rec (motive := fun _ => Finset ℤ → ℤ → ℤ → ℤ)
    (fun _ a b => if ok a b u ∧ ok b u v then 1 else 0)
    (fun _ f S a b => ∑ z ∈ S, if ok a b z then f S b z else 0)
  change (∑ B ∈ U.powerset, (-1:ℤ)^B.card * F l (A \ B) x y) ≠ 0 at h
  induction l generalizing x y U with
  | zero =>
    change (∑ B ∈ U.powerset, (-1:ℤ)^B.card *
      (if ok x y u ∧ ok y u v then 1 else 0)) ≠ 0 at h
    rw [← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card] at h
    have empty : U = ∅ := by
      by_contra ne
      simp [ne] at h
    have end_ok : ok x y u ∧ ok y u v := by
      by_contra ne
      simp [ne] at h
    refine ⟨fun i => if i = 0 then x else if i = 1 then y else if i = 2 then u else v,
      rfl,rfl,rfl,rfl,by simp [empty],fun i hi => by omega,?_⟩
    rintro (_|(_|i)) hi
    · exact end_ok.1
    · exact end_ok.2
    · omega
  | succ l ih =>
    let w := fun (B : Finset ℤ) (z : ℤ) =>
      if ok x y z then F l (A \ B) y z else 0
    change (∑ B ∈ U.powerset, (-1:ℤ)^B.card * ∑ z ∈ A \ B, w B z) ≠ 0 at h
    rw [hs A U w] at h
    obtain ⟨z,hz,nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have step : ok x y z := by
      by_contra ne
      simp [w,ne] at nonzero
    simp only [w,if_pos step] at nonzero
    obtain ⟨g,g0,g1,gu,gv,cover,inside,valid⟩ := ih (U.erase z) y z nonzero
    refine ⟨fun i => Nat.casesOn i x g,rfl,g0,gu,gv,?_,?_,?_⟩
    · intro p hp
      by_cases e : p = z
      · exact ⟨0,by omega,g1.trans e.symm⟩
      obtain ⟨i,hi,hit⟩ := cover p (Finset.mem_erase.mpr ⟨e,hp⟩)
      exact ⟨i+1,Nat.succ_lt_succ hi,hit⟩
    · rintro (_|i) hi
      · exact show g 1 ∈ A from g1.symm ▸ hz
      · exact inside i (by omega)
    · rintro (_|i) hi
      · change ok x (g 0) (g 1)
        rwa [g0,g1]
      · exact valid i (by omega)

theorem main : H1 → H2 → OMA.R_mo_514678_R3.H2 := by
  classical
  intro hs counts m hm hd
  obtain ⟨a,r,d,k,anchor,hr,hdpos,scale,fit,length,nonzero⟩ := counts m hm hd
  let l := 2*m-(3*r+2*a)
  let t := (m:ℤ)-3*r*d
  let A := (Finset.Icc 1 (2*(m:ℤ))).filter fun x =>
    (∀ i : ℕ, i < r → let q := (m:ℤ)-3*i*d;
      x ≠ 2*q ∧ x ≠ q-2*d ∧ x ≠ q-d) ∧
    (∀ y : ℤ, 1 ≤ y → y ≤ 2*(a:ℤ) → x ≠ k*y)
  let ok := fun x y z : ℤ => IsSquare (y^2-4*x*z) ∨ IsSquare (y^2+4*x*z)
  let _ : ∀ x y z, Decidable (ok x y z) := fun x y z => by unfold ok; infer_instance
  obtain ⟨c,c0,c1,cu,cv,cover,_,turns⟩ :=
    extract_walk hs ok (k*(2*(a:ℤ))) (k*((a:ℤ)-2)) A A l (t+d) (t+2*d) nonzero
  refine ⟨a,r,d,k,anchor,hr,hdpos,scale,fit,length,c,c0,c1,cu,cv,?_,turns⟩
  intro x hx hu miss skip
  exact cover x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx,hu⟩,miss,skip⟩)

end OMA.R_mo_514678_R3_H2_R1
