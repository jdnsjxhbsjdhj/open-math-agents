import OMAReductions.R_Erdos85_erdos_85_R3

-- Reduction Erdos85.erdos_85.R3.H4.R1 of step Erdos85.erdos_85.R3.H4
-- Credit: @Falcury

/-
The odd square and the larger orders accept two different relaxations.
At the square one index can be omitted from all row tests except the norm
lower bound and from all off-diagonal constraints on X squared. At larger
orders the total energy deficit can be almost 8d−8.

Each failed row has deficit at least 4d−4 by parity, so at most one row
can fail. Every putative four-cycle has two opposite good rows sharing
a good neighbor. That neighbor fixes their common sign. Their inner
product is then at least two, even if the remaining neighbor is bad.
-/

namespace OMA.R_Erdos85_erdos_85_R3_H4_R1

open SimpleGraph Filter Finset Matrix OMA.R_Erdos85_erdos_85_R3
open scoped Classical

variable {n d : ℕ}

lemma costs (X : Matrix (Fin n) (Fin n) ℤ) (hs : Xᵀ = X)
    (_hd : 5 ≤ d) (hb : ∀ i, (d : ℤ) ≤ (X*X) i i) (i : Fin n) :
    let q := (X*X) i i
    let r := ∑ j, X i j
    0 ≤ q^2-r^2 ∧
    (q > |r| → 4*(d : ℤ)-4 ≤ q^2-r^2) ∧
    (q ≤ |r| + 1 → (∀ j, X i j = 0 ∨ X i j = 1) ∨ (∀ j, X i j = 0 ∨ X i j = -1)) := by
  intro q r
  let a := fun j => if 0 ≤ r then X i j else -X i j
  have ar : ∑ j, a j = |r| := by
    by_cases h : 0 ≤ r
    · simp [a,h,abs_of_nonneg h,r]
    · simp only [a,if_neg h,sum_neg_distrib]
      exact (abs_of_neg (not_le.mp h)).symm
  have aq : ∑ j, a j * a j = q := by
    unfold q
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    have e : X j i = X i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) hs
    unfold a
    split <;> simp [e]
  have point (j : Fin n) : 0 ≤ a j * a j - a j := by
    rcases le_or_gt (a j) 0 with h|h
    · exact sub_nonneg.mpr (h.trans (mul_self_nonneg _))
    nlinarith [show 1 ≤ a j by omega]
  have loss : ∑ j, (a j * a j - a j) = q - |r| := by
    rw [sum_sub_distrib,aq,ar]
  have lo : |r| ≤ q := sub_nonneg.mp (loss ▸ sum_nonneg (s := univ) (fun j _ => point j))
  have small (h : q ≤ |r| + 1) (j : Fin n) : a j = 0 ∨ a j = 1 := by
    have H := single_le_sum (f := fun k => a k * a k - a k) (s := univ)
      (fun k _ => point k) (mem_univ j)
    rw [loss] at H
    by_contra! hne
    rcases lt_or_ge (a j) 0 with ha|ha
    · nlinarith [show a j ≤ -1 by omega]
    nlinarith [show 2 ≤ a j by omega]
  refine ⟨by nlinarith [sq_abs r, abs_nonneg r],?_,?_⟩
  · intro h
    have hgap : |r| + 2 ≤ q := by
      by_contra! bad
      have hh := small (by omega)
      have e : q = |r| := by
        rw [← aq,← ar]
        apply sum_congr rfl
        intro j _
        rcases hh j with hj|hj <;> simp [hj]
      omega
    have hqd : (d : ℤ) ≤ q := hb i
    nlinarith [sq_abs r,abs_nonneg r,
      mul_nonneg (show 0 ≤ q-2-|r| by omega) (show 0 ≤ q-2+|r| by have := abs_nonneg r; omega)]
  · intro h
    by_cases hr : 0 ≤ r
    · exact Or.inl fun j => by simpa [a,hr] using small h j
    · right
      intro j
      have hh := small h j
      simp only [a,if_neg hr] at hh
      omega

lemma recover_except (X : Matrix (Fin n) (Fin n) ℤ) (hs : Xᵀ = X)
    (ht : ∀ i, X i i = 0) (hd : 5 ≤ d) (hn : 0 < n)
    (hb : ∀ i, (d : ℤ) ≤ (X*X) i i) (w : Fin n)
    (row : ∀ i, i ≠ w → (X*X) i i ≤ |∑ j, X i j| + 1)
    (off : ∀ i j, i ≠ w → j ≠ w → i ≠ j → (X*X) i j ≤ 1) :
    ∃ G : SimpleGraph (Fin n), ¬cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree := by
  have sym (i j) : X i j = X j i := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M j i) hs
  have good (i) (hi : i ≠ w) := (costs X hs hd hb i).2.2 (row i hi)
  have bin (i j : Fin n) : X i j = 0 ∨ X i j = 1 ∨ X i j = -1 := by
    by_cases hi : i = w
    · by_cases hj : j = w
      · rw [hi,hj]; exact Or.inl (ht w)
      rw [sym i j]
      rcases good j hj with h|h <;> specialize h i <;> tauto
    rcases good i hi with h|h <;> specialize h j <;> tauto
  let G : SimpleGraph (Fin n) := {
    Adj := fun i j => X i j ≠ 0
    symm := ⟨fun {i j} h => by rw [sym]; exact h⟩
    loopless := ⟨fun i h => h (ht i)⟩ }
  have impossible (i j a b : Fin n) (hi : i ≠ w) (hj : j ≠ w) (ha : a ≠ w)
      (hij : i ≠ j) (hab : a ≠ b)
      (ia : G.Adj i a) (ja : G.Adj j a) (ib : G.Adj i b) (jb : G.Adj j b) : False := by
    change X i a ≠ 0 at ia
    change X j a ≠ 0 at ja
    change X i b ≠ 0 at ib
    change X j b ≠ 0 at jb
    have same : X i a = X j a := by
      rw [sym i a] at ia ⊢
      rw [sym j a] at ja ⊢
      rcases good a ha with h|h <;> exact ((h i).resolve_left ia).trans ((h j).resolve_left ja).symm
    have rowVal (i : Fin n) (hi : i ≠ w) (hia : X i a ≠ 0) (k) :
        X i k = 0 ∨ X i k = X i a := by
      rcases good i hi with h|h <;> rw [(h a).resolve_left hia] <;> exact h k
    have pos (k) : 0 ≤ X i k * X k j := by
      rw [sym k j]
      rcases rowVal i hi ia k with h|h
      · simp [h]
      rcases rowVal j hj ja k with g|g
      · simp [g]
      rw [h,g,same]
      exact mul_self_nonneg _
    have bound := sum_le_sum_of_subset_of_nonneg (s := {a,b}) (t := univ)
      (subset_univ _) (f := fun k => X i k * X k j) (fun k _ _ => pos k)
    have low := off i j hi hj hij
    rw [Matrix.mul_apply] at low
    rw [sum_pair hab, sym a j,sym b j,(rowVal i hi ia b).resolve_left ib,
      (rowVal j hj ja b).resolve_left jb, same] at bound
    rcases good j hj with h|h <;> rw [(h a).resolve_left ja] at bound <;> omega
  refine ⟨G,avoid_of_common G ?_,?_⟩
  · intro i j a b hij ia ja ib jb
    by_contra hab
    by_cases hi : i = w
    · exact impossible a b j i (hi ▸ ia.ne.symm) (hi ▸ ib.ne.symm)
        (hi ▸ hij.symm) hab hij.symm ja.symm jb.symm ia.symm ib.symm
    by_cases hj : j = w
    · exact impossible a b i j (hj ▸ ja.ne.symm) (hj ▸ jb.ne.symm)
        hi hab hij ia.symm ib.symm ja.symm jb.symm
    by_cases ha : a = w
    · exact impossible i j b a hi hj (ha ▸ Ne.symm hab) hij (Ne.symm hab) ib jb ia ja
    exact impossible i j a b hi hj ha hij hab ia ja ib jb
  · let _ : NeZero n := ⟨hn.ne'⟩
    letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
    apply G.le_minDegree_of_forall_le_degree
    intro i
    have e : (X*X) i i = (G.adjMatrix ℤ * G.adjMatrix ℤ) i i := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply sum_congr rfl
      intro j _
      rw [adjMatrix_apply,adjMatrix_apply,sym j i]
      by_cases h : G.Adj i j
      · rw [if_pos h, if_pos h.symm]
        change X i j ≠ 0 at h
        rcases (bin i j).resolve_left h with h'|h' <;> norm_num [h']
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
        have he : X i j = 0 := not_not.mp h
        simp [he]
    have h := hb i
    rw [e,G.adjMatrix_mul_self_apply_self] at h
    exact_mod_cast h

/-- The odd square. Ignore one row and column of the inner-product
constraints. The remaining rows need only a linear bound. -/
def H1 : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ i : ℕ, d^2 = i+1 → Odd d →
    (∃ G : SimpleGraph (Fin i), ¬cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree) →
    (∀ m ≤ i+1+d+2, ∀ G : SimpleGraph (Fin m), d+1 ≤ G.minDegree → cycleGraph 4 ⊑ G) →
    (∀ q : ℕ, IsPrimePow q → d < q →
      (q=d+1 ∧ q^2 < i+1) ∨ i+1 < d*q + (if q%2=0 then 0 else (d+1)/2)) →
    ∃ (X : Matrix (Fin (i+1)) (Fin (i+1)) ℤ) (w : Fin (i+1)),
      Xᵀ = X ∧ (∀ a, X a a = 0) ∧ (∀ a, (d:ℤ) ≤ (X*X) a a) ∧
      (∀ a, a ≠ w → (X*X) a a ≤ |∑ b, X a b| + 1) ∧
      ∀ a b, a ≠ w → b ≠ w → a ≠ b → (X*X) a b ≤ 1

/-- Above the square, allow nearly four times the original deficit. -/
def H2 : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ i : ℕ, d^2 < i+1 →
    (∃ G : SimpleGraph (Fin i), ¬cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree) →
    (∀ m ≤ i+1+d+2, ∀ G : SimpleGraph (Fin m), d+1 ≤ G.minDegree → cycleGraph 4 ⊑ G) →
    (∀ q : ℕ, IsPrimePow q → d < q →
      (q=d+1 ∧ q^2 < i+1) ∨ i+1 < d*q + (if q%2=0 then 0 else (d+1)/2)) →
    ∃ X : Matrix (Fin (i+1)) (Fin (i+1)) ℤ, Xᵀ=X ∧ (∀ a, X a a=0) ∧
      (∀ a b, a≠b → (X*X) a b ≤ 1) ∧ (∀ a, (d:ℤ) ≤ (X*X) a a) ∧
      (∑ a, ((X*X) a a)^2)-(8*(d:ℤ)-8) < ∑ a, ∑ b, (X*X) a b

theorem main : H1 → H2 → OMA.R_Erdos85_erdos_85_R3.H4 := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  unfold OMA.R_Erdos85_erdos_85_R3.H4
  filter_upwards [h₁,h₂,eventually_ge_atTop 5] with d hsq hlarge hd
  intro i hi hg hflat hfield
  suffices ∃ G : SimpleGraph (Fin (i+1)), ¬cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree by
    obtain ⟨G,hG,hmin⟩ := this
    exact IntegralSquare.variable_realize hd hG hmin
  rcases hi with h|⟨h,ho⟩
  · obtain ⟨X,hs,ht,off,hb,he⟩ := hlarge i h hg hflat hfield
    let loss := fun a => ((X*X) a a)^2 - (∑ b, X a b)^2
    have low : (∑ a, loss a) < 8*(d:ℤ)-8 := by
      rw [IntegralSquare.energy_sum X hs] at he
      unfold loss
      rw [sum_sub_distrib]
      linarith
    have one : ∃ w, ∀ a, a ≠ w → (X*X) a a ≤ |∑ b, X a b| + 1 := by
      by_cases fail : ∃ w, |∑ b, X w b| < (X*X) w w
      · obtain ⟨w,hw⟩ := fail
        refine ⟨w,fun a ha => ?_⟩
        by_contra! hbad
        have hpair := sum_le_sum_of_subset_of_nonneg (s := {a,w}) (t := univ)
          (subset_univ _) (f := loss) (fun k _ _ => (costs X hs hd hb k).1)
        rw [sum_pair ha] at hpair
        have A : 4*(d:ℤ)-4 ≤ loss a := (costs X hs hd hb a).2.1 (by omega)
        have B : 4*(d:ℤ)-4 ≤ loss w := (costs X hs hd hb w).2.1 hw
        omega
      push Not at fail
      exact ⟨0,fun a _ => (fail a).trans (by omega)⟩
    obtain ⟨w,hw⟩ := one
    exact recover_except X hs ht hd (Nat.succ_pos _) hb w hw (fun i j _ _ => off i j)
  · obtain ⟨X,w,hs,ht,hb,row,off⟩ := hsq i h ho hg hflat hfield
    exact recover_except X hs ht hd (Nat.succ_pos _) hb w row off

end OMA.R_Erdos85_erdos_85_R3_H4_R1
