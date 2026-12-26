import OMAReductions.R_oeis_a116473_R2

/-!
# A116473. Separate the ends of a finite residue cover

-- Credit: @AvPrince26

Use the profile arithmetic of mariebks in the parent reduction.
For a hook with first row w and t further rows of size one, write s
for the sum of its profile and D for the sum of the first w prefix sums.
Then s = 1 + w(t+1) and 2D+s = ws+w+1.

Every fixed nonnegative integer is hit by hooks of unbounded mass.
In contrast, for K positive the largest mass of any hook hitting -K
is exactly 4K+1. The witness has rows [2K,1].

It therefore suffices to address the negative integers and to cover
the middle residues of a suitably divisible finite modulus, allowing
a fixed number of missing residues at each end. Both tasks are open.
Neither task quantifies over coherent residue systems.
-/

namespace OMA.R_oeis_a116473_R2_H2_R1

/-- Hit each negative integer with unbounded mass. -/
def H1 : Prop :=
  let p := fun l : List ℕ => l.foldr
    (fun w a => (List.range (w+1)).map fun j => ((a : List ℕ).take (j+1)).sum) [1]
  ∀ K : ℕ, 0 < K → ∀ B : ℕ, ∃ l : List ℕ,
    let s := (p l).sum
    let D := ((List.range (l.headD 0)).map fun i => ((p l).take (i+1)).sum).sum
    l.SortedGE ∧ (∀ i ∈ l, 0 < i) ∧ B < s ∧ s ∣ D+K

/-- For each lower bound on mass, cover a central interval by congruences
whose moduli divide M. The number of omitted residues at either end can
depend on B but is independent of the requested divisor L of M. -/
def H2 : Prop :=
  let p := fun l : List ℕ => l.foldr
    (fun w a => (List.range (w+1)).map fun j => ((a : List ℕ).take (j+1)).sum) [1]
  ∀ B : ℕ, ∃ C : ℕ, ∀ L : ℕ, 0 < L → ∃ M : ℕ, 0 < M ∧ L ∣ M ∧
    ∀ r : ℕ, C < r → r+C < M → ∃ l : List ℕ,
      let s := (p l).sum
      let D := ((List.range (l.headD 0)).map fun i => ((p l).take (i+1)).sum).sum
      l.SortedGE ∧ (∀ i ∈ l, 0 < i) ∧ B < s ∧ s ∣ M ∧ D % s = r % s

section
variable (p : List ℕ → List ℕ) (p0 : p [] = [1])
  (ps : ∀ w l, p (w :: l) = (List.range (w+1)).map fun j => ((p l).take (j+1)).sum)
include p0 ps

lemma column_prefix (t i : ℕ) :
    ((p (List.replicate t 1)).take (i+1)).sum = if i = 0 then 1 else t+1 := by
  induction t generalizing i with
  | zero => simp [p0]
  | succ t ih =>
    rw [List.replicate_succ,ps]
    have small : List.range 2 = [0,1] := by decide
    rw [small,List.map_cons,List.map_cons,List.map_nil,ih,ih]
    cases i <;> simp
    omega

lemma hook_profile (w t : ℕ) :
    p (w :: List.replicate t 1) = 1 :: List.replicate w (t+1) := by
  rw [ps]
  induction w with
  | zero => simp [List.range_succ,column_prefix p p0 ps]
  | succ w ih =>
    rw [List.range_succ,List.map_append,ih,List.map_singleton,column_prefix p p0 ps]
    simp [List.replicate_succ',List.cons_append]

lemma hook_formula (w t : ℕ) :
    let l := w :: List.replicate t 1
    let s := (p l).sum
    let D := ((List.range (l.headD 0)).map fun i => ((p l).take (i+1)).sum).sum
    s = 1+w*(t+1) ∧ 2*D+s = w*s+w+1 := by
  dsimp only [List.headD_cons]
  rw [hook_profile p p0 ps]
  have sm : (1 :: List.replicate w (t+1)).sum = 1+w*(t+1) := by
    simp [List.sum_replicate]
  refine ⟨sm,?_⟩
  rw [sm]
  have eq : ((List.range w).map fun i =>
      ((1 :: List.replicate w (t+1)).take (i+1)).sum) =
      (List.range w).map fun i => 1+i*(t+1) := by
    apply List.map_congr_left
    intro i hi
    simp [List.take_replicate,List.sum_replicate,min_eq_left (List.mem_range.mp hi).le]
  rw [eq]
  clear sm eq
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    nlinarith

lemma hook_bound (w t K : ℕ) (hk : 0 < K) :
    let l := w :: List.replicate t 1
    let s := (p l).sum
    let D := ((List.range (l.headD 0)).map fun i => ((p l).take (i+1)).sum).sum
    s ∣ D+K → s ≤ 4*K+1 := by
  intro l s D dv
  obtain ⟨eq,rel⟩ : s = 1+w*(t+1) ∧ 2*D+s = w*s+w+1 := hook_formula p p0 ps w t
  have d : s ∣ w+1+2*K := by
    apply (Nat.dvd_add_iff_right (dvd_mul_left s w)).mpr
    rw [show w*s+(w+1+2*K) = 2*(D+K)+s by omega]
    exact Nat.dvd_add (dvd_mul_of_dvd_right dv _) (dvd_refl _)
  by_cases zero : t = 0
  · rw [zero,zero_add,mul_one] at eq
    rw [show w+1=s by omega] at d
    have := Nat.le_of_dvd (show 0 < 2*K by omega) ((Nat.dvd_add_iff_right (dvd_refl s)).mpr d)
    omega
  · have := Nat.mul_le_mul_left w (show 2 ≤ t+1 by omega)
    have := Nat.le_of_dvd (show 0 < w+1+2*K by omega) d
    omega

lemma hook_sharp (K : ℕ) :
    let l := 2*K :: List.replicate 1 1
    let s := (p l).sum
    let D := ((List.range (l.headD 0)).map fun i => ((p l).take (i+1)).sum).sum
    s = 4*K+1 ∧ D+K = K*s := by
  intro l s D
  obtain ⟨eq,rel⟩ : s = 1+(2*K)*(1+1) ∧ 2*D+s = (2*K)*s+2*K+1 :=
    hook_formula p p0 ps (2*K) 1
  constructor
  · omega
  · nlinarith

lemma nonnegative (r B : ℕ) : ∃ l : List ℕ,
    let s := (p l).sum
    let D := ((List.range (l.headD 0)).map fun i => ((p l).take (i+1)).sum).sum
    l.SortedGE ∧ (∀ i ∈ l, 0 < i) ∧ B < s ∧ D % s = r % s := by
  cases r with
  | zero =>
    let w := 2*(B+1)
    refine ⟨w :: List.replicate 0 1,?_⟩
    intro s D
    obtain ⟨eq,rel⟩ : s = 1+w*(0+1) ∧ 2*D+s = w*s+w+1 := hook_formula p p0 ps w 0
    have hw : w = 2*(B+1) := rfl
    refine ⟨by simp [List.sortedGE_iff_pairwise],by simp [w],by omega,?_⟩
    have h : D = (B+1)*s := by rw [hw] at eq rel; nlinarith
    rw [h,Nat.mul_mod_left,Nat.zero_mod]
  | succ k =>
    let w := 2*k+1
    refine ⟨w :: List.replicate B 1,?_⟩
    intro s D
    obtain ⟨eq,rel⟩ : s = 1+w*(B+1) ∧ 2*D+s = w*s+w+1 := hook_formula p p0 ps w B
    have hw : w = 2*k+1 := rfl
    refine ⟨?_,?_,?_,?_⟩
    · rw [List.sortedGE_iff_pairwise,List.pairwise_cons]
      refine ⟨?_,List.pairwise_replicate.mpr (.inr le_rfl)⟩
      intro i hi
      rw [(List.mem_replicate.mp hi).2]
      show 1 ≤ w
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · rw [(List.mem_replicate.mp hi).2]
        decide
    · have := Nat.mul_le_mul_right (B+1) (show 1 ≤ w by omega)
      omega
    · have h : D = (k+1)+k*s := by rw [hw] at rel; nlinarith
      rw [h,Nat.add_mul_mod_self_right]

end

private lemma finite_bound (f : ℕ → ℕ) (n : ℕ) : ∃ t : ℕ, ∀ i ≤ n, f i ≤ t := by
  induction n with
  | zero => exact ⟨f 0,fun i hi => by rw [show i=0 by omega]⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨max t (f (n+1)),?_⟩
    intro i hi
    by_cases h : i ≤ n
    · exact (ht i h).trans (le_max_left _ _)
    · rw [show i=n+1 by omega]
      exact le_max_right _ _

theorem main : H1 → H2 → OMA.R_oeis_a116473_R2.H2 := by
  intro neg middle p p0 ps x hx B
  let s (l : List ℕ) := (p l).sum
  let D (l : List ℕ) :=
    ((List.range (l.headD 0)).map fun i => ((p l).take (i+1)).sum).sum
  have canonical : p = fun l : List ℕ => l.foldr
      (fun w a => (List.range (w+1)).map fun j => ((a : List ℕ).take (j+1)).sum) [1] := by
    funext l
    induction l with
    | nil => exact p0
    | cons w l ih => rw [ps,ih]; rfl
  unfold H1 at neg
  unfold H2 at middle
  rw [← canonical] at neg middle
  obtain ⟨C,hC⟩ := middle B
  -- Fix one witness for every lower and upper endpoint. A factorial
  -- forces all their masses to divide the modulus used in the middle.
  have pos (i : ℕ) : ∃ l : List ℕ, l.SortedGE ∧ (∀ j ∈ l, 0 < j) ∧
      B < s l ∧ D l % s l = i % s l := nonnegative p p0 ps i B
  have minus (i : ℕ) : ∃ l : List ℕ, l.SortedGE ∧ (∀ j ∈ l, 0 < j) ∧
      B < s l ∧ s l ∣ D l + (i+1) := neg (i+1) (Nat.succ_pos _) B
  choose f hf using pos
  choose g hg using minus
  obtain ⟨T,hT⟩ := finite_bound (fun i => s (f i) + s (g i)) C
  obtain ⟨M,hM,dM,cover⟩ := hC T.factorial (Nat.factorial_pos _)
  let r := (x (M-1)).val
  have hr : r < M := by
    have h : r < M-1+1 := (x (M-1)).isLt
    omega
  have compatible (l : List ℕ)
      (hb : B < s l) (dv : s l ∣ M) (eq : D l % s l = r % s l) :
      D l % s l = (x (s l - 1)).val := by
    have sub : s l-1+1 = s l := by omega
    have sub' : M-1+1 = M := by omega
    have compat := hx (s l-1) (M-1) (by rwa [sub,sub'])
    exact (eq.trans (congrArg (fun z : ℕ => r % z) sub.symm)).trans compat
  by_cases lo : r ≤ C
  · obtain ⟨hl,hp,hb,eq⟩ := hf r
    have dv : s (f r) ∣ M := dvd_trans
      (Nat.dvd_factorial (by omega) ((Nat.le_add_right (s (f r)) (s (g r))).trans (hT r lo))) dM
    exact ⟨f r,hl,hp,hb,compatible _ hb dv eq⟩
  by_cases hi : r+C < M
  · obtain ⟨l,hl,hp,hb,dv,eq⟩ := cover r (by omega) hi
    exact ⟨l,hl,hp,hb,compatible _ hb dv eq⟩
  let i := M-r-1
  have top : r+(i+1) = M := by unfold i; omega
  obtain ⟨hl,hp,hb,eq⟩ := hg i
  have dv : s (g i) ∣ M := dvd_trans
    (Nat.dvd_factorial (by omega) ((Nat.le_add_left (s (g i)) (s (f i))).trans (hT i (by omega)))) dM
  have congr : D (g i) ≡ r [MOD s (g i)] := by
    apply Nat.ModEq.add_right_cancel' (i+1)
    rw [top]
    exact eq.modEq_zero_nat.trans dv.modEq_zero_nat.symm
  exact ⟨g i,hl,hp,hb,compatible _ hb dv congr⟩

end OMA.R_oeis_a116473_R2_H2_R1
