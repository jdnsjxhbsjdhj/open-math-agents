import OMAReductions.R_mo_462058_R2

-- Reduction mo-462058.R2.H3.R1 of step mo-462058.R2.H3
-- Credit: @MonMothma1ABY

/-!
# Two consecutive distance layers and the first interaction of a partial reflection

Source: GSofer, https://mathoverflow.net/questions/462058
Statement by Brean0. We use a458312's Gram identity in #362018.
Timothy Chow and domotorp discussed layers and squared binomials.
See also follperson's radius-14 collision, vavo's next-layer tests,
perturbedmuffin's partial reflection observations (note 3129680)
and mariebks's flipped/unchanged partition for antichains.

Some counting and half-plane lemmas are shared with our earlier work.
Source: https://github.com/lefttosolve2/open-math-agents/pull/363644
Source: https://github.com/lefttosolve2/open-math-agents/pull/363791

The two reductions below use only the first two binomial moments
of the observations and are valid without any support restriction.

1. At the first radius d of a discrepancy in reflected-pair counts,
   the first moment isolates a bounded integer relation on squared
   binomial coefficients. Powers grow fast enough in the outer thirds
   that this relation must reach the middle third. At radius d+1 the
   same discrepancy contributes through all paths with one detour.
   H1 is a sufficient arithmetic test that no next row can absorb it.
   This condition is stronger than just ruling out actual colorings.
2. With counts fixed, split singly occupied pairs into those flipped
   and those preserved. Work below the diagonal. For any flipped u
   and preserved v, set m = max(u.x,v.x) + max(u.y,v.y). The shortest
   trip through both has length 2m. Equality of second moments forces
   some flipped and preserved pair within this budget to have opposite
   labels there. Interchange the colorings to force matching labels too.
   Thus at the minimum m there must be a tie with both signs. In
   particular, a unique earliest interaction is impossible.

The key local comparison (cone) propagates a strict contribution along
shortest paths while discarding all sources outside the time budget.
Antisymmetry kills boundary terms on the diagonal. This works even if
the signs farther away are arbitrary.
-/

namespace OMA.R_mo_462058_R2_H3_R1
open OMA.S_mo_462058 Finset

/-- Two consecutive rows of integer weights. A first disagreement must
reach the middle third. The second equation lets the next row change
arbitrarily within the binary multiplicity bounds. -/
def H1 : Prop :=
  ∀ (d : ℕ) (a b : ℕ → ℤ),
    (∀ i ≤ d, |a i| ≤ 2) → (∀ i ≤ d+1, |b i| ≤ 2) →
    (∀ i ≤ d, a (d-i) = a i) → (∀ i ≤ d+1, b (d+1-i) = b i) →
    (∀ i, 2*i = d → 2 ∣ a i) → (∀ i, 2*i = d+1 → 2 ∣ b i) →
    (∃ i ≤ d, d < 3*i ∧ 2*i ≤ d ∧ a i ≠ 0) →
    (∑ i ∈ range (d+1), a i * (d.choose i : ℤ)^2) = 0 →
    (∑ i ∈ range (d+1), a i * (2 * (d.choose i : ℤ) *
      (((i : ℤ)+1) * (d+2).choose (d-i) + (((d-i : ℕ) : ℤ)+1) * (d+2).choose i))) +
    (∑ i ∈ range (d+1+1), b i * ((d+1).choose i : ℤ)^2) ≠ 0

/-- Only a tie at the minimum interaction length is left. Work in
the strict half-plane. At that same minimum a flipped and a preserved
pair have equal f-labels, while another such choice has unequal ones. -/
def H2 : Prop :=
  ∀ (f g : Vertex → Bool) (m : ℕ),
    (∀ b : Bool, {v | f v = b}.Infinite) →
    (∀ b : Bool, {v | g v = b}.Infinite) →
    (∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) →
    (∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat) →
    (∀ u v : Vertex, u.2 < u.1 → v.2 < v.1 → f u ≠ g u → f v ≠ g (v.2,v.1) →
      m ≤ max u.1 v.1 + max u.2 v.2) →
    (∃ u v : Vertex, u.2 < u.1 ∧ v.2 < v.1 ∧ f u ≠ g u ∧ f v ≠ g (v.2,v.1) ∧
      max u.1 v.1 + max u.2 v.2 = m ∧ f u = f v) →
    (∃ u v : Vertex, u.2 < u.1 ∧ v.2 < v.1 ∧ f u ≠ g u ∧ f v ≠ g (v.2,v.1) ∧
      max u.1 v.1 + max u.2 v.2 = m ∧ f u ≠ f v) →
    False

namespace GridID
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

variable (P : ℕ → Vertex → ℚ)
  (P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0)
  (Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum)
  (Po : ∀ n v, n < v.1+v.2 ∨ n%2 ≠ (v.1+v.2)%2 → P n v = 0)
include P0 Ps Po

/-- A shortest return interleaves two lists of steps towards the axes. -/
lemma geoCount (v : Vertex) :
    P (v.1+v.2) v = ((v.1+v.2).choose v.1 : ℚ) := by
  suffices h : ∀ n a b : ℕ, a+b=n → P n (a,b) = (n.choose a : ℚ) from
    h _ _ _ rfl
  intro n
  induction n with
  | zero =>
    intro a b e
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp [P0]
  | succ n ih =>
    intro a b e
    rw [Ps]
    have h₁ := Po n (a+1,b) (Or.inl (by dsimp; omega))
    have h₂ := Po n (a,b+1) (Or.inl (by dsimp; omega))
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        simp [neighbors, h₁, h₂, ih 0 b (by omega)]
    | succ a =>
      cases b with
      | zero =>
        have h : a = n := by omega
        subst a
        simp [neighbors, h₁, h₂, ih n 0 rfl]
      | succ b =>
        simp [neighbors, h₁, h₂, ih a (b+1) (by omega), ih (a+1) b (by omega),
          Nat.choose_succ_succ]

/-- With two extra steps there is one step away from an axis. The two
summands distinguish which coordinate receives the extra pair. -/
lemma nextCount (v : Vertex) :
    P (v.1+v.2+2) v = ((v.1:ℚ)+1)*((v.1+v.2+2).choose v.2:ℚ) +
      ((v.2:ℚ)+1)*((v.1+v.2+2).choose v.1:ℚ) := by
  suffices h : ∀ n a b : ℕ, a+b=n → P (n+2) (a,b) =
      ((a:ℚ)+1)*((n+2).choose b:ℚ) + ((b:ℚ)+1)*((n+2).choose a:ℚ) from
    h _ _ _ rfl
  intro n
  induction n with
  | zero =>
    intro a b e
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    norm_num [Ps, neighbors, P0]
  | succ n ih =>
    intro a b e
    rw [Ps]
    have h₁ : P (n+2) (a+1,b) = ((n+2).choose b : ℚ) := by
      have h := geoCount P P0 Ps Po (a+1,b)
      dsimp only at h
      rw [show a+1+b=n+2 by omega, Nat.choose_symm_of_eq_add (b := b) (by omega : n+2 = a+1+b)] at h
      exact h
    have h₂ : P (n+2) (a,b+1) = ((n+2).choose a : ℚ) := by
      have h := geoCount P P0 Ps Po (a,b+1)
      dsimp only at h
      rw [show a+(b+1)=n+2 by omega] at h
      exact h
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        simp [neighbors, h₁, h₂, ih 0 b (by omega)]
        rw [Nat.choose_succ_succ' (n+2) b]
        push_cast
        ring
    | succ a =>
      cases b with
      | zero =>
        simp [neighbors, h₁, h₂, ih a 0 (by omega)]
        rw [Nat.choose_succ_succ' (n+2) a]
        push_cast
        ring
      | succ b =>
        simp [neighbors, h₁, h₂, ih a (b+1) (by omega), ih (a+1) b (by omega)]
        rw [Nat.choose_succ_succ (n+2) b, Nat.choose_succ_succ (n+2) a]
        push_cast
        ring

end GridID

namespace GridID
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

variable (P : ℕ → Vertex → ℚ)
  (Po : ∀ n v, n < v.1 + v.2 ∨ n % 2 ≠ (v.1 + v.2) % 2 → P n v = 0)
include Po

lemma conv_zero (n : ℕ) (v : Vertex) (h : n < v.1 + v.2) :
    (∑ j ∈ range (2 * n + 1), P j v * P (2 * n - j) v) = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases hj : j < v.1 + v.2
  · rw [Po j v (.inl hj), zero_mul]
  · rw [Po (2 * n - j) v (.inl (by omega)), mul_zero]

lemma conv_diag (v : Vertex) :
    (∑ j ∈ range (2 * (v.1 + v.2) + 1), P j v * P (2 * (v.1 + v.2) - j) v) =
      P (v.1 + v.2) v ^ 2 := by
  let a := v.1 + v.2
  change (∑ j ∈ range (2 * a + 1), P j v * P (2 * a - j) v) = P a v ^ 2
  rw [sum_eq_single_of_mem a (mem_range.mpr (by omega) : a ∈ range (2 * a + 1))]
  · rw [show 2 * a - a = a by omega, pow_two]
  · intro j hj hne
    rw [mem_range] at hj
    by_cases h : j < a
    · rw [Po j v (.inl h), zero_mul]
    · rw [Po (2 * a - j) v (.inl (by omega)), mul_zero]

lemma conv_next (v : Vertex) :
    (∑ j ∈ range (2 * (v.1 + v.2 + 1) + 1),
      P j v * P (2 * (v.1 + v.2 + 1) - j) v) =
      2 * P (v.1 + v.2) v * P (v.1 + v.2 + 2) v := by
  let a := v.1 + v.2
  let f : ℕ → ℚ := fun j => P j v * P (2 * (a + 1) - j) v
  have sub : ({a, a + 2} : Finset ℕ) ⊆ range (2 * (a + 1) + 1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]
    omega
  have hsum : ∑ j ∈ ({a, a + 2} : Finset ℕ), f j =
      ∑ j ∈ range (2 * (a + 1) + 1), f j := by
    apply sum_subset sub
    intro j hj hnot
    simp only [mem_insert, mem_singleton] at hnot
    rw [mem_range] at hj
    dsimp [f]
    by_cases h : j < a ∨ j % 2 ≠ a % 2
    · rw [Po j v h, zero_mul]
    · rw [Po (2 * (a + 1) - j) v (.inl (by omega)), mul_zero]
  change (∑ j ∈ range (2 * (a + 1) + 1), f j) = 2 * P a v * P (a + 2) v
  rw [← hsum, sum_insert (by simp : a ∉ ({a + 2} : Finset ℕ)), sum_singleton]
  dsimp [f]
  rw [show 2 * (a + 1) - a = a + 2 by omega, show 2 * (a + 1) - (a + 2) = a by omega]
  ring

end GridID

namespace GridID
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

/- The coefficient of a marked vertex is independent of the coloring.
Specialize a458312's Gram identity (#362018) to the first moment. -/
theorem moments (f : Vertex → Bool) (S : Finset Vertex)
    (R : ℕ) (mem : ∀ v : Vertex, v ∈ S ↔ v.1+v.2 ≤ R ∧ f v = true)
    (P : ℕ → Vertex → ℚ) (P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0)
    (Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum) (Po : ∀ n (v : Vertex), n < v.1+v.2 ∨ n%2 ≠ (v.1+v.2)%2 → P n v = 0)
    (n : ℕ) (hn : n ≤ R) :
    (∑ v ∈ S, ∑ j ∈ range (2*n+1), P j v * P (2*n-j) v) =
    ((walkSums f (2*n) (0,0)).map (fun a => (a.choose 1 : ℚ))).sum := by
  obtain ⟨V,W,obs,hz,hs,h₀,hm⟩ := counts f
  have hw : ∀ j v, W j 0 v = P j v := by
    intro j
    induction j with
    | zero => intro v; simp [hz,P0]
    | succ j ih =>
      have hV : V j 0 = P j := funext fun v => (h₀ _ _).trans (ih _)
      intro v
      rw [hs,hV,Ps]
  let B := Iic ((2*n,2*n) : Vertex) ∪ S
  have hb : ∀ v : Vertex, v.1+v.2 ≤ 2*n → v ∈ B :=
    fun _ h => mem_union_left _ (inside h)
  have h := gram hz hs h₀ hm (2*n) 0 0 B hb
  rw [obs] at h
  simp only [hw,← sum_filter] at h
  rw [← h, sum_comm (s := range (2*n+1))]
  apply sum_subset
  · intro v hv
    exact mem_filter.mpr ⟨mem_union_right _ hv, ((mem v).mp hv).2⟩
  · intro v hv hnot
    have hh : n < v.1+v.2 := by
      by_contra! he
      exact hnot ((mem _).mpr ⟨he.trans hn,(mem_filter.mp hv).2⟩)
    exact conv_zero P Po n v hh

theorem mirror (P : ℕ → Vertex → ℚ) (P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0)
    (Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum) :
    ∀ (n : ℕ) (v : Vertex), P n (v.2,v.1) = P n v := by
  intro n
  induction n with
  | zero =>
    rintro ⟨a,b⟩
    simp [P0, and_comm]
  | succ n ih =>
    have h (i j : ℕ) : P n (j,i) = P n (i,j) := ih (i,j)
    rintro ⟨a,b⟩
    rw [Ps,Ps]
    simp only [neighbors,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
    split_ifs <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] <;>
      rw [h a (b+1),h (a+1) b] <;>
      try rw [h a (b-1)]
    all_goals try rw [h (a-1) b]
    all_goals ring


end GridID

namespace GridID
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

/-- Write the measured first moment as a sum over the entire square. -/
theorem linearization (f : Vertex → Bool)
    (P : ℕ → Vertex → ℚ) (P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0)
    (Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum)
    (Po : ∀ n (v : Vertex), n < v.1+v.2 ∨ n%2 ≠ (v.1+v.2)%2 → P n v = 0)
    (C : ℕ → Vertex → ℚ)
    (hc : ∀ n v, C n v = ∑ j ∈ range (2*n+1), P j v * P (2*n-j) v)
    (n : ℕ) :
    (∑ v ∈ Iic ((n,n) : Vertex), ((f v).toNat : ℚ) * C n v) =
    ((walkSums f (2*n) (0,0)).map (fun a => (a.choose 1 : ℚ))).sum := by
  let S := (Iic ((n,n) : Vertex)).filter (fun v => v.1+v.2 ≤ n ∧ f v = true)
  have h (v : Vertex) : v ∈ S ↔ v.1+v.2 ≤ n ∧ f v = true :=
    ⟨fun e => (mem_filter.mp e).2, fun e => mem_filter.mpr ⟨inside e.1,e⟩⟩
  rw [← moments f S n h P P0 Ps Po n le_rfl]
  unfold S
  rw [sum_filter]
  apply sum_congr rfl
  intro v _
  rw [hc]
  by_cases hh : v.1+v.2 ≤ n
  · cases f v <;> simp [hh]
  rw [conv_zero P Po n v (by omega)]
  simp

lemma flip_sum (n : ℕ) (A : Vertex → ℚ) :
    (∑ v ∈ Iic ((n,n) : Vertex), A (v.2,v.1)) =
    ∑ v ∈ Iic ((n,n) : Vertex), A v := by
  refine sum_bij' (fun v _ => (v.2,v.1)) (fun v _ => (v.2,v.1)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    intro v hv
    exact mem_Iic.mpr ⟨(mem_Iic.mp hv).2,(mem_Iic.mp hv).1⟩

theorem folded_zero (f g : Vertex → Bool)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (P : ℕ → Vertex → ℚ) (P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0)
    (Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum)
    (Po : ∀ n (v : Vertex), n < v.1+v.2 ∨ n%2 ≠ (v.1+v.2)%2 → P n v = 0)
    (C : ℕ → Vertex → ℚ)
    (hc : ∀ n v, C n v = ∑ j ∈ range (2*n+1), P j v * P (2*n-j) v)
    (D : Vertex → ℤ)
    (hd : ∀ v, D v = ((f v).toNat : ℤ) + (f (v.2,v.1)).toNat -
      ((g v).toNat + (g (v.2,v.1)).toNat : ℤ))
    (n : ℕ) : (∑ v ∈ Iic ((n,n) : Vertex), (D v : ℚ) * C n v) = 0 := by
  let A := fun v : Vertex => (((f v).toNat : ℚ) - (g v).toNat) * C n v
  have aa : (∑ v ∈ Iic ((n,n) : Vertex), A v) = 0 := by
    simp only [A,sub_mul,sum_sub_distrib,linearization _ P P0 Ps Po C hc n,obs,sub_self]
  have ss (v : Vertex) : C n (v.2,v.1) = C n v := by
    simp only [hc,mirror P P0 Ps]
  have eq (v : Vertex) : (D v : ℚ) * C n v = A v + A (v.2,v.1) := by
    unfold A
    rw [ss,hd]
    push_cast
    ring
  simp only [eq,sum_add_distrib,flip_sum n A,aa,add_zero]

end GridID

namespace GridID
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

lemma shell_sum_eq_filter (f : Vertex → ℚ) {d n : ℕ} (hd : d ≤ n) :
    (∑ i ∈ range (d + 1), f (i, d - i)) =
      ∑ v ∈ (Iic ((n, n) : Vertex)).filter (fun v => v.1 + v.2 = d), f v := by
  refine sum_bij (fun i _ => (i, d - i)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    apply mem_filter.mpr
    refine ⟨mem_Iic.mpr ?_, ?_⟩
    · exact ⟨show i ≤ n by omega, show d - i ≤ n by omega⟩
    · exact show i + (d - i) = d by omega
  · intro i _ j _ he
    exact congrArg Prod.fst he
  · rintro ⟨i, j⟩ hv
    have h : i + j = d := (mem_filter.mp hv).2
    exact ⟨i, mem_range.mpr (by omega), Prod.ext rfl (show d - i = j by omega)⟩
  · intro i _
    rfl

theorem on_shell (D : Vertex → ℤ) (C : ℕ → Vertex → ℚ)
    (obs : ∀ n, (∑ v ∈ Iic ((n,n) : Vertex), (D v : ℚ) * C n v) = 0)
    (out : ∀ n (v : Vertex), n < v.1+v.2 → C n v = 0)
    (d : ℕ) (early : ∀ v : Vertex, v.1+v.2 < d → D v = 0) :
    (∑ i ∈ range (d+1), (D (i,d-i) : ℚ) * C d (i,d-i)) = 0 ∧
    (∑ i ∈ range (d+1), (D (i,d-i) : ℚ) * C (d+1) (i,d-i)) +
    (∑ i ∈ range (d+1+1), (D (i,d+1-i) : ℚ) * C (d+1) (i,d+1-i)) = 0 := by
  have vanish (n : ℕ) (v : Vertex) (hv : v.1 + v.2 < d ∨ n < v.1 + v.2) :
      (D v : ℚ) * C n v = 0 := by
    rcases hv with h | h
    · rw [early v h, Int.cast_zero, zero_mul]
    · rw [out n v h, mul_zero]
  constructor
  · rw [shell_sum_eq_filter (fun v => (D v : ℚ) * C d v) (le_refl d)]
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) (obs d)
    intro v hv hn
    apply vanish
    simp only [mem_filter, hv, true_and] at hn
    omega
  · rw [shell_sum_eq_filter (fun v => (D v : ℚ) * C (d+1) v) (Nat.le_succ d),
        shell_sum_eq_filter (fun v => (D v : ℚ) * C (d+1) v) (le_refl (d+1))]
    have hdis : Disjoint
        ((Iic ((d+1,d+1) : Vertex)).filter fun v => v.1 + v.2 = d)
        ((Iic ((d+1,d+1) : Vertex)).filter fun v => v.1 + v.2 = d+1) := by
      apply disjoint_left.mpr
      intro v h₁ h₂
      have e₁ := (mem_filter.mp h₁).2
      have e₂ := (mem_filter.mp h₂).2
      omega
    rw [← sum_union hdis]
    refine Eq.trans (sum_subset (union_subset (filter_subset _ _) (filter_subset _ _)) ?_) (obs (d+1))
    intro v hv hn
    apply vanish
    simp only [mem_union, mem_filter, hv, true_and] at hn
    omega

end GridID

namespace GridID
open Finset

/-- Up to a third of the way along a row the binomial coefficients
at least double at each step. -/
lemma grid_choose_double {d i : ℕ} (h : 3 * (i+1) ≤ d) :
    2 * d.choose i ≤ d.choose (i+1) := by
  apply (Nat.mul_le_mul_right_iff (show 0 < i+1 by omega)).mp
  calc
    2 * d.choose i * (i+1) = d.choose i * (2*(i+1)) := by ring
    _ ≤ d.choose i * (d-i) := Nat.mul_le_mul_left _ (by omega)
    _ = d.choose (i+1) * (i+1) := (Nat.choose_succ_right_eq _ _).symm

/-- For coefficients of absolute value at most two the sum strictly
before the current index is too small to cancel its squared weight. -/
lemma grid_prefix (d : ℕ) (a : ℕ → ℤ) (bd : ∀ i ≤ d, |a i| ≤ 2)
    (k : ℕ) (hk : 3*k ≤ d) :
    |∑ i ∈ range k, a i * (d.choose i : ℤ)^2| < (d.choose k : ℤ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := ih (by omega)
    have hw : 2 * (d.choose k : ℤ) ≤ (d.choose (k+1) : ℤ) := by
      exact_mod_cast grid_choose_double hk
    have hs : (2 * (d.choose k : ℤ))^2 ≤ (d.choose (k+1) : ℤ)^2 :=
      pow_le_pow_left₀ (by positivity) hw _
    have ha : |a k * (d.choose k : ℤ)^2| ≤ 2 * (d.choose k : ℤ)^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (d.choose k : ℤ))]
      exact mul_le_mul_of_nonneg_right (bd k (by omega)) (sq_nonneg _)
    rw [sum_range_succ]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    nlinarith [sq_nonneg (d.choose k : ℤ)]

/-- A nonzero symmetric discrepancy with vanishing leading moment
must meet the central third of the shell. -/
theorem large_index (d : ℕ) (a : ℕ → ℤ) (bd : ∀ i ≤ d, |a i| ≤ 2)
    (sym : ∀ i ≤ d, a (d-i) = a i)
    (eq : (∑ i ∈ range (d+1), a i * (d.choose i : ℤ)^2) = 0)
    (ne : ∃ i ≤ d, a i ≠ 0) :
    ∃ i ≤ d, d < 3*i ∧ 2*i ≤ d ∧ a i ≠ 0 := by
  classical
  obtain ⟨j,hj,hne⟩ := ne
  have hd : 0 < d := by
    by_contra! hz
    obtain rfl : d = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact hne (by simpa using eq)
  let L := (range (d+1)).filter fun i => 2*i ≤ d ∧ a i ≠ 0
  have hL : L.Nonempty := by
    by_cases h : 2*j ≤ d
    · exact ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), h, hne⟩⟩
    · exact ⟨d-j,mem_filter.mpr ⟨mem_range.mpr (by omega), by omega,
        by rw [sym j hj]; exact hne⟩⟩
  let k := L.max' hL
  have km : k ∈ L := max'_mem L hL
  obtain ⟨_,hk,hkn⟩ := mem_filter.mp km
  refine ⟨k, by omega, ?_, hk, hkn⟩
  by_contra! hs
  let w := fun i => a i * (d.choose i : ℤ)^2
  let c := fun i => if i ≤ k then w i else 0
  have zero (i : ℕ) (hi : i ≤ d) (h : k < i) (hh : 2*i ≤ d) : w i = 0 := by
    have h0 : a i = 0 := by
      by_contra hn
      have hem : i ∈ L := mem_filter.mpr ⟨mem_range.mpr (by omega), hh, hn⟩
      exact h.not_ge (le_max' L i hem)
    simp [w, h0]
  have symw (i : ℕ) (hi : i ≤ d) : w (d-i) = w i := by
    simp only [w, sym i hi, Nat.choose_symm hi]
  have fold (i : ℕ) (h : i ∈ range (d+1)) : w i = c i + c (d-i) := by
    have hi : i ≤ d := by simpa using h
    by_cases h₁ : i ≤ k
    · simp [c, h₁, show ¬d-i ≤ k by omega]
    by_cases h₂ : d-i ≤ k
    · simp [c, h₁, h₂, symw i hi]
    have hzero : w i = 0 := by
      by_cases hx : 2*i ≤ d
      · exact zero i hi (by omega) hx
      rw [← symw i hi]
      exact zero (d-i) (by omega) (by omega) (by omega)
    simp [c, h₁, h₂, hzero]
  have href : ∑ i ∈ range (d+1), c (d-i) = ∑ i ∈ range (d+1), c i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect c (d+1)
  change (∑ i ∈ range (d+1), w i) = 0 at eq
  rw [sum_congr rfl fold, sum_add_distrib, href] at eq
  have cut : ∑ i ∈ range (d+1), c i = ∑ i ∈ range (k+1), w i := by
    calc
      _ = ∑ i ∈ range (k+1), c i := by
        symm
        apply sum_subset (range_mono (by omega))
        intro i _ h
        simp [c, show ¬ i ≤ k by simpa using h]
      _ = _ := sum_congr rfl fun i hi => if_pos (by simpa using hi)
  rw [cut, sum_range_succ] at eq
  have hz : (∑ i ∈ range k, w i) = -w k := by omega
  have ht : |∑ i ∈ range k, w i| < (d.choose k : ℤ)^2 := grid_prefix d a bd k hs
  rw [hz, abs_neg] at ht
  have hlast : (d.choose k : ℤ)^2 ≤ |w k| := by
    unfold w
    rw [abs_mul, abs_of_nonneg (sq_nonneg (d.choose k : ℤ))]
    exact le_mul_of_one_le_left (sq_nonneg _) (Int.one_le_abs hkn)
  exact ht.not_ge hlast

end GridID

namespace GridID
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

theorem recover (arith : OMA.R_mo_462058_R2_H3_R1.H1) (f g : Vertex → Bool)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat := by
  classical
  obtain ⟨V,W,_,hz,hs,h₀,hm⟩ := counts f
  let P := fun n v => W n 0 v
  have P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0 := by
    intro v
    simp [P,hz]
  have Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum := by
    intro n v
    exact (hs n 0 v).trans (by rw [show V n 0 = P n from funext (h₀ n)])
  have Po : ∀ n (v : Vertex), n < v.1+v.2 ∨ n%2 ≠ (v.1+v.2)%2 → P n v = 0 :=
    fun n v h => (outside hz hs h₀ hm n 0 v h).1
  let C := fun n v => ∑ j ∈ range (2*n+1), P j v * P (2*n-j) v
  let D := fun v : Vertex => ((f v).toNat : ℤ) + (f (v.2,v.1)).toNat -
    ((g v).toNat + (g (v.2,v.1)).toNat : ℤ)
  let A := fun m i : ℕ => D (i,m-i)
  have bd (m i : ℕ) (_ : i ≤ m) : |A m i| ≤ 2 := by
    have b (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
    have b₁ := b (f (i,m-i))
    have b₂ := b (f (m-i,i))
    have b₃ := b (g (i,m-i))
    have b₄ := b (g (m-i,i))
    dsimp only [A,D]
    rw [abs_le]
    omega
  have sym (m i : ℕ) (hi : i ≤ m) : A m (m-i) = A m i := by
    dsimp only [A,D]
    rw [Nat.sub_sub_self hi]
    ring
  have even (m i : ℕ) (h : 2*i = m) : 2 ∣ A m i := by
    refine ⟨((f (i,i)).toNat : ℤ) - (g (i,i)).toNat, ?_⟩
    dsimp only [A,D]
    rw [show m-i=i by omega]
    ring
  intro v
  by_contra hn
  have bad : ∃ m, ∃ i ≤ m, A m i ≠ 0 := by
    refine ⟨v.1+v.2,v.1,by omega,?_⟩
    dsimp only [A,D]
    rw [Nat.add_sub_cancel_left, Prod.mk.eta]
    omega
  let d := Nat.find bad
  have nz : ∃ i ≤ d, A d i ≠ 0 := Nat.find_spec bad
  have early (u : Vertex) (hu : u.1+u.2 < d) : D u = 0 := by
    by_contra h
    apply Nat.find_min bad hu
    exact ⟨u.1, by omega, by simpa only [A,Nat.add_sub_cancel_left] using h⟩
  have eq := folded_zero f g obs P P0 Ps Po C (fun _ _ => rfl) D (fun _ => rfl)
  obtain ⟨first,second⟩ := on_shell D C eq (conv_zero P Po) d early
  have diag (m i : ℕ) (hi : i ≤ m) :
      C m (i,m-i) = (m.choose i : ℚ)^2 := by
    have h := conv_diag P Po (i,m-i)
    rw [geoCount P P0 Ps Po] at h
    simpa only [C, Nat.add_sub_of_le hi] using h
  have nxt (m i : ℕ) (hi : i ≤ m) :
      C (m+1) (i,m-i) = 2 * (m.choose i : ℚ) *
        (((i : ℚ)+1) * (m+2).choose (m-i) + (((m-i : ℕ) : ℚ)+1) * (m+2).choose i) := by
    have h := conv_next P Po (i,m-i)
    rw [geoCount P P0 Ps Po, nextCount P P0 Ps Po] at h
    simpa only [C,Nat.add_sub_of_le hi] using h
  have head : (∑ i ∈ range (d+1), A d i * (d.choose i : ℤ)^2) = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    refine Eq.trans (sum_congr rfl ?_) first
    intro i hi
    rw [diag d i (Nat.le_of_lt_succ (mem_range.mp hi))]
  apply arith d (A d) (A (d+1)) (bd d) (bd _) (sym d) (sym _) (even d) (even _)
    (large_index d (A d) (bd d) (sym d) head nz) head
  apply Int.cast_injective (α := ℚ)
  push_cast
  refine Eq.trans (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)) second
  · intro i hi
    rw [nxt d i (Nat.le_of_lt_succ (mem_range.mp hi))]
  · intro i hi
    rw [diag (d+1) i (Nat.le_of_lt_succ (mem_range.mp hi))]

end GridID

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

lemma half_sum_skew (U : Vertex → ℚ) (h : ∀ v : Vertex, U (v.2, v.1) = -U v)
    (v : Vertex) :
    ((neighbors (v.2,v.1)).map U).sum = -((neighbors v).map U).sum := by
  obtain ⟨x,y⟩ := v
  have hs (a b : ℕ) : U (b,a) = -U (a,b) := h (a,b)
  simp only [neighbors]
  split_ifs <;> simp <;>
    linarith [hs (x+1) y, hs x (y+1), hs (x-1) y, hs x (y-1)]

lemma half_weak {u v : Vertex} (hv : v.2 < v.1) (hu : u ∈ neighbors v) :
    u.2 ≤ u.1 := by
  obtain ⟨a,b⟩ := u
  obtain ⟨x,y⟩ := v
  simp only [neighbors] at hu
  split_ifs at hu <;> simp at hu <;> dsimp only at hv ⊢ <;> omega

lemma half_neighbors (U : Vertex → ℚ) (skew : ∀ v : Vertex, U (v.2,v.1) = -U v)
    (pos : ∀ v : Vertex, v.2 < v.1 → U v ≥ 0)
    {v : Vertex} (hv : v.2 < v.1) (u : Vertex) (hu : u ∈ (neighbors v).toFinset) :
    0 ≤ U u := by
  rcases (half_weak hv (List.mem_toFinset.mp hu)).eq_or_lt with eq | lt
  · have h := skew u
    rw [show (u.2, u.1) = u from Prod.ext eq eq.symm] at h
    linarith
  · exact pos u lt

section
variable (R F : ℕ → Vertex → ℚ) (R0 : ∀ v, R 0 v = 0)
    (Rs : ∀ n v, R (n+1) v = ((neighbors v).map (R n)).sum + F (n+1) v)
    (Fskew : ∀ n (v : Vertex), F n (v.2,v.1) = -F n v)

include R0 Rs Fskew in
lemma half_skew (n : ℕ) (v : Vertex) : R n (v.2,v.1) = -R n v := by
  induction n generalizing v with
  | zero => simp [R0]
  | succ n ih =>
    rw [Rs, Rs n v, half_sum_skew (R n) ih, Fskew]
    ring

end
end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

section
variable {f g : Vertex → Bool}
    (agree : ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat)

include agree in
theorem diag_eq (v : Vertex) (h : v.2 = v.1) : f v = g v := by
  obtain ⟨a,b⟩ := v
  change b = a at h
  subst b
  have hc := agree (a,a)
  simp only at hc
  cases h : f (a,a) <;> cases i : g (a,a) <;> simp_all

include agree in
theorem folded_sub (v : Vertex) (x : ℚ) :
    (if f (v.2,v.1) then x else 0) - (if g (v.2,v.1) then x else 0) =
      -((if f v then x else 0) - (if g v then x else 0)) := by
  have he := agree v
  cases a : f v <;> cases b : f (v.2,v.1) <;> cases c : g v <;>
    cases d : g (v.2,v.1) <;> simp_all

include agree in
theorem match_on_right (eq : ∀ v : Vertex, v.2 < v.1 → f v = g v) : f = g := by
  funext v
  rcases lt_trichotomy v.2 v.1 with h|h|h
  · exact eq v h
  · exact diag_eq agree v h
  have hl : f (v.2,v.1) = g (v.2,v.1) := eq (v.2,v.1) h
  have he := agree v
  rw [hl] at he
  have hc := Nat.add_right_cancel he
  cases a : f v <;> cases b : g v <;> simp_all
end

theorem reflect_sum (A : Vertex → ℚ) (v : Vertex) :
    ((neighbors (v.2,v.1)).map A).sum =
      ((neighbors v).map (fun w => A (w.2,w.1))).sum := by
  obtain ⟨a,b⟩ := v
  simp only [neighbors,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
  split_ifs <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] <;> ring

theorem diff_sum (A B : Vertex → ℚ) (l : List Vertex) :
    (l.map A).sum - (l.map B).sum = (l.map (fun w => A w - B w)).sum := by
  induction l with
  | nil => simp
  | cons v l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

lemma cone_subset {u v w : Vertex} {n : ℕ} (hw : w ∈ neighbors v)
    (h : 2 * (max u.1 w.1 + max u.2 w.2) ≤ n + w.1 + w.2) :
    2 * (max u.1 v.1 + max u.2 v.2) ≤ n + 1 + v.1 + v.2 := by
  obtain ⟨x,y⟩ := v
  obtain ⟨a,b⟩ := w
  simp only [neighbors] at hw
  split_ifs at hw <;> simp at hw <;> dsimp only at h ⊢ <;> omega

/-- A shortest path toward u can stay strictly on this side of the diagonal. -/
lemma cone_step {u v : Vertex} {n : ℕ} (hu : u.2 < u.1) (hv : v.2 < v.1)
    (ne : u ≠ v)
    (he : 2 * (max u.1 v.1 + max u.2 v.2) = n + 1 + v.1 + v.2) :
    ∃ w ∈ neighbors v, w.2 < w.1 ∧
      2 * (max u.1 w.1 + max u.2 w.2) = n + w.1 + w.2 := by
  obtain ⟨a,b⟩ := u
  obtain ⟨x,y⟩ := v
  dsimp only at hu hv he
  have diff : a ≠ x ∨ b ≠ y := by
    by_contra! h
    exact ne (Prod.ext h.1 h.2)
  by_cases h₁ : x < a
  · refine ⟨(x+1,y), by simp [neighbors], ?_, ?_⟩ <;> dsimp only <;> omega
  by_cases h₂ : b < y
  · have hy : y ≠ 0 := by omega
    refine ⟨(x,y-1), by simp [neighbors,hy], ?_, ?_⟩ <;> dsimp only <;> omega
  by_cases h₃ : a < x
  · have hx : x ≠ 0 := by omega
    refine ⟨(x-1,y), by simp [neighbors,hx], ?_, ?_⟩ <;> dsimp only <;> omega
  refine ⟨(x,y+1), by simp [neighbors], ?_, ?_⟩ <;> dsimp only <;> omega

/-- Only source values inside the backward cone can affect this point.
A positive source at the first reachable time gives a strict contribution. -/
theorem cone (R F : ℕ → Vertex → ℚ) (R0 : ∀ v, R 0 v = 0)
    (Rs : ∀ n v, R (n+1) v = ((neighbors v).map (R n)).sum + F (n+1) v)
    (rk : ∀ n (v : Vertex), R n (v.2,v.1) = -R n v)
    (early : ∀ n (v : Vertex), n < v.1+v.2 → F n v = 0)
    (n : ℕ) (v : Vertex) (hv : v.2 < v.1)
    (good : ∀ u : Vertex, u.2 < u.1 → 2*(max u.1 v.1 + max u.2 v.2) ≤ n+v.1+v.2 →
      ∀ m, 0 ≤ F m u) :
    0 ≤ R n v ∧ (∀ u : Vertex, u.2 < u.1 →
      2*(max u.1 v.1 + max u.2 v.2) = n+v.1+v.2 →
      0 < F (u.1+u.2) u → 0 < R n v) := by
  induction n generalizing v with
  | zero =>
    rw [R0]
    exact ⟨le_rfl, fun u _ he => by omega⟩
  | succ n ih =>
    have inside (w : Vertex) (hw : w ∈ neighbors v) (hs : w.2 < w.1) :=
      ih w hs (fun u hu reach => good u hu (cone_subset hw reach))
    have nbr (w : Vertex) (hw : w ∈ (neighbors v).toFinset) : 0 ≤ R n w := by
      have adj := List.mem_toFinset.mp hw
      rcases (half_weak hv adj).eq_or_lt with eq | lt
      · have z := rk n w
        rw [show (w.2,w.1) = w from Prod.ext eq eq.symm] at z
        linarith
      · exact (inside w adj lt).1
    have source : 0 ≤ F (n+1) v := by
      rcases lt_or_ge (n+1) (v.1+v.2) with h | h
      · rw [early _ _ h]
      · exact good v hv (by omega) _
    rw [Rs, ← List.sum_toFinset _ (once _)]
    refine ⟨add_nonneg (Finset.sum_nonneg nbr) source, ?_⟩
    intro u hu he hp
    by_cases eq : u = v
    · subst u
      rw [show v.1 + v.2 = n+1 by omega] at hp
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg nbr) hp
    obtain ⟨w,hw,hs,bound⟩ := cone_step hu hv eq he
    have wp := (inside w hw hs).2 u hu bound hp
    exact add_pos_of_pos_of_nonneg (wp.trans_le
      (Finset.single_le_sum (f := R n) nbr (List.mem_toFinset.mpr hw))) source

end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

theorem signal (f g : Vertex → Bool)
    (agree : ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat)
    (P X Y : ℕ → Vertex → ℚ)
    (pp : ∀ v : Vertex, 0 < P (v.1+v.2) v)
    (pn : ∀ n v, 0 ≤ P n v)
    (pt : ∀ n (v : Vertex), P n (v.2,v.1) = P n v)
    (po : ∀ n (v : Vertex), n < v.1+v.2 → P n v = 0)
    (z : ∀ v, X 0 v = Y 0 v)
    (sx : ∀ n v, X (n+1) v = ((neighbors v).map (X n)).sum +
      if f v then P (n+1) v else 0)
    (sy : ∀ n v, Y (n+1) v = ((neighbors v).map (Y n)).sum +
      if g v then P (n+1) v else 0)
    (n : ℕ) (v : Vertex) (hv : v.2 < v.1) (b : Bool)
    (good : ∀ u : Vertex, u.2 < u.1 → 2*(max u.1 v.1 + max u.2 v.2) ≤ n+v.1+v.2 →
      f u ≠ g u → f u = b) :
    (X n (v.2,v.1) - Y n (v.2,v.1) = -(X n v - Y n v)) ∧
    0 ≤ (if b then X n v - Y n v else Y n v - X n v) ∧
    (∀ u : Vertex, u.2 < u.1 → 2*(max u.1 v.1 + max u.2 v.2) = n+v.1+v.2 →
      f u ≠ g u → 0 < (if b then X n v - Y n v else Y n v - X n v)) := by
  let R := fun k w => if b then X k w - Y k w else Y k w - X k w
  let F := fun k w =>
    if b then (if f w then P k w else 0) - (if g w then P k w else 0)
    else (if g w then P k w else 0) - (if f w then P k w else 0)
  have R0 : ∀ w, R 0 w = 0 := by
    intro w
    simp [R, z]
  have Rs : ∀ k w, R (k+1) w = ((neighbors w).map (R k)).sum + F (k+1) w := by
    intro k w
    cases b <;> simp only [R,F,Bool.false_eq_true,if_false,if_true] <;>
      rw [sx, sy, ← diff_sum] <;> ring
  have Fs : ∀ k (w : Vertex), F k (w.2,w.1) = -F k w := by
    intro k w
    unfold F
    rw [pt]
    have h := folded_sub agree w (P k w)
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith only [h]
  have rk := half_skew R F R0 Rs Fs
  have early : ∀ k (w : Vertex), k < w.1 + w.2 → F k w = 0 := by
    intro k w h
    simp [F, po _ _ h]
  have val (w : Vertex) (hw : w.2 < w.1)
      (reach : 2*(max w.1 v.1 + max w.2 v.2) ≤ n+v.1+v.2)
      (ne : f w ≠ g w) (k : ℕ) : F k w = P k w := by
    have eq := good w hw reach ne
    cases a : f w <;> cases c : g w <;> simp [F, ← eq, a, c] at ne ⊢
  have nonneg (w : Vertex) (hw : w.2 < w.1)
      (reach : 2*(max w.1 v.1 + max w.2 v.2) ≤ n+v.1+v.2) (k : ℕ) :
      0 ≤ F k w := by
    by_cases h : f w = g w
    · simp [F,h]
    rw [val w hw reach h]
    exact pn k w
  obtain ⟨h,strict⟩ := cone R F R0 Rs rk early n v hv nonneg
  refine ⟨?_, h, ?_⟩
  · have skew := rk n v
    cases b <;> simp only [R,Bool.false_eq_true,if_false,if_true] at skew <;>
      linarith only [skew]
  intro w hw reach ne
  exact strict w hw reach (by rw [val w hw reach.le ne]; exact pp w)

end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

/-- Symmetric nonnegative weights detect a strict difference between reflected
pair sums, since the weight of each vertex is positive at its own distance. -/
theorem strict_at (P : ℕ → Vertex → ℚ) (pp : ∀ v : Vertex, 0 < P (v.1+v.2) v)
    (pn : ∀ n v, 0 ≤ P n v) (pt : ∀ n (v : Vertex), P n (v.2,v.1) = P n v)
    (po : ∀ n (v : Vertex), n < v.1+v.2 → P n v = 0)
    (A B : ℕ → Vertex → ℚ)
    (eq : ∀ N : ℕ, (∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex), P j v * A (N-j) v) =
      ∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex), P j v * B (N-j) v)
    (N : ℕ)
    (le : ∀ n (v : Vertex), n+v.1+v.2 ≤ N → B n v + B n (v.2,v.1) ≤ A n v + A n (v.2,v.1))
    (n : ℕ) (v : Vertex) (hN : n+v.1+v.2=N)
    (lt : B n v + B n (v.2,v.1) < A n v + A n (v.2,v.1)) : False := by
  subst N
  let N := n+v.1+v.2
  let S := Iic ((N,N) : Vertex)
  have closed (u : Vertex) (hu : u ∈ S) : (u.2,u.1) ∈ S := by
    have h := mem_Iic.mp hu
    exact mem_Iic.mpr ⟨h.2,h.1⟩
  let total (F : ℕ → Vertex → ℚ) :=
    ∑ j ∈ range (N+1), ∑ u ∈ S, P j u * F (N-j) u
  let paired (F : ℕ → Vertex → ℚ) :=
    ∑ j ∈ range (N+1), ∑ u ∈ S, P j u * (F (N-j) u + F (N-j) (u.2,u.1))
  have twice (F : ℕ → Vertex → ℚ) : paired F = total F + total F := by
    dsimp only [paired, total]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [mul_add, sum_add_distrib]
    congr 1
    exact sum_bij' (fun u _ => (u.2,u.1)) (fun u _ => (u.2,u.1)) closed closed
      (fun _ _ => rfl) (fun _ _ => rfl) (fun u _ => by rw [pt])
  have smaller : paired B < paired A := by
    have point (j : ℕ) (hj : j ∈ range (N+1)) (u : Vertex) :
        P j u * (B (N-j) u + B (N-j) (u.2,u.1)) ≤
        P j u * (A (N-j) u + A (N-j) (u.2,u.1)) :=
      by
        by_cases hu : j < u.1+u.2
        · simp [po _ _ hu]
        rw [mem_range] at hj
        exact mul_le_mul_of_nonneg_left (le _ _ (by omega)) (pn _ _)
    have hj : v.1 + v.2 ∈ range (N+1) := mem_range.mpr (by dsimp [N]; omega)
    have hv : v ∈ S := mem_Iic.mpr ⟨by dsimp [N]; omega, by dsimp [N]; omega⟩
    refine sum_lt_sum (fun j hj => sum_le_sum (fun u _ => point j hj u))
      ⟨v.1 + v.2, hj, sum_lt_sum (fun u _ => point _ hj u) ⟨v, hv, ?_⟩⟩
    rw [show N - (v.1 + v.2) = n by dsimp [N]; omega]
    exact mul_lt_mul_of_pos_left lt (pp v)
  have same : total A = total B := eq N
  rw [twice B, twice A, same] at smaller
  exact (lt_irrefl _) smaller

end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

theorem skew_diff (f g : Vertex → Bool)
    (agree : ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat)
    (P X Y : ℕ → Vertex → ℚ)
    (pt : ∀ n (v : Vertex), P n (v.2,v.1) = P n v)
    (z : ∀ v, X 0 v = Y 0 v)
    (sx : ∀ n v, X (n+1) v = ((neighbors v).map (X n)).sum +
      if f v then P (n+1) v else 0)
    (sy : ∀ n v, Y (n+1) v = ((neighbors v).map (Y n)).sum +
      if g v then P (n+1) v else 0) :
    ∀ n (v : Vertex), X n (v.2,v.1) - Y n (v.2,v.1) = -(X n v - Y n v) := by
  let R := fun n v => X n v - Y n v
  let F := fun n v => (if f v then P n v else 0) - (if g v then P n v else 0)
  have R0 : ∀ v, R 0 v = 0 := fun v => sub_eq_zero.mpr (z v)
  have Rs : ∀ n v, R (n+1) v = ((neighbors v).map (R n)).sum + F (n+1) v := by
    intro n v
    unfold R F
    rw [sx,sy,← diff_sum]
    ring
  have Fskew : ∀ n (v : Vertex), F n (v.2,v.1) = -F n v := by
    intro n v
    unfold F
    rw [pt]
    exact folded_sub agree _ _
  exact half_skew R F R0 Rs Fskew

theorem fixed_pair (f g : Vertex → Bool)
    (agree : ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat)
    (P X Y : ℕ → Vertex → ℚ)
    (pp : ∀ v : Vertex, 0 < P (v.1+v.2) v)
    (pn : ∀ n v, 0 ≤ P n v)
    (pt : ∀ n (v : Vertex), P n (v.2,v.1) = P n v)
    (po : ∀ n (v : Vertex), n < v.1+v.2 → P n v = 0)
    (z : ∀ v, X 0 v = Y 0 v)
    (sx : ∀ n v, X (n+1) v = ((neighbors v).map (X n)).sum +
      if f v then P (n+1) v else 0)
    (sy : ∀ n v, Y (n+1) v = ((neighbors v).map (Y n)).sum +
      if g v then P (n+1) v else 0)
    (n : ℕ) (v : Vertex) (hv : v.2 < v.1) (fixed : f v = g v)
    (same : f v ≠ g (v.2,v.1) → ∀ u : Vertex, u.2 < u.1 →
      2*(max u.1 v.1 + max u.2 v.2) ≤ n+v.1+v.2 → f u ≠ g u → f u = f v) :
    ((if g v then Y n v else 0) + (if g (v.2,v.1) then Y n (v.2,v.1) else 0) ≤
      (if f v then X n v else 0) + (if f (v.2,v.1) then X n (v.2,v.1) else 0)) ∧
    (f v ≠ g (v.2,v.1) → ∀ u : Vertex, u.2 < u.1 →
      2*(max u.1 v.1 + max u.2 v.2) = n+v.1+v.2 → f u ≠ g u →
      (if g v then Y n v else 0) + (if g (v.2,v.1) then Y n (v.2,v.1) else 0) <
      (if f v then X n v else 0) + (if f (v.2,v.1) then X n (v.2,v.1) else 0)) := by
  have h := agree v
  rw [← fixed] at h ⊢
  have he : f (v.2,v.1) = g (v.2,v.1) := by
    have hh := Nat.add_left_cancel h
    cases a : f (v.2,v.1) <;> cases b : g (v.2,v.1) <;> simp [a,b] at hh ⊢
  rw [he]
  by_cases e : f v = g (v.2,v.1)
  · have hh := skew_diff f g agree P X Y pt z sx sy n v
    rw [← e]
    cases f v <;> simp
    linarith
  obtain ⟨sk,weak,strong⟩ := signal f g agree P X Y pp pn pt po z sx sy n v hv (f v) (same e)
  constructor
  · cases a : f v <;> cases b : g (v.2,v.1) <;> simp [a,b] at weak e ⊢ <;> linarith
  intro _ u hu len flip
  have lt := strong u hu len flip
  cases a : f v <;> cases b : g (v.2,v.1) <;> simp [a,b] at lt e ⊢ <;> linarith

end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset
theorem energy (f : Vertex → Bool) {V W : ℕ → ℕ → Vertex → ℚ}
    (hz : ∀ i v, W 0 i v = if v=(0,0) ∧ i=0 then 1 else 0)
    (hs : ∀ n i v, W (n+1) i v = ((neighbors v).map (V n i)).sum)
    (h₀ : ∀ n v, V n 0 v = W n 0 v)
    (hm : ∀ n i v, V n (i+1) v = W n (i+1) v + if f v then W n i v else 0)
    (N : ℕ) :
    (∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex),
      W j 0 v * (if f v then V (N-j) 1 v else 0)) = V N 2 (0,0) + V N 1 (0,0) := by
  have hb : ∀ v : Vertex, v.1+v.2 ≤ N → v ∈ Iic ((N,N) : Vertex) :=
    fun _ h => inside h
  have h₂ := gram hz hs h₀ hm N 0 1 _ hb
  have h₁ := gram hz hs h₀ hm N 0 0 _ hb
  norm_num at h₂ h₁
  rw [← h₂,← h₁,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [hm (N-j) 0 v]
  split <;> ring
end HalfPlane

namespace HalfPlane
open OMA.S_mo_462058 OMA.R_mo_462058_R2 Finset

/-- A flipped and a preserved asymmetric pair cannot have a first
interaction of only one sign. The shortest length visiting u and v is
twice the sum of their coordinatewise maxima. -/
theorem opposite (f g : Vertex → Bool)
    (agree : ∀ v : Vertex, (f v).toNat + (f (v.2,v.1)).toNat =
      (g v).toNat + (g (v.2,v.1)).toNat)
    (obs : ∀ n : ℕ, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (p q : Vertex) (hp : p.2 < p.1) (hq : q.2 < q.1)
    (dp : f p ≠ g p) (kq : f q ≠ g (q.2,q.1)) :
    ∃ u v : Vertex, u.2 < u.1 ∧ v.2 < v.1 ∧ f u ≠ g u ∧ f v ≠ g (v.2,v.1) ∧
      max u.1 v.1 + max u.2 v.2 ≤ max p.1 q.1 + max p.2 q.2 ∧ f u ≠ f v := by
  by_contra! sameSign
  let N := 2*(max p.1 q.1 + max p.2 q.2)
  obtain ⟨V,W,readf,hz,hs,h₀,hm⟩ := counts f
  obtain ⟨U,Z,readg,gz,gs,g₀,gm⟩ := counts g
  let P := fun n v => W n 0 v
  let X := fun n v => V n 1 v
  let Y := fun n v => U n 1 v
  have P0 : ∀ v, P 0 v = if v=(0,0) then 1 else 0 := by
    intro v
    simp [P,hz]
  have Ps : ∀ n v, P (n+1) v = ((neighbors v).map (P n)).sum := by
    intro n v
    exact (hs n 0 v).trans (by rw [show V n 0 = P n from funext (h₀ n)])
  have pp := geodesic hz hs h₀ hm
  have pn : ∀ n v, 0 ≤ P n v := fun n v => (nonneg hz hs h₀ hm n 0 v).1
  have po : ∀ n (v : Vertex), n < v.1+v.2 → P n v = 0 :=
    fun n v h => (outside hz hs h₀ hm n 0 v (.inl h)).1
  have pt := GridID.mirror P P0 Ps
  have hw : ∀ j v, Z j 0 v = P j v := by
    intro j
    induction j with
    | zero => intro v; simp [gz,P0]
    | succ j ih =>
      have hU : U j 0 = P j := funext fun v => (g₀ _ _).trans (ih _)
      intro v
      rw [gs,hU,Ps]
  have xs (n : ℕ) (v : Vertex) : X (n+1) v = ((neighbors v).map (X n)).sum +
      if f v then P (n+1) v else 0 := by
    unfold X
    rw [hm _ 0,hs _ 1]
  have ys (n : ℕ) (v : Vertex) : Y (n+1) v = ((neighbors v).map (Y n)).sum +
      if g v then P (n+1) v else 0 := by
    unfold Y
    rw [gm _ 0,gs _ 1,hw]
  have z (v : Vertex) : X 0 v = Y 0 v := by
    by_cases h : v = (0,0)
    · subst v
      simp [X,Y,hm,gm,hz,gz,diag_eq agree (0,0) rfl]
    simp [X,Y,hm,gm,hz,gz,h]
  have zt (v : Vertex) : X 0 v = Y 0 (v.2,v.1) := by
    rw [z]
    obtain ⟨a,b⟩ := v
    by_cases h : (a,b) = ((0,0) : Vertex)
    · simp only [Prod.mk.injEq] at h
      rw [h.1,h.2]
    have h' : (b,a) ≠ ((0,0) : Vertex) := by simpa [and_comm] using h
    simp [Y,gm,gz,h,h']
  let t := fun v : Vertex => g (v.2,v.1)
  have agt (v : Vertex) : (f v).toNat + (f (v.2,v.1)).toNat =
      (t v).toNat + (t (v.2,v.1)).toNat := by rw [agree,add_comm]
  have yt (n : ℕ) (v : Vertex) : Y (n+1) (v.2,v.1) =
      ((neighbors v).map (fun w => Y n (w.2,w.1))).sum +
      if t v then P (n+1) v else 0 := by rw [ys,reflect_sum,pt]
  have same (N i : ℕ) : V N i (0,0) = U N i (0,0) := by
    by_cases he : N%2=0
    · obtain ⟨m,rfl⟩ : ∃ m, N = 2*m := ⟨N/2,by omega⟩
      rw [readf,readg,obs]
    rw [(outside hz hs h₀ hm N i (0,0) (Or.inr he)).2,
      (outside gz gs g₀ gm N i (0,0) (Or.inr he)).2]
  let A := fun n v => if f v then X n v else 0
  let B := fun n v => if g v then Y n v else 0
  have eq (N : ℕ) :
      (∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex), P j v * A (N-j) v) =
        ∑ j ∈ range (N+1), ∑ v ∈ Iic ((N,N) : Vertex), P j v * B (N-j) v := by
    have eg := energy g gz gs g₀ gm N
    simp only [hw] at eg
    exact (energy f hz hs h₀ hm N).trans
      ((congrArg₂ (· + ·) (same N 2) (same N 1)).trans eg.symm)


  have other (v : Vertex) (h : f v ≠ g v) : f v = g (v.2,v.1) := by
    have c := agree v
    cases a : f v <;> cases b : g v <;> cases r : f (v.2,v.1) <;>
      cases s : g (v.2,v.1) <;> simp [a,b,r,s] at c h ⊢
  have here (v : Vertex) (h : f v ≠ g (v.2,v.1)) : f v = g v :=
    by_contra fun he => h (other v he)
  have sg (n : ℕ) (v : Vertex) (hv : v.2 < v.1) (hn : n+v.1+v.2 ≤ N)
      (k : f v ≠ g (v.2,v.1)) (u : Vertex) (hu : u.2 < u.1)
      (hle : 2*(max u.1 v.1 + max u.2 v.2) ≤ n+v.1+v.2) (d : f u ≠ g u) : f u = f v :=
    sameSign u v hu hv d k (by dsimp [N] at hn; omega)
  have right (n : ℕ) (v : Vertex) (hv : v.2 < v.1) (hn : n+v.1+v.2 ≤ N) :
      B n v + B n (v.2,v.1) ≤ A n v + A n (v.2,v.1) := by
    by_cases h : f v = g v
    · exact (fixed_pair f g agree P X Y pp pn pt po z xs ys n v hv h (sg n v hv hn)).1
    have st : f v ≠ t (v.2,v.1) → ∀ u : Vertex, u.2 < u.1 →
        2*(max u.1 v.1 + max u.2 v.2) ≤ n+v.1+v.2 → f u ≠ t u → f u = f v := by
      intro _ u hu len du
      exact (sameSign v u hv hu h du (by dsimp [N] at hn; omega)).symm
    rw [add_comm (B n v)]
    exact (fixed_pair f t agt P X (fun j w => Y j (w.2,w.1)) pp pn pt po zt xs yt n v hv
      (other v h) st).1
  have le (n : ℕ) (v : Vertex) (hn : n+v.1+v.2 ≤ N) :
      B n v + B n (v.2,v.1) ≤ A n v + A n (v.2,v.1) := by
    rcases lt_trichotomy v.2 v.1 with h|h|h
    · exact right n v h hn
    · have ee : (v.2,v.1) = v := Prod.ext h h.symm
      have s := skew_diff f g agree P X Y pt z xs ys n v
      rw [ee] at s
      unfold A B
      rw [ee,diag_eq agree v h,show X n v = Y n v by linarith]
    rw [add_comm (B n v),add_comm (A n v)]
    exact right n (v.2,v.1) h (by dsimp; omega)
  let m := N - (q.1+q.2)
  have len : m+q.1+q.2=N := by dsimp [m,N]; omega
  apply strict_at P pp pn pt po A B eq N le m q len
  exact (fixed_pair f g agree P X Y pp pn pt po z xs ys m q hq (here q kq)
    (sg m q hq len.le)).2 kq p hp len.symm dp

end HalfPlane

theorem main : H1 → H2 → OMA.R_mo_462058_R2.H3 := by
  classical
  intro arith tied f g fi gi obs
  have agree := GridID.recover arith f g obs
  by_contra ne
  let t := fun v : Vertex => g (v.2,v.1)
  have agt (v : Vertex) : (f v).toNat + (f (v.2,v.1)).toNat =
      (t v).toNat + (t (v.2,v.1)).toNat := by rw [agree,add_comm]
  have d : ¬∀ v : Vertex, v.2 < v.1 → f v = g v :=
    fun h => ne (.inl (HalfPlane.match_on_right agree h))
  have k : ¬∀ v : Vertex, v.2 < v.1 → f v = t v :=
    fun h => ne (.inr (congrFun (HalfPlane.match_on_right agt h)))
  push Not at d k
  have ex : ∃ m : ℕ, ∃ u v : Vertex, u.2 < u.1 ∧ v.2 < v.1 ∧
      f u ≠ g u ∧ f v ≠ g (v.2,v.1) ∧ max u.1 v.1 + max u.2 v.2 = m := by
    obtain ⟨p,hp,dp⟩ := d
    obtain ⟨q,hq,kq⟩ := k
    exact ⟨_,p,q,hp,hq,dp,kq,rfl⟩
  let m := Nat.find ex
  obtain ⟨p,q,hp,hq,dp,kq,eq⟩ := Nat.find_spec ex
  have least (u v : Vertex) (hu : u.2 < u.1) (hv : v.2 < v.1)
      (du : f u ≠ g u) (kv : f v ≠ g (v.2,v.1)) :
      m ≤ max u.1 v.1 + max u.2 v.2 := Nat.find_min' ex ⟨u,v,hu,hv,du,kv,rfl⟩
  have swap (v : Vertex) : (g v ≠ f (v.2,v.1)) ↔ (f v ≠ g (v.2,v.1)) := by
    have e := agree v
    cases a : f v <;> cases b : g v <;> cases r : f (v.2,v.1) <;>
      cases s : g (v.2,v.1) <;> simp [a,b,r,s] at e ⊢
  refine tied f g m fi gi obs agree least ?_ ?_
  · obtain ⟨u,v,hu,hv,du,kv,le,neq⟩ :=
      HalfPlane.opposite g f (fun w => (agree w).symm) (fun n => (obs n).symm)
        p q hp hq dp.symm ((swap q).mpr kq)
    have h := (swap v).mp kv
    refine ⟨u,v,hu,hv,du.symm,h,le_antisymm (le.trans_eq eq) (least u v hu hv du.symm h),?_⟩
    have ev : f v = g v := by
      have e := agree v
      cases a : f v <;> cases b : g v <;> cases r : f (v.2,v.1) <;>
        cases s : g (v.2,v.1) <;> simp [a,b,r,s] at e h ⊢
    rw [ev]
    cases a : f u <;> cases b : g u <;> cases c : g v <;> simp [a,b,c] at du neq ⊢
  obtain ⟨u,v,hu,hv,du,kv,le,neq⟩ := HalfPlane.opposite f g agree obs p q hp hq dp kq
  exact ⟨u,v,hu,hv,du,kv,le_antisymm (le.trans_eq eq) (least u v hu hv du kv),neq⟩

end OMA.R_mo_462058_R2_H3_R1
