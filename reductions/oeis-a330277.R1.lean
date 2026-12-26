import OMAStatements.S_oeis_a330277

/-!
# Omitted primes in the greedy square-sum walk
-- Credit: @moussan
Robert Israel's conjecture on A330277, using A083016 and the statement by
@cjchaffin. Israel noted on A083016 that Bunyakovsky implies continuation.
Here the goal also includes surjectivity.

If a prime p ≤ X is omitted, at most X of its square-sum neighbors can
occur in the walk. Each such visit consumes a distinct successor ≤ p.
Above X² the neighborhoods for different p ≤ X are disjoint. Hence under
a uniform prime supply, one omission forces the omitted set to exceed
every fixed sublinear power bound along arbitrarily large cutoffs.
-/

namespace OMA.R_oeis_a330277_R1

open OMA.S_oeis_a330277
open scoped Classical

/-- Uniform supply of prime values of t² - p on a common interval.
For each k, the upper endpoint can be as large as X^(2+1/k). -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∃ Y : ℕ, X < Y ∧ Y^k ≤ X^(2*k+1) ∧
      ∀ p ≤ X, Nat.Prime p →
        3*X ≤ ((Finset.Ioc (X^2) Y).filter fun q => Nat.Prime q ∧ IsSquare (p+q)).card

/-- Some power saving in the number of primes never visited.
Even a finite nonempty set of omissions is allowed by this condition. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∃ k : ℕ, 0 < k ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ((Finset.Icc 1 X).filter fun p => Nat.Prime p ∧
      ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = p).card ^ (k+1) ≤ X^k

theorem extend (h : H1) (p : ℕ) (hp : p.Prime) (s : Finset ℕ) :
    {q | eligible s p q}.Nonempty := by
  obtain ⟨N,hN⟩ := h 1 (by decide)
  let X := N + p + s.card + 1
  obtain ⟨Y,_,_,hy⟩ := hN X (by unfold X; omega)
  have many := hy p (by unfold X; omega) hp
  obtain ⟨q,hq,free⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((show s.card < 3*X by unfold X; omega).trans_le many)
  obtain ⟨_,prime,sq⟩ := Finset.mem_filter.mp hq
  exact ⟨q,prime,free,sq⟩

theorem walk_exists (h : H1) : ∃ a : ℕ → ℕ, IsGreedy a := by
  let next (z : ℕ × Finset ℕ) := sInf {q | eligible z.2 z.1 q}
  let g : ℕ → ℕ × Finset ℕ := Nat.rec (motive := fun _ => ℕ × Finset ℕ)
    (2,{2}) (fun _ z => (next z, insert (next z) z.2))
  let a (n : ℕ) := (g (n-1)).1
  have av (n : ℕ) : a (n+1) = (g n).1 := rfl
  have gp (n : ℕ) : (g n).1.Prime := by
    induction n with
    | zero => exact Nat.prime_two
    | succ n ih => exact (show eligible (g n).2 (g n).1 (next (g n)) from
        Nat.sInf_mem (extend h _ ih _)).1
  have seen (n : ℕ) : (Finset.Icc 1 (n+1)).image a = (g n).2 := by
    induction n with
    | zero =>
      rw [Finset.Icc_self, Finset.image_singleton]
      rfl
    | succ n ih =>
      have e : Finset.Icc 1 (n+1+1) = insert (n+1+1) (Finset.Icc 1 (n+1)) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [e, Finset.image_insert, ih]
      rfl
  refine ⟨a,rfl,?_⟩
  rintro (_|n) hn
  · omega
  rw [seen, av n]
  exact ⟨Nat.sInf_mem (extend h _ (gp n) _),
    fun q hq => Nat.sInf_le (s := {q | eligible (g n).2 (g n).1 q}) hq⟩

theorem visited_once {a : ℕ → ℕ} (ha : IsGreedy a)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (e : a i = a j) : i = j := by
  have aux (r s : ℕ) (hr : 1 ≤ r) (hlt : r < s) (eq : a r = a s) : False := by
    have hh := (ha.2 (s-1) (by omega)).1.2.1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hh
    exact hh (Finset.mem_image.mpr ⟨r,Finset.mem_Icc.mpr ⟨hr,by omega⟩,eq⟩)
  exact le_antisymm (le_of_not_gt fun lt => aux j i hj lt e.symm)
    (le_of_not_gt fun lt => aux i j hi lt e)

/-- Visiting a neighbor of an omitted prime uses up one of the small primes. -/
theorem visited_bound {a : ℕ → ℕ} (ha : IsGreedy a) {p : ℕ} (hp : p.Prime)
    (miss : ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = p) (U : Finset ℕ)
    (adj : ∀ q ∈ U, IsSquare (p+q)) :
    (U.filter fun q => ∃ i : ℕ, 1 ≤ i ∧ a i = q).card ≤ p := by
  let V := U.filter fun q => ∃ i : ℕ, 1 ≤ i ∧ a i = q
  have hv : ∀ q ∈ V, ∃ i : ℕ, 1 ≤ i ∧ a i = q :=
    fun _ hq => (Finset.mem_filter.mp hq).2
  choose! i hi eq using hv
  suffices V.card ≤ (Finset.Icc 1 p).card by simpa using this
  apply Finset.card_le_card_of_injOn fun q => a (i q + 1)
  · intro q hq
    have el : eligible ((Finset.Icc 1 (i q)).image a) (a (i q)) p := by
      refine ⟨hp,?_,?_⟩
      · intro used
        obtain ⟨j,hj,he⟩ := Finset.mem_image.mp used
        exact miss ⟨j,(Finset.mem_Icc.mp hj).1,he⟩
      · rw [eq q hq, add_comm]
        exact adj q (Finset.mem_filter.mp hq).1
    have hstep := ha.2 (i q) (hi q hq)
    exact Finset.mem_Icc.mpr ⟨hstep.1.1.pos,hstep.2 p el⟩
  · intro q hq r hr hqr
    have e := Nat.succ.inj (visited_once ha (by omega) (by omega) hqr)
    exact (eq q hq).symm.trans ((congrArg a e).trans (eq r hr))

theorem separated {p r q X : ℕ} (hp : p ≤ X) (hr : r ≤ X)
    (hq : X^2 < q) (h : IsSquare (p+q)) (h' : IsSquare (r+q)) : p = r := by
  have aux (u v : ℕ) (hv : v ≤ X) (lt : u < v) (hu : IsSquare (u+q))
      (hv' : IsSquare (v+q)) : False := by
    obtain ⟨i,hi⟩ := hu
    obtain ⟨j,hj⟩ := hv'
    have big : X < i := by
      by_contra! hle
      nlinarith [Nat.mul_le_mul hle hle]
    have next : i + 1 ≤ j := by
      by_contra! hle
      have hji : j ≤ i := by omega
      nlinarith [Nat.mul_le_mul hji hji]
    nlinarith [Nat.mul_le_mul next next]
  exact le_antisymm (le_of_not_gt fun lt => aux r p hp lt h' h)
    (le_of_not_gt fun lt => aux p r hr lt h h')

/-- Unconditional finite growth bound. No uniform distribution assumption
is needed here, only counts at this one pair of cutoffs. -/
theorem expand {a : ℕ → ℕ} (ha : IsGreedy a) (X Y : ℕ)
    (hm : ∀ p ≤ X, Nat.Prime p →
      3*X ≤ ((Finset.Ioc (X^2) Y).filter fun q => Nat.Prime q ∧ IsSquare (p+q)).card) :
    let M (t : ℕ) := (Finset.Icc 1 t).filter fun p => Nat.Prime p ∧
      ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = p
    (M X).card * (2*X) ≤ (M Y).card := by
  intro M
  let V (q : ℕ) := ∃ i : ℕ, 1 ≤ i ∧ a i = q
  let U (p : ℕ) := (Finset.Ioc (X^2) Y).filter fun q => Nat.Prime q ∧ IsSquare (p+q)
  let F (p : ℕ) := (U p).filter fun q => ¬ V q
  have lower (p : ℕ) (hp : p ∈ M X) : 2*X ≤ (F p).card := by
    obtain ⟨hr,prime,miss⟩ := Finset.mem_filter.mp hp
    have hx := (Finset.mem_Icc.mp hr).2
    have hlarge : 3*X ≤ (U p).card := hm p hx prime
    have hsmall : ((U p).filter V).card ≤ X :=
      (visited_bound ha prime miss (U p) (fun _ hq => (Finset.mem_filter.mp hq).2.2)).trans hx
    have hs : ((U p).filter V).card + (F p).card = (U p).card :=
      (U p).card_filter_add_card_filter_not V
    omega
  have dis : (↑(M X) : Set ℕ).PairwiseDisjoint F := by
    intro p hp r hr ne
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨hu,_,hs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
    have hs' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).2.2
    have px := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have rx := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
    exact ne (separated px rx (Finset.mem_Ioc.mp hu).1 hs hs')
  have sub : (M X).biUnion F ⊆ M Y := by
    intro q hq
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,hp',_⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp'.pos,(Finset.mem_Ioc.mp hr).2⟩,hp',hv⟩
  calc
    _ = ∑ _p ∈ M X, 2*X := by simp
    _ ≤ ∑ p ∈ M X, (F p).card := Finset.sum_le_sum lower
    _ = ((M X).biUnion F).card := (Finset.card_biUnion dis).symm
    _ ≤ _ := Finset.card_le_card sub

/-- If the omission count starts positive, the ratio X^k / M(X)^(k+1)
cannot stay at least one. Minimize a strict integer upper bound for it. -/
theorem descent (M : ℕ → ℕ) (k N : ℕ) (hN : 0 < N) (hpos : 0 < M N)
    (supply : ∀ X ≥ N, ∃ Y > X, Y^k ≤ X^(2*k+1) ∧ M X * (2*X) ≤ M Y)
    (saving : ∀ X ≥ N, M X ^ (k+1) ≤ X^k) : False := by
  let P (c : ℕ) := ∃ X ≥ N, X^k < c * M X ^ (k+1)
  have ex : ∃ c, P c := by
    refine ⟨N^k + 1,N,le_rfl,?_⟩
    exact (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ (pow_pos hpos _))
  let c := Nat.find ex
  obtain ⟨X,hx,hc⟩ := (show P c from Nat.find_spec ex)
  have hx0 := hN.trans_le hx
  have hc2 : 2 ≤ c := by
    by_contra! h
    have he := Nat.mul_le_mul_right (M X ^ (k+1)) (show c ≤ 1 by omega)
    rw [one_mul] at he
    exact (not_lt_of_ge (he.trans (saving X hx))) hc
  obtain ⟨Y,hy,hyb,hm⟩ := supply X hx
  have improved : P (c-1) := by
    refine ⟨Y,hx.trans hy.le,?_⟩
    have cb : c ≤ (c-1)*2^(k+1) := by
      have h2 : 2 ≤ (2:ℕ)^(k+1) := by
        simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ k+1 by omega)
      exact (show c ≤ (c-1)*2 by omega).trans (Nat.mul_le_mul_left _ h2)
    calc
      Y^k ≤ X^(2*k+1) := hyb
      _ = X^k * X^(k+1) := by rw [← pow_add]; ring
      _ < c * M X ^ (k+1) * X^(k+1) := Nat.mul_lt_mul_of_pos_right hc (pow_pos hx0 _)
      _ ≤ (c-1)*2^(k+1) * M X^(k+1) * X^(k+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cb)
      _ = (c-1) * (M X * (2*X))^(k+1) := by simp only [mul_pow]; ring
      _ ≤ (c-1) * M Y ^ (k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
  have bad : c ≤ c-1 := Nat.find_min' ex improved
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330277.main := by
  intro h₁ h₂
  obtain ⟨a,ha⟩ := walk_exists h₁
  refine ⟨a,ha,?_⟩
  intro p hp
  by_contra miss
  obtain ⟨k,hk,B,hB⟩ := h₂ a ha
  obtain ⟨A,hA⟩ := h₁ k hk
  let M (X : ℕ) := ((Finset.Icc 1 X).filter fun r => Nat.Prime r ∧
      ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = r).card
  let N := A + B + p + 1
  have pos : 0 < M N := Finset.card_pos.mpr
    ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,by unfold N; omega⟩,hp,miss⟩⟩
  apply descent M k N (by unfold N; omega) pos
  · intro X hX
    obtain ⟨Y,hy,hyb,hneigh⟩ := hA X (by unfold N at hX; omega)
    exact ⟨Y,hy,hyb,expand ha X Y hneigh⟩
  · exact fun X hX => hB X (by unfold N at hX; omega)

end OMA.R_oeis_a330277_R1
