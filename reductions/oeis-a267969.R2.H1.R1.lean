import OMAReductions.R_oeis_a267969_R2

-- Reduction oeis-a267969.R2.H1.R1 of step oeis-a267969.R2.H1
-- Credit: @MonMothma1ABY
-- Source: https://oeis.org/A267969

/-!
An odd state x > 1 is followed by 5x+1. If this is halved v times
before the next odd state y, then 2^v y = 1 modulo 5. For v = 1,2,3,4
the residues of y are 3,4,2,1 respectively. Give them weights 6,4,2,0.
The exceptional event v ≥ 5 is just x = 19 modulo 32.

The potential below implements this accounting one ordinary step at
a time. Count odd states Q, their total weight A, exceptional events B
and the parent's residue cost R. On every prefix,
  3R + A ≤ n + 4Q + 5B + 10.
Two open frequency bounds, one modulo 5 and one modulo 32, would give
3R ≤ n + 10 on arbitrarily long prefixes. The bounded error disappears
when we pass from prefixes to intervals. The two ten-cycles provide
opposite controls for the two frequency bounds.
-/

namespace OMA.R_oeis_a267969_R2_H1_R1

open OMA.S_oeis_a267969 Function Finset

/-- On arbitrarily long prefixes the mean weight on odd states is
at least 22/5, expressed without a division. -/
def H1 : Prop :=
  ∀ k ∈ ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ),
    (∀ j : ℕ, T^[j] k ≠ 1) →
    ∀ N : ℕ, ∃ n ≥ N,
      22 * (∑ i ∈ range n, if (T^[i] k) % 2 = 1 then 1 else 0) ≤
      5 * (∑ i ∈ range n,
        let x := T^[i] k
        if x % 2 = 1 then
          (if x % 5 = 3 then 6 else if x % 5 = 4 then 4 else if x % 5 = 2 then 2 else 0)
        else 0)

/-- Eventually at most 2/25 of the odd states in a prefix start a
run of five or more halvings. -/
def H2 : Prop :=
  ∀ k ∈ ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ),
    (∀ j : ℕ, T^[j] k ≠ 1) →
    ∃ M : ℕ, ∀ n ≥ M,
      25 * (∑ i ∈ range n, if (T^[i] k) % 32 = 19 then 1 else 0) ≤
      2 * (∑ i ∈ range n, if (T^[i] k) % 2 = 1 then 1 else 0)

/-- An integer endpoint error c can be absorbed by taking one of c+1
consecutive intervals. The conclusion includes the interval's location. -/
lemma subwindow (f : ℕ → ℕ) (N c n : ℕ) (long : (c+1)*N ≤ n)
    (cheap : 3 * (∑ i ∈ range n, f i) ≤ n+c) :
    ∃ a m : ℕ, a + m ≤ n ∧ N ≤ m ∧ 3 * (∑ i ∈ range m, f (a+i)) ≤ m := by
  by_contra! bad
  have many (b : ℕ) : ∀ t : ℕ, (b+1)*N ≤ t → t ≤ n →
      t+(b+1) ≤ 3 * (∑ i ∈ range t, f i) := by
    induction b with
    | zero =>
      intro t lo hi
      simp only [zero_add, one_mul] at lo
      have one := bad 0 t (by omega) lo
      simp only [zero_add] at one
      omega
    | succ b ih =>
      intro t lo hi
      rw [Nat.succ_mul] at lo
      have one := bad (t-N) N (by omega) (le_refl _)
      have prev := ih (t-N) (by omega) (by omega)
      have split := sum_range_add f (t-N) N
      rw [Nat.sub_add_cancel (by omega : N ≤ t)] at split
      omega
  have last := many c n long (le_refl _)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- P uses only x modulo 160. A single halving needs one additional
input bit. Use the odd branch also at representative 1 for x = 321, ... -/
lemma transitions :
  let W : ℕ → ℕ := fun x =>
    if x % 5 = 3 then 6 else if x % 5 = 4 then 4 else if x % 5 = 2 then 2 else 0
  let Q : ℕ → ℕ := fun x => if x % 2 = 1 then 1 else 0
  let A : ℕ → ℕ := fun x => if x % 2 = 1 then W x else 0
  let B : ℕ → ℕ := fun x => if x % 32 = 19 then 1 else 0
  let R : ℕ → ℕ := fun x =>
    (if x % 4 = 3 then 1 else 0) + (if x % 8 = 3 then 1 else 0) +
      (if x % 16 = 3 then 1 else 0)
  let F : ℕ → ℕ := fun z =>
    if z % 2 = 1 then W z + 4 else
    if z % 4 = 2 then W (z/2) + 3 else
    if z % 8 = 4 then W (z/4) + 2 else
    if z % 16 = 8 then W (z/8) + 1 else
    if z % 32 = 16 then W (z/16) else 5
  let P : ℕ → ℕ := fun x => F (x % 160)
  ∀ t : Fin 320,
    let z := t.val
    let y := if z % 2 = 1 then 5*z+1 else z/2
    P z ≤ 10 ∧ 3 * R z + A z + P y ≤ 1 + 4 * Q z + 5 * B z + P z := by
  decide +kernel

/-- A one-step inequality with a bounded endpoint term. -/
lemma certificate :
  let W : ℕ → ℕ := fun x =>
    if x % 5 = 3 then 6 else if x % 5 = 4 then 4 else if x % 5 = 2 then 2 else 0
  let Q : ℕ → ℕ := fun x => if x % 2 = 1 then 1 else 0
  let A : ℕ → ℕ := fun x => if x % 2 = 1 then W x else 0
  let B : ℕ → ℕ := fun x => if x % 32 = 19 then 1 else 0
  let R : ℕ → ℕ := fun x =>
    (if x % 4 = 3 then 1 else 0) + (if x % 8 = 3 then 1 else 0) +
      (if x % 16 = 3 then 1 else 0)
  ∃ P : ℕ → ℕ, ∀ x : ℕ, x ≠ 1 →
    P x ≤ 10 ∧ 3 * R x + A x + P (T x) ≤ 1 + 4 * Q x + 5 * B x + P x := by
  intro W Q A B R
  let F : ℕ → ℕ := fun z =>
    if z % 2 = 1 then W z + 4 else
    if z % 4 = 2 then W (z/2) + 3 else
    if z % 8 = 4 then W (z/4) + 2 else
    if z % 16 = 8 then W (z/8) + 1 else
    if z % 32 = 16 then W (z/16) else 5
  let P : ℕ → ℕ := fun x => F (x % 160)
  refine ⟨P, ?_⟩
  intro x hx
  let z := x % 320
  let y := if z % 2 = 1 then 5*z+1 else z/2
  have tab : P z ≤ 10 ∧ 3 * R z + A z + P y ≤ 1 + 4 * Q z + 5 * B z + P z :=
    transitions ⟨z, Nat.mod_lt _ (by decide)⟩
  have h2 : z % 2 = x % 2 := by dsimp [z]; omega
  have h4 : z % 4 = x % 4 := by dsimp [z]; omega
  have h5 : z % 5 = x % 5 := by dsimp [z]; omega
  have h8 : z % 8 = x % 8 := by dsimp [z]; omega
  have h16 : z % 16 = x % 16 := by dsimp [z]; omega
  have h32 : z % 32 = x % 32 := by dsimp [z]; omega
  have hz : z % 160 = x % 160 := by dsimp [z]; omega
  have hy : y % 160 = T x % 160 := by
    dsimp [y, z, T]
    split_ifs <;> omega
  have eqP : P z = P x := congrArg F hz
  have eqT : P y = P (T x) := congrArg F hy
  have eqR : R z = R x := by dsimp [R]; rw [h4, h8, h16]
  have eqA : A z = A x := by dsimp [A, W]; rw [h2, h5]
  have eqQ : Q z = Q x := by dsimp [Q]; rw [h2]
  have eqB : B z = B x := by dsimp [B]; rw [h32]
  rwa [eqP, eqR, eqA, eqT, eqQ, eqB] at tab

lemma prefix_bound (k : ℕ) (avoid : ∀ j : ℕ, T^[j] k ≠ 1) (n : ℕ) :
  let W : ℕ → ℕ := fun x =>
    if x % 5 = 3 then 6 else if x % 5 = 4 then 4 else if x % 5 = 2 then 2 else 0
  let Q : ℕ → ℕ := fun x => if x % 2 = 1 then 1 else 0
  let A : ℕ → ℕ := fun x => if x % 2 = 1 then W x else 0
  let B : ℕ → ℕ := fun x => if x % 32 = 19 then 1 else 0
  let R : ℕ → ℕ := fun x =>
    (if x % 4 = 3 then 1 else 0) + (if x % 8 = 3 then 1 else 0) +
      (if x % 16 = 3 then 1 else 0)
  3 * (∑ i ∈ range n, R (T^[i] k)) + (∑ i ∈ range n, A (T^[i] k)) ≤
    n + 4 * (∑ i ∈ range n, Q (T^[i] k)) + 5 * (∑ i ∈ range n, B (T^[i] k)) + 10 := by
  intro W Q A B R
  obtain ⟨P, step⟩ : ∃ P : ℕ → ℕ, ∀ x : ℕ, x ≠ 1 →
      P x ≤ 10 ∧ 3 * R x + A x + P (T x) ≤ 1 + 4 * Q x + 5 * B x + P x := certificate
  have init : P k ≤ 10 := (step k (avoid 0)).1
  have bound :
      3 * (∑ i ∈ range n, R (T^[i] k)) + (∑ i ∈ range n, A (T^[i] k)) + P (T^[n] k) ≤
      n + 4 * (∑ i ∈ range n, Q (T^[i] k)) + 5 * (∑ i ∈ range n, B (T^[i] k)) + P k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have one := (step (T^[n] k) (avoid n)).2
      rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, iterate_succ_apply']
      omega
  omega

/-- The cycle through 13 has the required odd weight but too many
exceptional states. The cycle through 17 has the reverse behavior. -/
lemma controls :
  let W : ℕ → ℕ := fun x =>
    if x % 5 = 3 then 6 else if x % 5 = 4 then 4 else if x % 5 = 2 then 2 else 0
  let Q : ℕ → ℕ := fun x => if x % 2 = 1 then 1 else 0
  let A : ℕ → ℕ := fun x => if x % 2 = 1 then W x else 0
  let B : ℕ → ℕ := fun x => if x % 32 = 19 then 1 else 0
  T^[10] 13 = 13 ∧ T^[10] 17 = 17 ∧
  (∑ i ∈ range 10, Q (T^[i] 13)) = 3 ∧
  (∑ i ∈ range 10, A (T^[i] 13)) = 18 ∧
  (∑ i ∈ range 10, B (T^[i] 13)) = 1 ∧
  (∑ i ∈ range 10, Q (T^[i] 17)) = 3 ∧
  (∑ i ∈ range 10, A (T^[i] 17)) = 10 ∧
  (∑ i ∈ range 10, B (T^[i] 17)) = 0 := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a267969_R2.H1 := by
  intro weights rare k hk N
  by_cases hit : ∃ j : ℕ, T^[j] k = 1
  · obtain ⟨j, hj⟩ := hit
    refine ⟨j, N, le_refl _, ?_⟩
    have tail (i : ℕ) : T^[j+i] k = 1 := by
      rw [Nat.add_comm, iterate_add_apply, hj, OMA.R_oeis_a267969_R2.at_one]
    simp [tail]
  have avoid : ∀ j : ℕ, T^[j] k ≠ 1 := fun j e => hit ⟨j,e⟩
  obtain ⟨M, low⟩ := rare k hk avoid
  obtain ⟨n, hn, high⟩ := weights k hk avoid (M + 11*N)
  have few := low n (by omega)
  let W : ℕ → ℕ := fun x =>
    if x % 5 = 3 then 6 else if x % 5 = 4 then 4 else if x % 5 = 2 then 2 else 0
  let Q : ℕ → ℕ := fun x => if x % 2 = 1 then 1 else 0
  let A : ℕ → ℕ := fun x => if x % 2 = 1 then W x else 0
  let B : ℕ → ℕ := fun x => if x % 32 = 19 then 1 else 0
  let R : ℕ → ℕ := fun x =>
    (if x % 4 = 3 then 1 else 0) + (if x % 8 = 3 then 1 else 0) +
      (if x % 16 = 3 then 1 else 0)
  have hA : 22 * (∑ i ∈ range n, Q (T^[i] k)) ≤ 5 * (∑ i ∈ range n, A (T^[i] k)) := high
  have hB : 25 * (∑ i ∈ range n, B (T^[i] k)) ≤ 2 * (∑ i ∈ range n, Q (T^[i] k)) := few
  have paid : 3 * (∑ i ∈ range n, R (T^[i] k)) + (∑ i ∈ range n, A (T^[i] k)) ≤
      n + 4 * (∑ i ∈ range n, Q (T^[i] k)) + 5 * (∑ i ∈ range n, B (T^[i] k)) + 10 :=
    prefix_bound k avoid n
  have cheap : 3 * (∑ i ∈ range n, R (T^[i] k)) ≤ n + 10 := by
    linarith only [paid, hA, hB]
  obtain ⟨a,m,_,hm,ok⟩ := subwindow (fun i => R (T^[i] k)) N 10 n (by omega) cheap
  exact ⟨a,m,hm,ok⟩

end OMA.R_oeis_a267969_R2_H1_R1
