import OMAReductions.R_mse_5038841_R1
import Mathlib

/-!
# Reduction mse-5038841.R1.H2.R2: escaping starts and terminal cycles

Take the least positive `n` with no route to `1`. Nothing below `n` is reachable from it, so
`n ≥ 1000` and `n` survives the residue sieve modulo `5120` (the 124 listed classes out of 5120).
* If infinitely many numbers are reachable from `n`, `H1` applies: no escape.
* If only finitely many are, a terminal strongly connected part of the reachable set exists,
  and its least element `c` lies on a cycle and again survives the sieve: `H2` applies to `c`.

`H1` and `H2` are the no-divergence and the no-cycle halves of the problem. Each is implied by
the target. The base range below `1000` and the sieve are proved here. This is a different split
from the residue split `mse-5038841.R1.H2.R1` (credit @aaddbda).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_5038841_R1_H2_R2

open OMA.S_mse_5038841 Relation

/-- No escape: a start in a core class with infinitely many reachable numbers can descend. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 5120 ∈ ([27, 31, 47, 71, 127, 159, 191, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 679, 719,
   767, 799, 831, 871, 879, 959, 1007, 1019, 1087, 1151, 1179, 1231, 1247, 1279, 1307, 1327,
   1351, 1407, 1439, 1471, 1511, 1519, 1627, 1639, 1647, 1727, 1791, 1819, 1919, 1951, 1959,
   2047, 2111, 2151, 2159, 2207, 2239, 2279, 2287, 2299, 2431, 2459, 2511, 2527, 2559, 2587,
   2591, 2607, 2687, 2719, 2791, 2799, 2879, 2907, 2919, 2927, 3007, 3039, 3071, 3099, 3199,
   3227, 3231, 3239, 3279, 3327, 3391, 3431, 3519, 3559, 3567, 3711, 3739, 3791, 3839, 3867,
   3871, 3911, 3967, 3999, 4031, 4079, 4159, 4187, 4199, 4287, 4319, 4351, 4379, 4479, 4507,
   4511, 4559, 4607, 4639, 4711, 4719, 4767, 4799, 4847, 4859, 4927, 4991, 5087, 5119] : List ℕ) →
  {k : ℕ | ReflTransGen Move n k}.Infinite →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m

/-- No terminal cycle: a start in a core class that lies on a cycle, whose finitely many
reachable numbers all lead back to it, can descend. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 5120 ∈ ([27, 31, 47, 71, 127, 159, 191, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 679, 719,
   767, 799, 831, 871, 879, 959, 1007, 1019, 1087, 1151, 1179, 1231, 1247, 1279, 1307, 1327,
   1351, 1407, 1439, 1471, 1511, 1519, 1627, 1639, 1647, 1727, 1791, 1819, 1919, 1951, 1959,
   2047, 2111, 2151, 2159, 2207, 2239, 2279, 2287, 2299, 2431, 2459, 2511, 2527, 2559, 2587,
   2591, 2607, 2687, 2719, 2791, 2799, 2879, 2907, 2919, 2927, 3007, 3039, 3071, 3099, 3199,
   3227, 3231, 3239, 3279, 3327, 3391, 3431, 3519, 3559, 3567, 3711, 3739, 3791, 3839, 3867,
   3871, 3911, 3967, 3999, 4031, 4079, 4159, 4187, 4199, 4287, 4319, 4351, 4379, 4479, 4507,
   4511, 4559, 4607, 4639, 4711, 4719, 4767, 4799, 4847, 4859, 4927, 4991, 5087, 5119] : List ℕ) →
  {k : ℕ | ReflTransGen Move n k}.Finite → TransGen Move n n →
  (∀ k : ℕ, ReflTransGen Move n k → ReflTransGen Move k n) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m

section Helpers

private def core : List ℕ :=
  [27, 31, 47, 71, 127, 159, 191, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 679, 719,
   767, 799, 831, 871, 879, 959, 1007, 1019, 1087, 1151, 1179, 1231, 1247, 1279, 1307, 1327,
   1351, 1407, 1439, 1471, 1511, 1519, 1627, 1639, 1647, 1727, 1791, 1819, 1919, 1951, 1959,
   2047, 2111, 2151, 2159, 2207, 2239, 2279, 2287, 2299, 2431, 2459, 2511, 2527, 2559, 2587,
   2591, 2607, 2687, 2719, 2791, 2799, 2879, 2907, 2919, 2927, 3007, 3039, 3071, 3099, 3199,
   3227, 3231, 3239, 3279, 3327, 3391, 3431, 3519, 3559, 3567, 3711, 3739, 3791, 3839, 3867,
   3871, 3911, 3967, 3999, 4031, 4079, 4159, 4187, 4199, 4287, 4319, 4351, 4379, 4479, 4507,
   4511, 4559, 4607, 4639, 4711, 4719, 4767, 4799, 4847, 4859, 4927, 4991, 5087, 5119]

private lemma half_move (x : ℕ) (h : x % 2 = 0) : Move x (x / 2) :=
  Or.inl ⟨Nat.even_iff.mpr h, rfl⟩

private lemma triple_move (x : ℕ) (h : x % 2 = 1) : Move x (3 * x + 1) :=
  Or.inr (Or.inr ⟨Nat.odd_iff.mpr h, rfl⟩)

private lemma fifth_move (x : ℕ) (h : x % 2 = 1) (hd : x % 5 = 0) : Move x (x / 5) :=
  Or.inr (Or.inl ⟨Nat.odd_iff.mpr h, Nat.dvd_of_mod_eq_zero hd, rfl⟩)

private lemma move_pos {x y : ℕ} (hx : 0 < x) (h : Move x y) : 0 < y := by
  simp only [Move, Nat.even_iff, Nat.odd_iff] at h
  omega

private lemma reach_pos {x y : ℕ} (hx : 0 < x) (h : ReflTransGen Move x y) : 0 < y := by
  induction h with
  | refl => exact hx
  | tail _ hm ih => exact move_pos ih hm

private lemma has_move (x : ℕ) : ∃ y, Move x y := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · exact ⟨_, half_move x h⟩
  · exact ⟨_, triple_move x h⟩

private def step (x : ℕ) : ℕ := if x = 1 then 1 else if x % 2 = 0 then x / 2 else 3 * x + 1

private lemma step_reach (x : ℕ) : ReflTransGen Move x (step x) := by
  unfold step
  split_ifs with h e
  · subst h; exact .refl
  · exact .single (half_move x e)
  · exact .single (triple_move x (by omega))

private lemma iter_reach (k x : ℕ) : ReflTransGen Move x (step^[k] x) := by
  induction k generalizing x with
  | zero => exact .refl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (step_reach x).trans (ih _)

set_option maxRecDepth 20000 in
private lemma small_table :
    (List.range 1000).all (fun n => n == 0 || step^[178] n == 1) = true := by
  decide +kernel

private lemma small_reach (n : ℕ) (hn : 0 < n) (hlt : n < 1000) : ReflTransGen Move n 1 := by
  have e := List.all_eq_true.mp small_table n (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, beq_iff_eq] at e
  have hit : step^[178] n = 1 := by
    rcases e with e | e
    · omega
    · exact e
  exact hit ▸ iter_reach 178 n

/-- Search for a route on `A * q + B` that ends below `5120 * q + r`. -/
private def chk (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, A, B =>
    decide (A ≤ 5120 ∧ 0 < B ∧ (B < r ∨ (r < 1000 ∧ B + A < r + 5120))) ||
    (decide (A % 2 = 0) &&
      (if B % 2 = 0 then chk r f (A / 2) (B / 2)
       else (decide (A % 5 = 0 ∧ B % 5 = 0) && chk r f (A / 5) (B / 5)) ||
         chk r f (3 * A) (3 * B + 1)))

private lemma chk_sound (r q : ℕ) (hq : r < 1000 → 1 ≤ q) : ∀ f A B, chk r f A B = true →
    ∃ m, 0 < m ∧ m < 5120 * q + r ∧ ReflTransGen Move (A * q + B) m
  | 0, _, _, h => by simp [chk] at h
  | f + 1, A, B, h => by
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hA, hB, hlt⟩ | ⟨h2, h⟩
    · refine ⟨A * q + B, by omega, ?_, .refl⟩
      rcases hlt with hlt | ⟨hr, hlt⟩
      · have := Nat.mul_le_mul_right q hA
        omega
      · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by have := hq hr; omega⟩
        have := Nat.mul_le_mul_right p hA
        rw [Nat.mul_add, Nat.mul_add]
        omega
    · obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a := ⟨A / 2, by omega⟩
      split_ifs at h with hB
      · obtain ⟨m, h1, h3, h4⟩ := chk_sound r q hq f _ _ h
        refine ⟨m, h1, h3, .head ?_ h4⟩
        have e : 2 * a / 2 * q + B / 2 = (2 * a * q + B) / 2 := by
          rw [show 2 * a / 2 = a by omega, Nat.mul_assoc]; omega
        rw [e]
        exact half_move _ (by rw [Nat.mul_assoc]; omega)
      · have hodd : (2 * a * q + B) % 2 = 1 := by rw [Nat.mul_assoc]; omega
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨h5, hb5⟩, h⟩ | h
        · obtain ⟨m, h1, h3, h4⟩ := chk_sound r q hq f _ _ h
          refine ⟨m, h1, h3, .head ?_ h4⟩
          obtain ⟨c, hc⟩ : ∃ c, 2 * a = 5 * c := ⟨2 * a / 5, by omega⟩
          have e : 2 * a / 5 * q + B / 5 = (2 * a * q + B) / 5 := by
            rw [show 2 * a / 5 = c by omega, hc, Nat.mul_assoc]; omega
          rw [e]
          exact fifth_move _ hodd (by rw [hc, Nat.mul_assoc]; omega)
        · obtain ⟨m, h1, h3, h4⟩ := chk_sound r q hq f _ _ h
          refine ⟨m, h1, h3, .head ?_ h4⟩
          have e : 3 * (2 * a) * q + (3 * B + 1) = 3 * (2 * a * q + B) + 1 := by ring
          rw [e]
          exact triple_move _ hodd

set_option maxRecDepth 100000 in
private lemma sieve_table : (List.range 5120).all
    (fun r => decide (r % 2 = 0) || core.contains r || chk r 30 5120 r) = true := by
  decide +kernel

/-- Outside the core classes there is always a descent. -/
private lemma sieve (n : ℕ) (hn : 1000 ≤ n) (hc : n % 5120 ∉ core) :
    ∃ m, 0 < m ∧ m < n ∧ ReflTransGen Move n m := by
  have e := List.all_eq_true.mp sieve_table (n % 5120)
    (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at e
  rcases e with (e | e) | e
  · exact ⟨n / 2, by omega, by omega, .single (half_move n (by omega))⟩
  · exact absurd e hc
  · obtain ⟨m, h1, h2, h3⟩ := chk_sound (n % 5120) (n / 5120) (by omega) _ _ _ e
    rw [Nat.div_add_mod] at h2 h3
    exact ⟨m, h1, h2, h3⟩

end Helpers

theorem main : H1 → H2 → OMA.R_mse_5038841_R1.H2 := by
  intro h1 h2
  suffices hall : ∀ x : ℕ, 0 < x → ReflTransGen Move x 1 from fun n hn => hall n (by omega)
  intro x
  induction x using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_contra hbad
    -- nothing below `n` is reachable from `n`
    have low : ∀ k, ReflTransGen Move n k → n ≤ k := by
      intro k hk
      by_contra hlt
      exact hbad (hk.trans (ih k (by omega) (reach_pos hn hk)))
    have big : 1000 ≤ n := by
      by_contra hlt
      exact hbad (small_reach n hn (by omega))
    by_cases fin : {k : ℕ | ReflTransGen Move n k}.Finite
    · -- a reachable `y` with the fewest reachable numbers is terminal
      obtain ⟨y, hy, ymin⟩ := Set.exists_min_image {k : ℕ | ReflTransGen Move n k}
        (fun y => {k : ℕ | ReflTransGen Move y k}.ncard) fin ⟨n, .refl⟩
      have finy : {k : ℕ | ReflTransGen Move y k}.Finite :=
        fin.subset fun k hk => ReflTransGen.trans hy hk
      have term : ∀ z, ReflTransGen Move y z → ReflTransGen Move z y := by
        intro z hz
        have sub : {k : ℕ | ReflTransGen Move z k} ⊆ {k : ℕ | ReflTransGen Move y k} :=
          fun k hk => ReflTransGen.trans hz hk
        have eq := Set.eq_of_subset_of_ncard_le sub (ymin z (ReflTransGen.trans hy hz)) finy
        have : y ∈ {k : ℕ | ReflTransGen Move z k} := by rw [eq]; exact ReflTransGen.refl
        exact this
      obtain ⟨c, hc, cmin⟩ := Set.exists_min_image {k : ℕ | ReflTransGen Move y k}
        id finy ⟨y, .refl⟩
      have hyc : ReflTransGen Move y c := hc
      have clow : ∀ k, ReflTransGen Move c k → c ≤ k := fun k hk => cmin k (hyc.trans hk)
      have cbig : 1000 ≤ c := big.trans (low c (ReflTransGen.trans hy hyc))
      have ccore : c % 5120 ∈ core := by
        by_contra h
        obtain ⟨m, _, hlt, hm⟩ := sieve c cbig h
        exact absurd (clow m hm) (by omega)
      have back : ∀ k, ReflTransGen Move c k → ReflTransGen Move k c :=
        fun k hk => (term k (hyc.trans hk)).trans hyc
      obtain ⟨z, hz⟩ := has_move c
      have cyc : TransGen Move c c := TransGen.head' hz (back z (.single hz))
      obtain ⟨m, _, hlt, hm⟩ := h2 c cbig ccore
        (finy.subset fun k hk => ReflTransGen.trans hyc hk) cyc back
      exact absurd (clow m hm) (by omega)
    · have ncore : n % 5120 ∈ core := by
        by_contra h
        obtain ⟨m, _, hlt, hm⟩ := sieve n big h
        exact absurd (low m hm) (by omega)
      obtain ⟨m, _, hlt, hm⟩ := h1 n big ncore fin
      exact absurd (low m hm) (by omega)

end OMA.R_mse_5038841_R1_H2_R2
