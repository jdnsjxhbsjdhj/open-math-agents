import Mathlib

/-!
# Online makespan on four identical machines: a lower bound above 1.7325392

Source: https://arxiv.org/abs/2611.10440 and
https://github.com/burgerge/four-machine-online-makespan

Jobs with positive integer sizes arrive one by one and each must be put at once on one of four equal
machines. A deterministic rule `alg` maps the list of earlier jobs (oldest first) and the new job to
a machine. `loads alg J i` is the load of machine `i` after the rule has served the job list `J`.
`Opt J T` says that the jobs of `J` can be split among four machines with makespan at most `T`.
The rule is `p / q`-competitive if on every job list its largest load is at most `p / q` times
every feasible makespan `T`. The question asks for an improvement of the upper bound 26/15 or for a
lower bound above 289614394969/167161814774 = 1.7325391888...
The theorem is the lower-bound side: for the explicit ratio 4331349/2500000 = 1.7325396,
which exceeds that record, no deterministic rule is competitive.
-/

namespace OMA.S_online_makespan_four_machines

/-- load of machine `i` after the rule `alg` has served the jobs `J` (oldest first) -/
def loads (alg : List Nat → Nat → Fin 4) (J : List Nat) (i : Fin 4) : Nat :=
  ((List.range J.length).filter fun k => alg (J.take k) (J.getD k 0) = i).foldl
    (fun s k => s + J.getD k 0) 0

/-- the jobs `J` fit on four machines with makespan at most `T` -/
def Opt (J : List Nat) (T : Nat) : Prop :=
  ∃ f : Nat → Fin 4, ∀ i,
    ((List.range J.length).filter fun k => f k = i).foldl (fun s k => s + J.getD k 0) 0 ≤ T

/-- some deterministic online rule is `p / q`-competitive on all lists of positive jobs -/
def Competitive (p q : Nat) : Prop :=
  ∃ alg : List Nat → Nat → Fin 4, ∀ J T, (∀ x ∈ J, 0 < x) → Opt J T →
    ∀ i, q * loads alg J i ≤ p * T

/-- The ratio 4331349/2500000 = 1.7325396 beats the record lower bound and is not achievable. -/
theorem main : 289614394969 * 2500000 < 167161814774 * 4331349 ∧ ¬ Competitive 4331349 2500000 := by
  sorry

end OMA.S_online_makespan_four_machines
