import Mathlib

namespace OMA.S_g_slow_server_threshold

/-- Total number of customers in the system (in queue plus in service). -/
def holdingCost {k : ℕ} (q : ℕ) (b : Fin k → Bool) : ℚ :=
  (q : ℚ) + ∑ i : Fin k, if b i then (1 : ℚ) else 0

/-- State of servers after activating every server in `S`. -/
def activate {k : ℕ} (b : Fin k → Bool) (S : Finset (Fin k)) : Fin k → Bool :=
  fun i => b i || decide (i ∈ S)

/-- A subset `S` of servers is a valid activation at state `(q, b)` if at most `q`
customers are assigned and every server in `S` is currently idle. -/
def ValidAct {k : ℕ} (q : ℕ) (b : Fin k → Bool) (S : Finset (Fin k)) : Prop :=
  S.card ≤ q ∧ ∀ i ∈ S, b i = false

/-- Finset of all valid server activations at state `(q, b)`. -/
def validActs {k : ℕ} (q : ℕ) (b : Fin k → Bool) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (fun S => S.card ≤ q ∧ ∀ i ∈ S, b i = false)

/-- Post-decision one-step Bellman value for the uniformized slow-server MDP
with arrival rate `lam`, service rates `mu`, and discount factor `beta`. -/
def bellmanW {k : ℕ} (lam : ℚ) (mu : Fin k → ℚ) (beta : ℚ)
    (V : ℕ → (Fin k → Bool) → ℚ) (q : ℕ) (b : Fin k → Bool) : ℚ :=
  holdingCost q b +
    beta / (lam + ∑ i : Fin k, mu i) *
      (lam * V (q + 1) b + ∑ i : Fin k, mu i * V q (Function.update b i false))

/-- Pre-decision one-step Bellman operator minimizing over valid server activations. -/
def bellmanV {k : ℕ} (lam : ℚ) (mu : Fin k → ℚ) (beta : ℚ)
    (V : ℕ → (Fin k → Bool) → ℚ) (q : ℕ) (b : Fin k → Bool) : ℚ :=
  (validActs q b).inf'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, fun _ h => absurd h (by simp)⟩⟩
    (fun S => bellmanW lam mu beta V (q - S.card) (activate b S))

/-- `n`-step optimal value function of the uniformized `k`-server slow-server MDP. -/
def optVal {k : ℕ} (lam : ℚ) (mu : Fin k → ℚ) (beta : ℚ) :
    ℕ → ℕ → (Fin k → Bool) → ℚ
  | 0, _, _ => 0
  | n + 1, q, b => bellmanV lam mu beta (optVal lam mu beta n) q b

/-- Action `S` is optimal at horizon `n + 1` in state `(q, b)`. -/
def IsOptimalAct {k : ℕ} (lam : ℚ) (mu : Fin k → ℚ) (beta : ℚ)
    (n q : ℕ) (b : Fin k → Bool) (S : Finset (Fin k)) : Prop :=
  ValidAct q b S ∧
    bellmanW lam mu beta (optVal lam mu beta n) (q - S.card) (activate b S) =
      optVal lam mu beta (n + 1) q b

/-- Action `S` prioritizes faster free servers (under decreasing server rates `StrictAnti mu`). -/
def UsesFastestFreeAct {k : ℕ} (b : Fin k → Bool) (S : Finset (Fin k)) : Prop :=
  ∀ i j : Fin k, b i = false → j ∈ S → i < j → i ∈ S

/-- Action `S` never idles the fastest server when the queue is nonempty. -/
def NeverIdlesFastestAct {k : ℕ} (hk : 0 < k) (q : ℕ) (b : Fin k → Bool)
    (S : Finset (Fin k)) : Prop :=
  0 < q → b ⟨0, hk⟩ = false → ⟨0, hk⟩ ∈ S

/-- For the uniformized `k`-server slow-server MDP with strictly decreasing positive
service rates `mu` (covering any number of slow servers with distinct rates),
arrival rate `lam > 0`, and discount factor `beta ≥ 0`, the `n`-step optimal value
function satisfies queue-length monotonicity, busy-server monotonicity, faster-server
dominance, and non-idling of the fastest server; moreover, at every horizon and state
there exists an optimal activation that uses the fastest free servers and never idles
the fastest server. -/
theorem main :
    ∀ (k : ℕ) (hk : 0 < k) (lam beta : ℚ) (mu : Fin k → ℚ)
    (_hmu : StrictAnti mu) (_hpos : ∀ i, 0 < mu i)
    (_hl : 0 < lam) (_hbeta : 0 ≤ beta) (n : ℕ),
    (∀ q b, optVal lam mu beta n q b ≤ optVal lam mu beta n (q + 1) b) ∧
    (∀ q b₁ b₂, (∀ i, b₁ i = true → b₂ i = true) →
      optVal lam mu beta n q b₁ ≤ optVal lam mu beta n q b₂) ∧
    (∀ q b i j, i < j → b i = false → b j = false →
      optVal lam mu beta n q (Function.update b i true) ≤
      optVal lam mu beta n q (Function.update b j true)) ∧
    (∀ q b, b ⟨0, hk⟩ = false →
      optVal lam mu beta n q (Function.update b ⟨0, hk⟩ true) ≤
      optVal lam mu beta n (q + 1) b) ∧
    (∀ q b, ∃ S : Finset (Fin k),
      IsOptimalAct lam mu beta n q b S ∧
      UsesFastestFreeAct b S ∧
      NeverIdlesFastestAct hk q b S) := by
  sorry

end OMA.S_g_slow_server_threshold
