import OMAStatements.S_mo_483988

open OMA.S_mo_483988

namespace TailGame

-- 将对手的第一次走子与下一步合并成一步，保持两步增量之和。
private def mergeMove (p : Fin 2) (k a b : ℕ) : ℕ :=
  if k < 1 - p.val then a else if k = 1 - p.val then a + b + 1 else b

private lemma pairedPlays (p : Fin 2) (σ : (n : ℕ) → (Fin n → ℕ) → ℕ) :
    ∃ x y : ℕ → ℕ, Follows p σ x ∧ Follows p σ y ∧
      ∀ k : ℕ, levels x (k + 2) = levels y (k + 1) := by
  -- x 中该方走子时直接用 σ，其余轮次用 σ 对合并后的历史作答。
  -- 计算合并历史中的第 i 项只需要 x 的第 i 项和第 i+1 项。
  let step : (n : ℕ) → ((m : ℕ) → m < n → ℕ) → ℕ :=
    fun n prev =>
      if n % 2 = p.val then σ n (fun i => prev i.val i.isLt)
      else σ (n - 1) (fun i =>
        mergeMove p i.val (prev i.val (by omega)) (prev (i.val + 1) (by omega)))
  let x : ℕ → ℕ := fun n => Nat.strongRecOn (motive := fun _ => ℕ) n step
  let y : ℕ → ℕ := fun n => mergeMove p n (x n) (x (n + 1))
  have recX (n : ℕ) : x n = step n (fun m _ => x m) :=
    Nat.strongRecOn_eq step n
  have fx : Follows p σ x := by
    intro n hn
    rw [recX n]
    simp only [step, if_pos hn]
  have shift (n : ℕ) (hn : 1 - p.val < n) : y n = x (n + 1) := by
    simp only [y, mergeMove, if_neg (not_lt.mpr hn.le), if_neg hn.ne']
  refine ⟨x, y, fx, ?_, ?_⟩
  · intro n hn
    cases n with
    | zero =>
      have hp : p.val = 0 := hn.symm
      have hy : y 0 = x 0 := by simp [y, mergeMove, hp]
      rw [hy, fx 0 hn]
      apply congrArg (σ 0)
      funext i
      exact Fin.elim0 i
    | succ n =>
      have ho : (n + 1 + 1) % 2 ≠ p.val := by omega
      rw [shift (n + 1) (by omega), recX (n + 1 + 1)]
      simp only [step, if_neg ho]
      rfl
  · intro k
    induction k with
    | zero =>
      have hp : p.val = 0 ∨ p.val = 1 := by omega
      rcases hp with hp | hp <;> simp [levels, y, mergeMove, hp] <;> omega
    | succ k ih =>
      change levels x (k + 2) + (x (k + 3) + 1) =
        levels y (k + 1) + (y (k + 2) + 1)
      rw [ih, shift (k + 2) (by omega)]

-- 公共尾部可沿另一次对齐传递。两侧新增的偏移量分别是 s 和 r。
private lemma transfer {u v z : ℕ → ℕ} {r s a b : ℕ}
    (h : ∀ k : ℕ, u (k + r) = v (k + s)) (ha : Align u z a b) :
    Align v z (a + s) (b + r) := by
  intro k
  calc
    v (a + s + k) = v (a + k + s) := by rw [Nat.add_right_comm a s k]
    _ = u (a + k + r) := (h _).symm
    _ = u (a + (r + k)) := by rw [show a + k + r = a + (r + k) by omega]
    _ = z (b + (r + k)) := ha _
    _ = z (b + r + k) := by rw [Nat.add_assoc]

-- 两局若都由先手获胜，最小下标必须相等。严格递增性又使对齐的
-- 相对偏移量唯一，与两局相差一步矛盾。
private lemma incompatible (E : Ordinal.{0} → ℕ → ℕ) {x y : ℕ → ℕ}
    (hx : StrictMono (levels x))
    (h : ∀ k : ℕ, levels x (k + 2) = levels y (k + 1)) :
    ¬ (payoff E x ∧ payoff E y) := by
  rintro ⟨⟨i, a, b, ha, hab, hi⟩, ⟨j, c, d, hc, hcd, hj⟩⟩
  have hc' := transfer (fun k => (h k).symm) hc
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hj i hij _ _ (transfer h ha)
  · subst j
    have he : a + (d + 1) = (c + 2) + b := by
      apply hx.injective
      rw [ha (d + 1), hc' b, Nat.add_comm b (d + 1)]
    omega
  · exact hi j hij _ _ hc'

-- 若有列项与 x 的累积序列共享尾部，则最小下标在两局中相同。
-- 对齐偏移量的奇偶性决定先手在哪一局获胜。
private lemma covered (E : Ordinal.{0} → ℕ → ℕ) {x y : ℕ → ℕ}
    (h : ∀ k : ℕ, levels x (k + 2) = levels y (k + 1))
    (hit : ∃ i a b, Align (levels x) (E i) a b) :
    payoff E x ∨ payoff E y := by
  let S : Set Ordinal.{0} := {i | ∃ a b, Align (levels x) (E i) a b}
  obtain ⟨i, ⟨a, b, ha⟩, hmin⟩ := wellFounded_lt.has_min S hit
  by_cases hp : a % 2 = b % 2
  · exact Or.inl ⟨i, a, b, ha, hp, fun j hj c d hc => hmin j ⟨c, d, hc⟩ hj⟩
  · refine Or.inr ⟨i, a + 1, b + 2, transfer h ha, by omega, ?_⟩
    intro j hj c d hc
    exact hmin j ⟨_, _, transfer (fun k => (h k).symm) hc⟩ hj

end TailGame

open TailGame

theorem OMA.solution : type_of% @OMA.S_mo_483988.main := by
  intro p σ
  obtain ⟨x, y, fx, fy, h⟩ := pairedPlays p σ
  have hx : StrictMono (levels x) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [levels]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  refine ⟨x, y, fx, fy, hx, ?_⟩
  intro E
  constructor
  · rintro ⟨wx, wy⟩
    have hp : p.val ≠ 0 := fun he =>
      incompatible E hx h ⟨wx.mpr he, wy.mpr he⟩
    refine ⟨by omega, ?_⟩
    intro i a b ha
    rcases covered E h ⟨i, a, b, ha⟩ with win | win
    · exact hp (wx.mp win)
    · exact hp (wy.mp win)
  · rintro ⟨hp, miss⟩
    have nx : ¬ payoff E x := by
      rintro ⟨i, a, b, ha, -, -⟩
      exact miss i a b ha
    have ny : ¬ payoff E y := by
      rintro ⟨i, a, b, ha, -, -⟩
      exact miss i _ _ (transfer (fun k => (h k).symm) ha)
    simp [nx, ny, hp]
