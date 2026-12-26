import OMAReductions.R_mo_251558_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Step mo-251558.R1.H2.R2.H3.R1.H2.R1.H1: general k-vertex zigzag reroute
-- Credit: @bigdegenenergy

namespace OMA.P_mo_251558_R1_H2_R2_H3_R1_H2_R1_H1

variable {V : Type} {G : SimpleGraph V}

def walkTake {u v : V} : ∀ (p : G.Walk u v) (k : ℕ), G.Walk u (p.getVert k)
  | .nil, _ => .nil
  | .cons _ _, 0 => .nil
  | .cons h q, k + 1 => .cons h (walkTake q k)

def walkDrop {u v : V} : ∀ (p : G.Walk u v) (k : ℕ), G.Walk (p.getVert k) v
  | .nil, _ => .nil
  | .cons h q, 0 => .cons h q
  | .cons _ q, k + 1 => walkDrop q k

theorem walkTake_append_walkDrop {u v : V} (p : G.Walk u v) (k : ℕ) :
    (walkTake p k).append (walkDrop p k) = p := by
  induction p generalizing k with
  | nil => simp [walkTake, walkDrop]
  | cons h q ih =>
    cases k with
    | zero => rfl
    | succ k => exact congrArg (SimpleGraph.Walk.cons h) (ih k)

theorem walkTake_length {u v : V} (p : G.Walk u v) (k : ℕ) (hk : k ≤ p.length) :
    (walkTake p k).length = k := by
  induction p generalizing k with
  | nil =>
    simp at hk
    subst hk
    rfl
  | cons h q ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (SimpleGraph.Walk.cons h (walkTake q k)).length = k + 1
      rw [SimpleGraph.Walk.length_cons, ih k (by simpa using hk)]

theorem walkDrop_length {u v : V} (p : G.Walk u v) (k : ℕ) :
    (walkDrop p k).length = p.length - k := by
  induction p generalizing k with
  | nil => simp [walkDrop]
  | cons h q ih =>
    cases k with
    | zero =>
      change (SimpleGraph.Walk.cons h q).length = (SimpleGraph.Walk.cons h q).length - 0
      omega
    | succ k =>
      change (walkDrop q k).length = (q.length + 1) - (k + 1)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih k

theorem walkDrop_getVert {u v : V} (p : G.Walk u v) (k r : ℕ) :
    (walkDrop p k).getVert r = p.getVert (k + r) := by
  induction p generalizing k with
  | nil => simp [walkDrop]
  | cons h q ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add]
      rfl
    | succ k =>
      rw [Nat.succ_add]
      exact ih k

theorem mem_support_walkTake {u v : V} (p : G.Walk u v) (k : ℕ) (hk : k ≤ p.length)
    {x : V} (hx : x ∈ (walkTake p k).support) :
    ∃ i, i ≤ k ∧ x = p.getVert i := by
  induction p generalizing k with
  | nil =>
    change x ∈ (SimpleGraph.Walk.nil : G.Walk _ _).support at hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact ⟨0, Nat.zero_le _, hx⟩
  | cons h q ih =>
    cases k with
    | zero =>
      change x ∈ (SimpleGraph.Walk.nil : G.Walk _ _).support at hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact ⟨0, le_rfl, hx⟩
    | succ k =>
      change x ∈ (SimpleGraph.Walk.cons h (walkTake q k)).support at hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := ih k (by simpa using hk) hx
        exact ⟨i + 1, Nat.succ_le_succ hi, rfl⟩

theorem mem_support_walkDrop {u v : V} (p : G.Walk u v) (k : ℕ) (hk : k ≤ p.length)
    {x : V} (hx : x ∈ (walkDrop p k).support) :
    ∃ i, k ≤ i ∧ i ≤ p.length ∧ x = p.getVert i := by
  induction p generalizing k with
  | nil =>
    change x ∈ (SimpleGraph.Walk.nil : G.Walk _ _).support at hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    simp at hk
    subst hk
    exact ⟨0, le_rfl, le_rfl, hx⟩
  | cons h q ih =>
    cases k with
    | zero =>
      change x ∈ (SimpleGraph.Walk.cons h q).support at hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨0, le_rfl, Nat.zero_le _, rfl⟩
      · have hq0 : (walkDrop q 0).support = q.support := by cases q <;> rfl
        obtain ⟨i, _, hi, rfl⟩ := ih 0 (Nat.zero_le _) (hq0.symm ▸ hx)
        exact ⟨i + 1, Nat.zero_le _, Nat.succ_le_succ hi, rfl⟩
    | succ k =>
      change x ∈ (walkDrop q k).support at hx
      obtain ⟨i, hki, hi, rfl⟩ := ih k (by simpa using hk) hx
      exact ⟨i + 1, Nat.succ_le_succ hki, Nat.succ_le_succ hi, rfl⟩

theorem isPath_walkTake {u v : V} {p : G.Walk u v} (hp : p.IsPath) (k : ℕ) :
    (walkTake p k).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  have hnd : p.support.Nodup := hp.support_nodup
  rw [← walkTake_append_walkDrop p k, SimpleGraph.Walk.support_append] at hnd
  exact (List.nodup_append.mp hnd).1

theorem isPath_walkDrop {u v : V} {p : G.Walk u v} (hp : p.IsPath) (k : ℕ) :
    (walkDrop p k).IsPath := by
  induction p generalizing k with
  | nil => exact hp
  | cons h q ih =>
    cases k with
    | zero => exact hp
    | succ k => exact ih (SimpleGraph.Walk.cons_isPath_iff h q |>.mp hp).1 k

def walkSeg {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j) :
    G.Walk (p.getVert i) (p.getVert j) :=
  (walkTake (walkDrop p i) (j - i)).copy rfl
    (by rw [walkDrop_getVert, Nat.add_sub_of_le hij])

theorem walkSeg_length {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    (walkSeg p i j hij).length = j - i := by
  simp only [walkSeg, SimpleGraph.Walk.length_copy]
  exact walkTake_length (walkDrop p i) (j - i) (by rw [walkDrop_length]; omega)

theorem isPath_walkSeg {u v : V} {p : G.Walk u v} (hp : p.IsPath) (i j : ℕ) (hij : i ≤ j) :
    (walkSeg p i j hij).IsPath := by
  simpa [walkSeg] using isPath_walkTake (isPath_walkDrop hp i) (j - i)

theorem mem_support_walkSeg {u v : V} (p : G.Walk u v) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length)
    {x : V} (hx : x ∈ (walkSeg p i j hij).support) :
    ∃ r, i ≤ r ∧ r ≤ j ∧ x = p.getVert r := by
  simp only [walkSeg, SimpleGraph.Walk.support_copy] at hx
  obtain ⟨d, hd, rfl⟩ := mem_support_walkTake (walkDrop p i) (j - i)
    (by rw [walkDrop_length]; omega) hx
  rw [walkDrop_getVert]
  exact ⟨i + d, Nat.le_add_right i d, by omega, rfl⟩

theorem getVert_inj {u v : V} {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) : i = j := by
  have hlen : p.support.length = p.length + 1 := p.length_support
  have hi' : i < p.support.length := by omega
  have hj' : j < p.support.length := by omega
  have hget : p.support[i]'hi' = p.support[j]'hj' := by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p hi,
        SimpleGraph.Walk.getVert_eq_support_getElem p hj] at heq
    exact heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp hget

theorem isPath_append_of_disjoint {u w v : V} {q1 : G.Walk u w} {q2 : G.Walk w v}
    (h1 : q1.IsPath) (h2 : q2.IsPath)
    (hdisj : ∀ x ∈ q1.support, x ∈ q2.support → x = w) :
    (q1.append q2).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
  refine ⟨h1.support_nodup, h2.support_nodup.tail, ?_⟩
  intro x hx1 y hy2 hxy
  subst hxy
  have hcons := q2.cons_tail_support
  have hx2 : x ∈ q2.support := by
    rw [← hcons]
    exact List.mem_cons_of_mem w hy2
  have hxw : x = w := hdisj x hx1 hx2
  subst hxw
  have hnd2 := h2.support_nodup
  rw [← hcons, List.nodup_cons] at hnd2
  exact hnd2.1 hy2

def bridge {u o v : V} (h1 : G.Adj u o) (h2 : G.Adj o v) : G.Walk u v :=
  .cons h1 (.cons h2 .nil)

theorem bridge_length {u o v : V} (h1 : G.Adj u o) (h2 : G.Adj o v) :
    (bridge h1 h2).length = 2 := rfl

theorem bridge_support {u o v : V} (h1 : G.Adj u o) (h2 : G.Adj o v) :
    (bridge h1 h2).support = [u, o, v] := rfl

theorem isPath_bridge {u o v : V} (h1 : G.Adj u o) (h2 : G.Adj o v) (huv : u ≠ v) :
    (bridge h1 h2).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, bridge_support]
  have huo : u ≠ o := G.ne_of_adj h1
  have hov : o ≠ v := G.ne_of_adj h2
  simp [huo, huv, hov]

theorem b_step_lt {k : ℕ} {a b : ℕ → ℕ}
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hba : ∀ i, i + 2 < k → b i < a (i + 2))
    (hblast : b (k - 2) < b (k - 1))
    {i : ℕ} (hi : i + 1 < k) : b i < b (i + 1) := by
  by_cases h2 : i + 2 < k
  · exact lt_of_lt_of_le (hba i h2) (hab (i + 1) h2)
  · have hi1 : i = k - 2 := by omega
    have hi2 : i + 1 = k - 1 := by omega
    rw [hi2, hi1]
    exact hblast

theorem b_strictMono {k : ℕ} {a b : ℕ → ℕ}
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hba : ∀ i, i + 2 < k → b i < a (i + 2))
    (hblast : b (k - 2) < b (k - 1))
    {i j : ℕ} (hij : i < j) (hj : j < k) : b i < b j := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases him : i = m
    · subst him
      exact b_step_lt hab hba hblast hj
    · exact lt_trans (ih (by omega) (by omega)) (b_step_lt hab hba hblast hj)

theorem b_le_last {k : ℕ} {a b : ℕ → ℕ}
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hba : ∀ i, i + 2 < k → b i < a (i + 2))
    (hblast : b (k - 2) < b (k - 1))
    {i : ℕ} (hi : i < k) : b i ≤ b (k - 1) := by
  by_cases heq : i = k - 1
  · subst heq; exact le_rfl
  · exact le_of_lt (b_strictMono hab hba hblast (by omega) (by omega))

theorem a_lt_b {k : ℕ} {a b : ℕ → ℕ}
    (hk : 2 ≤ k) (ha01 : a 0 < a 1)
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hba : ∀ i, i + 2 < k → b i < a (i + 2))
    (hblast : b (k - 2) < b (k - 1))
    {i : ℕ} (hi : i < k) : a i < b i := by
  cases i with
  | zero => exact lt_of_lt_of_le ha01 (hab 0 (by omega))
  | succ m =>
    have h1 : a (m + 1) ≤ b m := hab m hi
    have h2 : b m < b (m + 1) := b_step_lt hab hba hblast hi
    exact lt_of_le_of_lt h1 h2

theorem b_lt_a_of_lt {k : ℕ} {a b : ℕ → ℕ}
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hba : ∀ i, i + 2 < k → b i < a (i + 2))
    (hblast : b (k - 2) < b (k - 1))
    {i j : ℕ} (hij : i < j) (hj : j + 1 < k) : b i < a (j + 1) := by
  by_cases h : i + 1 = j
  · subst h
    exact hba i hj
  · have h1 : b i < b (j - 1) := b_strictMono hab hba hblast (by omega) (by omega)
    have h2 : b (j - 1) < a ((j - 1) + 2) := hba (j - 1) (by omega)
    have h3 : (j - 1) + 2 = j + 1 := by omega
    rw [h3] at h2
    exact lt_trans h1 h2

theorem a0_lt_a_succ {k : ℕ} {a b : ℕ → ℕ}
    (hk : 2 ≤ k) (ha01 : a 0 < a 1)
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hba : ∀ i, i + 2 < k → b i < a (i + 2))
    (hblast : b (k - 2) < b (k - 1))
    {j : ℕ} (hj : j + 1 < k) : a 0 < a (j + 1) := by
  cases j with
  | zero => exact ha01
  | succ m =>
    have h1 : a 0 < b 0 := a_lt_b hk ha01 hab hba hblast (by omega)
    have h2 : b 0 < a (m + 2) := b_lt_a_of_lt hab hba hblast (by omega) hj
    exact lt_trans h1 h2

theorem telescope_sum {k : ℕ} {a b : ℕ → ℕ}
    (hk : 2 ≤ k) (ha01 : a 0 < a 1)
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hba : ∀ i, i + 2 < k → b i < a (i + 2)) :
    ∀ m, 1 ≤ m → m ≤ k - 1 →
      a 0 + (∑ j ∈ Finset.range m, (b j - a (j + 1))) +
        ((a 1 - a 0) + (∑ i ∈ Finset.range (m - 1), (a (i + 2) - b i))) = b (m - 1) := by
  intro m hm hmk
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, Finset.range_zero,
        Finset.sum_empty, Nat.add_zero]
      have h1 : a 1 ≤ b 0 := hab 0 (by omega)
      omega
    | succ r =>
      have ih' := ih (by omega) (by omega)
      rw [Finset.sum_range_succ (f := fun j => b j - a (j + 1)) (r + 1)]
      have hsub : r + 1 + 1 - 1 = r + 1 := by omega
      have hsub' : r + 1 - 1 = r := by omega
      rw [hsub, Finset.sum_range_succ (f := fun i => a (i + 2) - b i) r]
      rw [hsub'] at ih'
      have h1 : b r < a (r + 2) := hba r (by omega)
      have h2 : a (r + 2) ≤ b (r + 1) := hab (r + 1) (by omega)
      have haeq : a (r + 1 + 1) = a (r + 2) := rfl
      rw [haeq]
      omega

def zzWalk {s t : V} (P : G.Walk s t) {k : ℕ} {a b : ℕ → ℕ} {o : ℕ → V}
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hadj : ∀ i, i < k → G.Adj (P.getVert (a i)) (o i) ∧ G.Adj (o i) (P.getVert (b i))) :
    ∀ (m : ℕ), m < k → G.Walk (P.getVert (a 0)) (P.getVert (a m))
  | 0, _ => .nil
  | m + 1, hm =>
    ((zzWalk P hab hadj m (by omega)).append
      (bridge (hadj m (by omega)).1 (hadj m (by omega)).2)).append
      (walkSeg P (a (m + 1)) (b m) (hab m hm)).reverse

theorem zzWalk_length {s t : V} (P : G.Walk s t) {k : ℕ} {a b : ℕ → ℕ} {o : ℕ → V}
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hba : ∀ i, i + 2 < k → b i < a (i + 2))
    (hblast : b (k - 2) < b (k - 1))
    (hbL : b (k - 1) ≤ P.length)
    (hadj : ∀ i, i < k → G.Adj (P.getVert (a i)) (o i) ∧ G.Adj (o i) (P.getVert (b i)))
    (m : ℕ) (hm : m < k) :
    (zzWalk P hab hadj m hm).length = 2 * m + ∑ j ∈ Finset.range m, (b j - a (j + 1)) := by
  induction m with
  | zero => simp [zzWalk]
  | succ m ih =>
    simp only [zzWalk, SimpleGraph.Walk.length_append, bridge_length,
      SimpleGraph.Walk.length_reverse]
    rw [ih (by omega), walkSeg_length P (a (m + 1)) (b m) (hab m hm)
      (le_trans (b_le_last hab hba hblast (by omega)) hbL),
      Finset.sum_range_succ]
    omega

theorem zzWalk_support {s t : V} (P : G.Walk s t) {k : ℕ} {a b : ℕ → ℕ} {o : ℕ → V}
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hba : ∀ i, i + 2 < k → b i < a (i + 2))
    (hblast : b (k - 2) < b (k - 1))
    (hbL : b (k - 1) ≤ P.length)
    (hadj : ∀ i, i < k → G.Adj (P.getVert (a i)) (o i) ∧ G.Adj (o i) (P.getVert (b i)))
    (m : ℕ) (hm : m < k) {x : V} (hx : x ∈ (zzWalk P hab hadj m hm).support) :
    x = P.getVert (a 0) ∨
      (∃ j, j < m ∧ x = o j) ∨
      (∃ j, j < m ∧ ∃ r, a (j + 1) ≤ r ∧ r ≤ b j ∧ x = P.getVert r) := by
  induction m with
  | zero =>
    simp [zzWalk] at hx
    exact Or.inl hx
  | succ m ih =>
    simp only [zzWalk, SimpleGraph.Walk.mem_support_append_iff] at hx
    rcases hx with (hx | hx) | hx
    · rcases ih (by omega) hx with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, r, hr1, hr2, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨j, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, r, hr1, hr2, rfl⟩)
    · simp only [bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · cases m with
        | zero => exact Or.inl rfl
        | succ r =>
          exact Or.inr (Or.inr ⟨r, by omega, a (r + 1), le_rfl, hab r (by omega), rfl⟩)
      · exact Or.inr (Or.inl ⟨m, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨m, by omega, b m, hab m hm, le_rfl, rfl⟩)
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
      obtain ⟨r, hr1, hr2, rfl⟩ := mem_support_walkSeg P (a (m + 1)) (b m) (hab m hm)
        (le_trans (b_le_last hab hba hblast (by omega)) hbL) hx
      exact Or.inr (Or.inr ⟨m, by omega, r, hr1, hr2, rfl⟩)

theorem zzWalk_isPath {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    {k : ℕ} {a b : ℕ → ℕ} {o : ℕ → V}
    (hk : 2 ≤ k) (ha01 : a 0 < a 1)
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hba : ∀ i, i + 2 < k → b i < a (i + 2))
    (hblast : b (k - 2) < b (k - 1))
    (hbL : b (k - 1) ≤ P.length)
    (hoP : ∀ i, i < k → o i ∉ P.support)
    (hoInj : ∀ i j, i < k → j < k → o i = o j → i = j)
    (hadj : ∀ i, i < k → G.Adj (P.getVert (a i)) (o i) ∧ G.Adj (o i) (P.getVert (b i)))
    (m : ℕ) (hm : m < k) :
    (zzWalk P hab hadj m hm).IsPath := by
  have hbLe : ∀ i, i < k → b i ≤ P.length := fun i hi =>
    le_trans (b_le_last hab hba hblast hi) hbL
  have haLe : ∀ i, i < k → a i ≤ P.length := fun i hi =>
    le_of_lt (lt_of_lt_of_le (a_lt_b hk ha01 hab hba hblast hi) (hbLe i hi))
  have hneO : ∀ i r, i < k → r ≤ P.length → P.getVert r ≠ o i := fun i r hi _ heq =>
    hoP i hi (heq ▸ P.getVert_mem_support r)
  induction m with
  | zero => exact SimpleGraph.Walk.IsPath.nil
  | succ m ih =>
    have hih := ih (by omega)
    have hpb : (bridge (hadj m (by omega)).1 (hadj m (by omega)).2).IsPath := by
      apply isPath_bridge
      intro heq
      have h1 := getVert_inj hP (haLe m (by omega)) (hbLe m (by omega)) heq
      have h2 := a_lt_b hk ha01 hab hba hblast (i := m) (by omega)
      omega
    have hstep1 : ((zzWalk P hab hadj m (by omega)).append
        (bridge (hadj m (by omega)).1 (hadj m (by omega)).2)).IsPath := by
      apply isPath_append_of_disjoint hih hpb
      intro x hx1 hx2
      simp only [bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with rfl | rfl | rfl
      · rfl
      · rcases zzWalk_support P hab hba hblast hbL hadj m (by omega) hx1 with
          heq | ⟨j, hj, heq⟩ | ⟨j, hj, r, _, hr2, heq⟩
        · exact False.elim (hneO m (a 0) (by omega) (haLe 0 (by omega)) heq.symm)
        · have := hoInj m j (by omega) (by omega) heq; omega
        · exact False.elim (hneO m r (by omega) (le_trans hr2 (hbLe j (by omega))) heq.symm)
      · rcases zzWalk_support P hab hba hblast hbL hadj m (by omega) hx1 with
          heq | ⟨j, hj, heq⟩ | ⟨j, hj, r, _, hr2, heq⟩
        · have hidx := getVert_inj hP (hbLe m (by omega)) (haLe 0 (by omega)) heq
          have h0 := a_lt_b hk ha01 hab hba hblast (i := 0) (by omega)
          have hbm : b 0 ≤ b m := by
            cases m with
            | zero => exact le_rfl
            | succ r => exact le_of_lt (b_strictMono hab hba hblast (by omega) (by omega))
          omega
        · exact False.elim (hneO j (b m) (by omega) (hbLe m (by omega)) heq)
        · have hidx := getVert_inj hP (hbLe m (by omega)) (le_trans hr2 (hbLe j (by omega))) heq
          have hbj := b_strictMono hab hba hblast hj (by omega)
          omega
    have hseg : (walkSeg P (a (m + 1)) (b m) (hab m hm)).reverse.IsPath :=
      (isPath_walkSeg hP (a (m + 1)) (b m) (hab m hm)).reverse
    apply isPath_append_of_disjoint hstep1 hseg
    intro x hx1 hx2
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2
    obtain ⟨r, hr1, hr2, rfl⟩ := mem_support_walkSeg P (a (m + 1)) (b m) (hab m hm)
      (hbLe m (by omega)) hx2
    have hrL : r ≤ P.length := le_trans hr2 (hbLe m (by omega))
    rw [SimpleGraph.Walk.mem_support_append_iff] at hx1
    rcases hx1 with hx1 | hx1
    · rcases zzWalk_support P hab hba hblast hbL hadj m (by omega) hx1 with
        heq | ⟨j, hj, heq⟩ | ⟨j, hj, r', hr'1, hr'2, heq⟩
      · have hidx := getVert_inj hP hrL (haLe 0 (by omega)) heq
        have hlt := a0_lt_a_succ hk ha01 hab hba hblast hm
        omega
      · exact False.elim (hneO j r (by omega) hrL heq)
      · have hidx := getVert_inj hP hrL (le_trans hr'2 (hbLe j (by omega))) heq
        have hlt := b_lt_a_of_lt hab hba hblast hj hm
        omega
    · simp only [bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with heq | heq | heq
      · have hidx := getVert_inj hP hrL (haLe m (by omega)) heq
        cases m with
        | zero =>
          simp only [Nat.zero_add] at hr1
          omega
        | succ q =>
          have h1 : a (q + 1) ≤ b q := hab q (by omega)
          have h2 : b q < a (q + 2) := hba q hm
          have heq' : a (q + 1 + 1) = a (q + 2) := rfl
          rw [heq'] at hr1
          omega
      · exact False.elim (hneO m r (by omega) hrL heq)
      · exact heq

theorem zigzag_reroute {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    {k : ℕ} {a b : ℕ → ℕ} {o : ℕ → V}
    (hk : 2 ≤ k) (ha01 : a 0 < a 1)
    (hab : ∀ i, i + 1 < k → a (i + 1) ≤ b i)
    (hba : ∀ i, i + 2 < k → b i < a (i + 2))
    (hblast : b (k - 2) < b (k - 1))
    (hbL : b (k - 1) ≤ P.length)
    (hgap : (a 1 - a 0) + (∑ i ∈ Finset.range (k - 2), (a (i + 2) - b i)) +
      (b (k - 1) - b (k - 2)) < 2 * k)
    (hoP : ∀ i, i < k → o i ∉ P.support)
    (hoInj : ∀ i j, i < k → j < k → o i = o j → i = j)
    (hadj : ∀ i, i < k → G.Adj (P.getVert (a i)) (o i) ∧ G.Adj (o i) (P.getVert (b i))) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  have hbLe : ∀ i, i < k → b i ≤ P.length := fun i hi =>
    le_trans (b_le_last hab hba hblast hi) hbL
  have haLe : ∀ i, i < k → a i ≤ P.length := fun i hi =>
    le_of_lt (lt_of_lt_of_le (a_lt_b hk ha01 hab hba hblast hi) (hbLe i hi))
  have hneO : ∀ i r, i < k → r ≤ P.length → P.getVert r ≠ o i := fun i r hi _ heq =>
    hoP i hi (heq ▸ P.getVert_mem_support r)
  let qPre := walkTake P (a 0)
  let qMid := zzWalk P hab hadj (k - 1) (by omega)
  let qLastB := bridge (hadj (k - 1) (by omega)).1 (hadj (k - 1) (by omega)).2
  let qSuf := walkDrop P (b (k - 1))
  have hPreP : qPre.IsPath := isPath_walkTake hP (a 0)
  have hMidP : qMid.IsPath :=
    zzWalk_isPath P hP hk ha01 hab hba hblast hbL hoP hoInj hadj (k - 1) (by omega)
  have hLastBP : qLastB.IsPath := by
    apply isPath_bridge
    intro heq
    have h1 := getVert_inj hP (haLe (k - 1) (by omega)) (hbLe (k - 1) (by omega)) heq
    have h2 := a_lt_b hk ha01 hab hba hblast (i := k - 1) (by omega)
    omega
  have hSufP : qSuf.IsPath := isPath_walkDrop hP (b (k - 1))
  have h_bs : (qLastB.append qSuf).IsPath := by
    apply isPath_append_of_disjoint hLastBP hSufP
    intro x hx1 hx2
    obtain ⟨r, hr1, hr2, rfl⟩ := mem_support_walkDrop P (b (k - 1)) hbL hx2
    simp only [qLastB, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx1
    rcases hx1 with heq | heq | heq
    · have h1 := getVert_inj hP hr2 (haLe (k - 1) (by omega)) heq
      have h2 := a_lt_b hk ha01 hab hba hblast (i := k - 1) (by omega)
      omega
    · exact False.elim (hneO (k - 1) r (by omega) hr2 heq)
    · exact heq
  have h_mbs : (qMid.append (qLastB.append qSuf)).IsPath := by
    apply isPath_append_of_disjoint hMidP h_bs
    intro x hx1 hx2
    rw [SimpleGraph.Walk.mem_support_append_iff] at hx2
    rcases hx2 with hx2 | hx2
    · simp only [qLastB, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with rfl | rfl | rfl
      · rfl
      · rcases zzWalk_support P hab hba hblast hbL hadj (k - 1) (by omega) hx1 with
          heq | ⟨j, hj, heq⟩ | ⟨j, hj, r, _, hr2, heq⟩
        · exact False.elim (hneO (k - 1) (a 0) (by omega) (haLe 0 (by omega)) heq.symm)
        · have := hoInj (k - 1) j (by omega) (by omega) heq; omega
        · exact False.elim (hneO (k - 1) r (by omega) (le_trans hr2 (hbLe j (by omega))) heq.symm)
      · rcases zzWalk_support P hab hba hblast hbL hadj (k - 1) (by omega) hx1 with
          heq | ⟨j, hj, heq⟩ | ⟨j, hj, r, _, hr2, heq⟩
        · have h1 := getVert_inj hP hbL (haLe 0 (by omega)) heq
          have h2 := a_lt_b hk ha01 hab hba hblast (i := 0) (by omega)
          have h3 := b_strictMono hab hba hblast (i := 0) (j := k - 1) (by omega) (by omega)
          omega
        · exact False.elim (hneO j (b (k - 1)) (by omega) hbL heq)
        · have h1 := getVert_inj hP hbL (le_trans hr2 (hbLe j (by omega))) heq
          have h2 := b_strictMono hab hba hblast (i := j) (j := k - 1) (by omega) (by omega)
          omega
    · obtain ⟨r, hr1, hr2, rfl⟩ := mem_support_walkDrop P (b (k - 1)) hbL hx2
      rcases zzWalk_support P hab hba hblast hbL hadj (k - 1) (by omega) hx1 with
        heq | ⟨j, hj, heq⟩ | ⟨j, hj, r', _, hr'2, heq⟩
      · have h1 := getVert_inj hP hr2 (haLe 0 (by omega)) heq
        have h2 := a_lt_b hk ha01 hab hba hblast (i := 0) (by omega)
        have h3 := b_strictMono hab hba hblast (i := 0) (j := k - 1) (by omega) (by omega)
        omega
      · exact False.elim (hneO j r (by omega) hr2 heq)
      · have h1 := getVert_inj hP hr2 (le_trans hr'2 (hbLe j (by omega))) heq
        have h2 := b_strictMono hab hba hblast (i := j) (j := k - 1) (by omega) (by omega)
        omega
  have hQ : (qPre.append (qMid.append (qLastB.append qSuf))).IsPath := by
    apply isPath_append_of_disjoint hPreP h_mbs
    intro x hx1 hx2
    obtain ⟨r, hr1, rfl⟩ := mem_support_walkTake P (a 0) (haLe 0 (by omega)) hx1
    have hrL : r ≤ P.length := le_trans hr1 (haLe 0 (by omega))
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hx2
    rcases hx2 with hx2 | hx2 | hx2
    · rcases zzWalk_support P hab hba hblast hbL hadj (k - 1) (by omega) hx2 with
        heq | ⟨j, hj, heq⟩ | ⟨j, hj, r', hr'1, hr'2, heq⟩
      · exact heq
      · exact False.elim (hneO j r (by omega) hrL heq)
      · have h1 := getVert_inj hP hrL (le_trans hr'2 (hbLe j (by omega))) heq
        have h2 := a0_lt_a_succ hk ha01 hab hba hblast (j := j) (by omega)
        omega
    · simp only [qLastB, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with heq | heq | heq
      · have h1 := getVert_inj hP hrL (haLe (k - 1) (by omega)) heq
        have h2 := a0_lt_a_succ hk ha01 hab hba hblast (j := k - 2) (by omega)
        have hidx : k - 2 + 1 = k - 1 := by omega
        rw [hidx] at h2
        omega
      · exact False.elim (hneO (k - 1) r (by omega) hrL heq)
      · have h1 := getVert_inj hP hrL hbL heq
        have h2 := a_lt_b hk ha01 hab hba hblast (i := 0) (by omega)
        have h3 := b_strictMono hab hba hblast (i := 0) (j := k - 1) (by omega) (by omega)
        omega
    · obtain ⟨r', hr'1, hr'2, heq⟩ := mem_support_walkDrop P (b (k - 1)) hbL hx2
      have h1 := getVert_inj hP hrL hr'2 heq
      have h2 := a_lt_b hk ha01 hab hba hblast (i := 0) (by omega)
      have h3 := b_strictMono hab hba hblast (i := 0) (j := k - 1) (by omega) (by omega)
      omega
  refine ⟨qPre.append (qMid.append (qLastB.append qSuf)), hQ, ?_⟩
  simp only [SimpleGraph.Walk.length_append, qPre, qMid, qLastB, qSuf,
    walkTake_length P (a 0) (haLe 0 (by omega)),
    zzWalk_length P hab hba hblast hbL hadj (k - 1) (by omega),
    bridge_length, walkDrop_length]
  have htel := telescope_sum hk ha01 hab hba (k - 1) (by omega) le_rfl
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub] at htel
  omega

end OMA.P_mo_251558_R1_H2_R2_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_251558_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro V _ _ G _ s t P
  dsimp only
  intro _ _ hP _ hzz
  rcases hzz with ⟨k, a, b, o, hk, ha01, hab, hba, hblast, hbL, hgap, hoP, hoInj, hadj⟩
  exact OMA.P_mo_251558_R1_H2_R2_H3_R1_H2_R1_H1.zigzag_reroute
    P hP hk ha01 hab hba hblast hbL hgap hoP (fun i j hi hj => hoInj i hi j hj) hadj
