import OMAReductions.R_mo_251558_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Step mo-251558.R1.H2.R2.H3.R1.H2.R1.H2: bipartite detour reroutes
-- Credit: @bigdegenenergy

namespace OMA.P_mo_251558_R1_H2_R2_H3_R1_H2_R1_H2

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

def detPrefix {s t : V} (P : G.Walk s t) {u r : ℕ} {c : ℕ → ℕ} {od : ℕ → V}
    (h0 : G.Adj (P.getVert u) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1))) :
    ∀ (m : ℕ), m ≤ r → G.Walk (P.getVert u) (od m)
  | 0, _ => .cons h0 .nil
  | m + 1, hm =>
    (detPrefix P h0 hstep m (by omega)).append
      (bridge (hstep m (by omega)).1 (hstep m (by omega)).2)

theorem detPrefix_length {s t : V} (P : G.Walk s t) {u r : ℕ} {c : ℕ → ℕ} {od : ℕ → V}
    (h0 : G.Adj (P.getVert u) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1)))
    (m : ℕ) (hm : m ≤ r) :
    (detPrefix P h0 hstep m hm).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [detPrefix, SimpleGraph.Walk.length_append, bridge_length, ih (by omega)]
    omega

theorem detPrefix_support {s t : V} (P : G.Walk s t) {u r : ℕ} {c : ℕ → ℕ} {od : ℕ → V}
    (h0 : G.Adj (P.getVert u) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1)))
    (m : ℕ) (hm : m ≤ r) {x : V} (hx : x ∈ (detPrefix P h0 hstep m hm).support) :
    x = P.getVert u ∨ (∃ j ≤ m, x = od j) ∨ (∃ j < m, x = P.getVert (c j)) := by
  induction m with
  | zero =>
    simp only [detPrefix, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨0, le_rfl, rfl⟩)
  | succ m ih =>
    simp only [detPrefix, SimpleGraph.Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx
    · rcases ih (by omega) hx with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨j, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)
    · simp only [bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨m, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨m, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨m + 1, le_rfl, rfl⟩)

theorem detPrefix_isPath {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    {u r : ℕ} {c : ℕ → ℕ} {od : ℕ → V}
    (huL : u ≤ P.length)
    (hcL : ∀ j < r, c j ≤ P.length)
    (hcu : ∀ j < r, c j ≠ u)
    (hcInj : ∀ i < r, ∀ j < r, c i = c j → i = j)
    (hodP : ∀ j ≤ r, od j ∉ P.support)
    (hodInj : ∀ i ≤ r, ∀ j ≤ r, od i = od j → i = j)
    (h0 : G.Adj (P.getVert u) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1)))
    (m : ℕ) (hm : m ≤ r) :
    (detPrefix P h0 hstep m hm).IsPath := by
  have hneO : ∀ j i, j ≤ r → i ≤ P.length → P.getVert i ≠ od j := fun j i hj _ heq =>
    hodP j hj (heq ▸ P.getVert_mem_support i)
  induction m with
  | zero =>
    rw [detPrefix, SimpleGraph.Walk.isPath_def]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true]
    exact G.ne_of_adj h0
  | succ m ih =>
    have hpb : (bridge (hstep m (by omega)).1 (hstep m (by omega)).2).IsPath :=
      isPath_bridge _ _ (fun heq => by
        have := hodInj m (by omega) (m + 1) hm heq; omega)
    apply isPath_append_of_disjoint (ih (by omega)) hpb
    intro x hx1 hx2
    simp only [bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx2
    rcases hx2 with rfl | rfl | rfl
    · rfl
    · rcases detPrefix_support P h0 hstep m (by omega) hx1 with
        heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
      · have h1 := getVert_inj hP (hcL m (by omega)) huL heq
        exact False.elim (hcu m (by omega) h1)
      · exact False.elim (hneO j (c m) (by omega) (hcL m (by omega)) heq)
      · have h1 := getVert_inj hP (hcL m (by omega)) (hcL j (by omega)) heq
        have h2 := hcInj m (by omega) j (by omega) h1
        omega
    · rcases detPrefix_support P h0 hstep m (by omega) hx1 with
        heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
      · exact False.elim (hneO (m + 1) u hm huL heq.symm)
      · have := hodInj (m + 1) hm j (by omega) heq; omega
      · exact False.elim (hneO (m + 1) (c j) hm (hcL j (by omega)) heq.symm)

def detWalk {s t : V} (P : G.Walk s t) {u v r : ℕ} {c : ℕ → ℕ} {od : ℕ → V}
    (h0 : G.Adj (P.getVert u) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1)))
    (hlast : G.Adj (od r) (P.getVert v)) :
    G.Walk (P.getVert u) (P.getVert v) :=
  (detPrefix P h0 hstep r le_rfl).append (.cons hlast .nil)

theorem detWalk_length {s t : V} (P : G.Walk s t) {u v r : ℕ} {c : ℕ → ℕ} {od : ℕ → V}
    (h0 : G.Adj (P.getVert u) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1)))
    (hlast : G.Adj (od r) (P.getVert v)) :
    (detWalk P h0 hstep hlast).length = 2 * r + 2 := by
  simp only [detWalk, SimpleGraph.Walk.length_append, detPrefix_length,
    SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]

theorem detWalk_support {s t : V} (P : G.Walk s t) {u v r : ℕ} {c : ℕ → ℕ} {od : ℕ → V}
    (h0 : G.Adj (P.getVert u) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1)))
    (hlast : G.Adj (od r) (P.getVert v))
    {x : V} (hx : x ∈ (detWalk P h0 hstep hlast).support) :
    x = P.getVert u ∨ x = P.getVert v ∨ (∃ j ≤ r, x = od j) ∨ (∃ j < r, x = P.getVert (c j)) := by
  simp only [detWalk, SimpleGraph.Walk.mem_support_append_iff] at hx
  rcases hx with hx | hx
  · rcases detPrefix_support P h0 hstep r le_rfl hx with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨r, le_rfl, rfl⟩))
    · exact Or.inr (Or.inl rfl)

theorem detWalk_isPath {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    {u v r : ℕ} {c : ℕ → ℕ} {od : ℕ → V}
    (huL : u ≤ P.length) (hvL : v ≤ P.length) (huv : u ≠ v)
    (hcL : ∀ j < r, c j ≤ P.length)
    (hcu : ∀ j < r, c j ≠ u) (hcv : ∀ j < r, c j ≠ v)
    (hcInj : ∀ i < r, ∀ j < r, c i = c j → i = j)
    (hodP : ∀ j ≤ r, od j ∉ P.support)
    (hodInj : ∀ i ≤ r, ∀ j ≤ r, od i = od j → i = j)
    (h0 : G.Adj (P.getVert u) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1)))
    (hlast : G.Adj (od r) (P.getVert v)) :
    (detWalk P h0 hstep hlast).IsPath := by
  have hneO : ∀ j i, j ≤ r → i ≤ P.length → P.getVert i ≠ od j := fun j i hj _ heq =>
    hodP j hj (heq ▸ P.getVert_mem_support i)
  have hp1 : (detPrefix P h0 hstep r le_rfl).IsPath :=
    detPrefix_isPath P hP huL hcL hcu hcInj hodP hodInj h0 hstep r le_rfl
  have hp2 : (SimpleGraph.Walk.cons hlast .nil).IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true]
    exact G.ne_of_adj hlast
  apply isPath_append_of_disjoint hp1 hp2
  intro x hx1 hx2
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hx2
  rcases hx2 with rfl | rfl
  · rfl
  · rcases detPrefix_support P h0 hstep r le_rfl hx1 with
      heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
    · exact False.elim (huv (getVert_inj hP huL hvL heq.symm))
    · exact False.elim (hneO j v hj hvL heq)
    · exact False.elim (hcv j hj (getVert_inj hP (hcL j hj) hvL heq.symm))

theorem case_single {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    {a b r : ℕ} {c : ℕ → ℕ} {od : ℕ → V}
    (hab : a < b) (hbL : b ≤ P.length) (hlen : b - a < 2 * r + 2)
    (hc : ∀ j < r, a < c j ∧ c j < b)
    (hcInj : ∀ i < r, ∀ j < r, c i = c j → i = j)
    (hodP : ∀ j ≤ r, od j ∉ P.support)
    (hodInj : ∀ i ≤ r, ∀ j ≤ r, od i = od j → i = j)
    (h0 : G.Adj (P.getVert a) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1)))
    (hlast : G.Adj (od r) (P.getVert b)) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  have haL : a ≤ P.length := by omega
  have hcL : ∀ j < r, c j ≤ P.length := fun j hj => by have := hc j hj; omega
  have hneO : ∀ j i, j ≤ r → i ≤ P.length → P.getVert i ≠ od j := fun j i hj _ heq =>
    hodP j hj (heq ▸ P.getVert_mem_support i)
  let q1 := walkTake P a
  let q2 := detWalk P h0 hstep hlast
  let q3 := walkDrop P b
  have hp1 : q1.IsPath := isPath_walkTake hP a
  have hp2 : q2.IsPath := detWalk_isPath P hP haL hbL (by omega) hcL
    (fun j hj => by have := hc j hj; omega) (fun j hj => by have := hc j hj; omega)
    hcInj hodP hodInj h0 hstep hlast
  have hp3 : q3.IsPath := isPath_walkDrop hP b
  have hp23 : (q2.append q3).IsPath := by
    apply isPath_append_of_disjoint hp2 hp3
    intro x hx1 hx2
    obtain ⟨i, hi1, hi2, rfl⟩ := mem_support_walkDrop P b hbL hx2
    rcases detWalk_support P h0 hstep hlast hx1 with
      heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
    · have := getVert_inj hP hi2 haL heq; omega
    · exact heq
    · exact False.elim (hneO j i hj hi2 heq)
    · have := getVert_inj hP hi2 (hcL j hj) heq; have := hc j hj; omega
  have hp123 : (q1.append (q2.append q3)).IsPath := by
    apply isPath_append_of_disjoint hp1 hp23
    intro x hx1 hx2
    obtain ⟨i, hi1, rfl⟩ := mem_support_walkTake P a haL hx1
    have hiL : i ≤ P.length := by omega
    rw [SimpleGraph.Walk.mem_support_append_iff] at hx2
    rcases hx2 with hx2 | hx2
    · rcases detWalk_support P h0 hstep hlast hx2 with
        heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
      · exact heq
      · have := getVert_inj hP hiL hbL heq; omega
      · exact False.elim (hneO j i hj hiL heq)
      · have := getVert_inj hP hiL (hcL j hj) heq; have := hc j hj; omega
    · obtain ⟨i', hi'1, hi'2, heq⟩ := mem_support_walkDrop P b hbL hx2
      have := getVert_inj hP hiL hi'2 heq; omega
  refine ⟨q1.append (q2.append q3), hp123, ?_⟩
  simp only [SimpleGraph.Walk.length_append, q1, q2, q3,
    walkTake_length P a haL, detWalk_length, walkDrop_length]
  omega

theorem case_parallel_left {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    {a b p q r : ℕ} {o0 : V} {c : ℕ → ℕ} {od : ℕ → V}
    (hab : a < b) (hbL : b ≤ P.length) (hpq : p < q) (hqL : q ≤ P.length) (hbp : b ≤ p)
    (hlen : (b - a) + (q - p) < 2 * r + 4)
    (ho0P : o0 ∉ P.support) (ho0_1 : G.Adj (P.getVert p) o0) (ho0_2 : G.Adj o0 (P.getVert q))
    (hc : ∀ j < r, (a < c j ∧ c j < b) ∨ (p < c j ∧ c j < q))
    (hcInj : ∀ i < r, ∀ j < r, c i = c j → i = j)
    (hodP : ∀ j ≤ r, od j ∉ P.support ∧ od j ≠ o0)
    (hodInj : ∀ i ≤ r, ∀ j ≤ r, od i = od j → i = j)
    (h0 : G.Adj (P.getVert a) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1)))
    (hlast : G.Adj (od r) (P.getVert b)) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  have haL : a ≤ P.length := by omega
  have hpL : p ≤ P.length := by omega
  have hcL : ∀ j < r, c j ≤ P.length := fun j hj => by rcases hc j hj with h | h <;> omega
  have hneO : ∀ j i, j ≤ r → i ≤ P.length → P.getVert i ≠ od j := fun j i hj _ heq =>
    (hodP j hj).1 (heq ▸ P.getVert_mem_support i)
  have hneO0 : ∀ i, i ≤ P.length → P.getVert i ≠ o0 := fun i _ heq =>
    ho0P (heq ▸ P.getVert_mem_support i)
  let q1 := walkTake P a
  let q2 := detWalk P h0 hstep hlast
  let q3 := walkSeg P b p hbp
  let q4 := bridge ho0_1 ho0_2
  let q5 := walkDrop P q
  have hp1 : q1.IsPath := isPath_walkTake hP a
  have hp2 : q2.IsPath := detWalk_isPath P hP haL hbL (by omega) hcL
    (fun j hj => by rcases hc j hj with h | h <;> omega)
    (fun j hj => by rcases hc j hj with h | h <;> omega)
    hcInj (fun j hj => (hodP j hj).1) hodInj h0 hstep hlast
  have hp3 : q3.IsPath := isPath_walkSeg hP b p hbp
  have hp4 : q4.IsPath := isPath_bridge ho0_1 ho0_2 (fun heq => by
    have := getVert_inj hP hpL hqL heq; omega)
  have hp5 : q5.IsPath := isPath_walkDrop hP q
  have hp45 : (q4.append q5).IsPath := by
    apply isPath_append_of_disjoint hp4 hp5
    intro x hx1 hx2
    obtain ⟨i, hi1, hi2, rfl⟩ := mem_support_walkDrop P q hqL hx2
    simp only [q4, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx1
    rcases hx1 with heq | heq | heq
    · have := getVert_inj hP hi2 hpL heq; omega
    · exact False.elim (hneO0 i hi2 heq)
    · exact heq
  have hp345 : (q3.append (q4.append q5)).IsPath := by
    apply isPath_append_of_disjoint hp3 hp45
    intro x hx1 hx2
    obtain ⟨i, hi1, hi2, rfl⟩ := mem_support_walkSeg P b p hbp hpL hx1
    have hiL : i ≤ P.length := by omega
    rw [SimpleGraph.Walk.mem_support_append_iff] at hx2
    rcases hx2 with hx2 | hx2
    · simp only [q4, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with heq | heq | heq
      · exact heq
      · exact False.elim (hneO0 i hiL heq)
      · have := getVert_inj hP hiL hqL heq; omega
    · obtain ⟨i', hi'1, hi'2, heq⟩ := mem_support_walkDrop P q hqL hx2
      have := getVert_inj hP hiL hi'2 heq; omega
  have hp2345 : (q2.append (q3.append (q4.append q5))).IsPath := by
    apply isPath_append_of_disjoint hp2 hp345
    intro x hx1 hx2
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hx2
    rcases hx2 with hx2 | hx2 | hx2
    · obtain ⟨i, hi1, hi2, rfl⟩ := mem_support_walkSeg P b p hbp hpL hx2
      have hiL : i ≤ P.length := by omega
      rcases detWalk_support P h0 hstep hlast hx1 with
        heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
      · have := getVert_inj hP hiL haL heq; omega
      · exact heq
      · exact False.elim (hneO j i hj hiL heq)
      · have := getVert_inj hP hiL (hcL j hj) heq; rcases hc j hj with h | h <;> omega
    · simp only [q4, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with rfl | rfl | rfl
      · rcases detWalk_support P h0 hstep hlast hx1 with
          heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
        · have := getVert_inj hP hpL haL heq; omega
        · exact heq
        · exact False.elim (hneO j p hj hpL heq)
        · have := getVert_inj hP hpL (hcL j hj) heq; rcases hc j hj with h | h <;> omega
      · rcases detWalk_support P h0 hstep hlast hx1 with
          heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
        · exact False.elim (hneO0 a haL heq.symm)
        · exact False.elim (hneO0 b hbL heq.symm)
        · exact False.elim ((hodP j hj).2 heq.symm)
        · exact False.elim (hneO0 (c j) (hcL j hj) heq.symm)
      · rcases detWalk_support P h0 hstep hlast hx1 with
          heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
        · have := getVert_inj hP hqL haL heq; omega
        · have := getVert_inj hP hqL hbL heq; omega
        · exact False.elim (hneO j q hj hqL heq)
        · have := getVert_inj hP hqL (hcL j hj) heq; rcases hc j hj with h | h <;> omega
    · obtain ⟨i, hi1, hi2, rfl⟩ := mem_support_walkDrop P q hqL hx2
      rcases detWalk_support P h0 hstep hlast hx1 with
        heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
      · have := getVert_inj hP hi2 haL heq; omega
      · have := getVert_inj hP hi2 hbL heq; omega
      · exact False.elim (hneO j i hj hi2 heq)
      · have := getVert_inj hP hi2 (hcL j hj) heq; rcases hc j hj with h | h <;> omega
  have hpAll : (q1.append (q2.append (q3.append (q4.append q5)))).IsPath := by
    apply isPath_append_of_disjoint hp1 hp2345
    intro x hx1 hx2
    obtain ⟨i, hi1, rfl⟩ := mem_support_walkTake P a haL hx1
    have hiL : i ≤ P.length := by omega
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff,
        SimpleGraph.Walk.mem_support_append_iff] at hx2
    rcases hx2 with hx2 | hx2 | hx2 | hx2
    · rcases detWalk_support P h0 hstep hlast hx2 with
        heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
      · exact heq
      · have := getVert_inj hP hiL hbL heq; omega
      · exact False.elim (hneO j i hj hiL heq)
      · have := getVert_inj hP hiL (hcL j hj) heq; rcases hc j hj with h | h <;> omega
    · obtain ⟨i', hi'1, hi'2, heq⟩ := mem_support_walkSeg P b p hbp hpL hx2
      have := getVert_inj hP hiL (by omega) heq; omega
    · simp only [q4, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with heq | heq | heq
      · have := getVert_inj hP hiL hpL heq; omega
      · exact False.elim (hneO0 i hiL heq)
      · have := getVert_inj hP hiL hqL heq; omega
    · obtain ⟨i', hi'1, hi'2, heq⟩ := mem_support_walkDrop P q hqL hx2
      have := getVert_inj hP hiL hi'2 heq; omega
  refine ⟨q1.append (q2.append (q3.append (q4.append q5))), hpAll, ?_⟩
  simp only [SimpleGraph.Walk.length_append, q1, q2, q3, q4, q5,
    walkTake_length P a haL, detWalk_length, walkSeg_length P b p hbp hpL,
    bridge_length, walkDrop_length]
  omega

theorem case_parallel_right {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    {a b p q r : ℕ} {o0 : V} {c : ℕ → ℕ} {od : ℕ → V}
    (hab : a < b) (hbL : b ≤ P.length) (hpq : p < q) (hqL : q ≤ P.length) (hqa : q ≤ a)
    (hlen : (b - a) + (q - p) < 2 * r + 4)
    (ho0P : o0 ∉ P.support) (ho0_1 : G.Adj (P.getVert p) o0) (ho0_2 : G.Adj o0 (P.getVert q))
    (hc : ∀ j < r, (a < c j ∧ c j < b) ∨ (p < c j ∧ c j < q))
    (hcInj : ∀ i < r, ∀ j < r, c i = c j → i = j)
    (hodP : ∀ j ≤ r, od j ∉ P.support ∧ od j ≠ o0)
    (hodInj : ∀ i ≤ r, ∀ j ≤ r, od i = od j → i = j)
    (h0 : G.Adj (P.getVert a) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1)))
    (hlast : G.Adj (od r) (P.getVert b)) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  have haL : a ≤ P.length := by omega
  have hpL : p ≤ P.length := by omega
  have hcL : ∀ j < r, c j ≤ P.length := fun j hj => by rcases hc j hj with h | h <;> omega
  have hneO : ∀ j i, j ≤ r → i ≤ P.length → P.getVert i ≠ od j := fun j i hj _ heq =>
    (hodP j hj).1 (heq ▸ P.getVert_mem_support i)
  have hneO0 : ∀ i, i ≤ P.length → P.getVert i ≠ o0 := fun i _ heq =>
    ho0P (heq ▸ P.getVert_mem_support i)
  let q1 := walkTake P p
  let q2 := bridge ho0_1 ho0_2
  let q3 := walkSeg P q a hqa
  let q4 := detWalk P h0 hstep hlast
  let q5 := walkDrop P b
  have hp1 : q1.IsPath := isPath_walkTake hP p
  have hp2 : q2.IsPath := isPath_bridge ho0_1 ho0_2 (fun heq => by
    have := getVert_inj hP hpL hqL heq; omega)
  have hp3 : q3.IsPath := isPath_walkSeg hP q a hqa
  have hp4 : q4.IsPath := detWalk_isPath P hP haL hbL (by omega) hcL
    (fun j hj => by rcases hc j hj with h | h <;> omega)
    (fun j hj => by rcases hc j hj with h | h <;> omega)
    hcInj (fun j hj => (hodP j hj).1) hodInj h0 hstep hlast
  have hp5 : q5.IsPath := isPath_walkDrop hP b
  have hp45 : (q4.append q5).IsPath := by
    apply isPath_append_of_disjoint hp4 hp5
    intro x hx1 hx2
    obtain ⟨i, hi1, hi2, rfl⟩ := mem_support_walkDrop P b hbL hx2
    rcases detWalk_support P h0 hstep hlast hx1 with
      heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
    · have := getVert_inj hP hi2 haL heq; omega
    · exact heq
    · exact False.elim (hneO j i hj hi2 heq)
    · have := getVert_inj hP hi2 (hcL j hj) heq; rcases hc j hj with h | h <;> omega
  have hp345 : (q3.append (q4.append q5)).IsPath := by
    apply isPath_append_of_disjoint hp3 hp45
    intro x hx1 hx2
    obtain ⟨i, hi1, hi2, rfl⟩ := mem_support_walkSeg P q a hqa haL hx1
    have hiL : i ≤ P.length := by omega
    rw [SimpleGraph.Walk.mem_support_append_iff] at hx2
    rcases hx2 with hx2 | hx2
    · rcases detWalk_support P h0 hstep hlast hx2 with
        heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
      · exact heq
      · have := getVert_inj hP hiL hbL heq; omega
      · exact False.elim (hneO j i hj hiL heq)
      · have := getVert_inj hP hiL (hcL j hj) heq; rcases hc j hj with h | h <;> omega
    · obtain ⟨i', hi'1, hi'2, heq⟩ := mem_support_walkDrop P b hbL hx2
      have := getVert_inj hP hiL hi'2 heq; omega
  have hp2345 : (q2.append (q3.append (q4.append q5))).IsPath := by
    apply isPath_append_of_disjoint hp2 hp345
    intro x hx1 hx2
    simp only [q2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx1
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hx2
    rcases hx1 with rfl | rfl | rfl
    · rcases hx2 with hx2 | hx2 | hx2
      · obtain ⟨i, hi1, hi2, heq⟩ := mem_support_walkSeg P q a hqa haL hx2
        have := getVert_inj hP hpL (by omega) heq; omega
      · rcases detWalk_support P h0 hstep hlast hx2 with
          heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
        · have := getVert_inj hP hpL haL heq; omega
        · have := getVert_inj hP hpL hbL heq; omega
        · exact False.elim (hneO j p hj hpL heq)
        · have := getVert_inj hP hpL (hcL j hj) heq; rcases hc j hj with h | h <;> omega
      · obtain ⟨i, hi1, hi2, heq⟩ := mem_support_walkDrop P b hbL hx2
        have := getVert_inj hP hpL hi2 heq; omega
    · rcases hx2 with hx2 | hx2 | hx2
      · obtain ⟨i, hi1, hi2, heq⟩ := mem_support_walkSeg P q a hqa haL hx2
        exact False.elim (hneO0 i (by omega) heq.symm)
      · rcases detWalk_support P h0 hstep hlast hx2 with
          heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
        · exact False.elim (hneO0 a haL heq.symm)
        · exact False.elim (hneO0 b hbL heq.symm)
        · exact False.elim ((hodP j hj).2 heq.symm)
        · exact False.elim (hneO0 (c j) (hcL j hj) heq.symm)
      · obtain ⟨i, hi1, hi2, heq⟩ := mem_support_walkDrop P b hbL hx2
        exact False.elim (hneO0 i hi2 heq.symm)
    · rfl
  have hpAll : (q1.append (q2.append (q3.append (q4.append q5)))).IsPath := by
    apply isPath_append_of_disjoint hp1 hp2345
    intro x hx1 hx2
    obtain ⟨i, hi1, rfl⟩ := mem_support_walkTake P p hpL hx1
    have hiL : i ≤ P.length := by omega
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff,
        SimpleGraph.Walk.mem_support_append_iff] at hx2
    rcases hx2 with hx2 | hx2 | hx2 | hx2
    · simp only [q2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with heq | heq | heq
      · exact heq
      · exact False.elim (hneO0 i hiL heq)
      · have := getVert_inj hP hiL hqL heq; omega
    · obtain ⟨i', hi'1, hi'2, heq⟩ := mem_support_walkSeg P q a hqa haL hx2
      have := getVert_inj hP hiL (by omega) heq; omega
    · rcases detWalk_support P h0 hstep hlast hx2 with
        heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
      · have := getVert_inj hP hiL haL heq; omega
      · have := getVert_inj hP hiL hbL heq; omega
      · exact False.elim (hneO j i hj hiL heq)
      · have := getVert_inj hP hiL (hcL j hj) heq; rcases hc j hj with h | h <;> omega
    · obtain ⟨i', hi'1, hi'2, heq⟩ := mem_support_walkDrop P b hbL hx2
      have := getVert_inj hP hiL hi'2 heq; omega
  refine ⟨q1.append (q2.append (q3.append (q4.append q5))), hpAll, ?_⟩
  simp only [SimpleGraph.Walk.length_append, q1, q2, q3, q4, q5,
    walkTake_length P p hpL, bridge_length, walkSeg_length P q a hqa haL,
    detWalk_length, walkDrop_length]
  omega

theorem case_crossing {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    {a b x z r : ℕ} {o0 : V} {c : ℕ → ℕ} {od : ℕ → V}
    (hab : a < b) (hbx : b ≤ x) (hxz : x < z) (hzL : z ≤ P.length)
    (hlen : (b - a) + (z - x) < 2 * r + 4)
    (ho0P : o0 ∉ P.support) (ho0_1 : G.Adj (P.getVert a) o0) (ho0_2 : G.Adj o0 (P.getVert x))
    (hc : ∀ j < r, (a < c j ∧ c j < b) ∨ (x < c j ∧ c j < z))
    (hcInj : ∀ i < r, ∀ j < r, c i = c j → i = j)
    (hodP : ∀ j ≤ r, od j ∉ P.support ∧ od j ≠ o0)
    (hodInj : ∀ i ≤ r, ∀ j ≤ r, od i = od j → i = j)
    (h0 : G.Adj (P.getVert b) (od 0))
    (hstep : ∀ j < r, G.Adj (od j) (P.getVert (c j)) ∧ G.Adj (P.getVert (c j)) (od (j + 1)))
    (hlast : G.Adj (od r) (P.getVert z)) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  have haL : a ≤ P.length := by omega
  have hbL : b ≤ P.length := by omega
  have hxL : x ≤ P.length := by omega
  have hcL : ∀ j < r, c j ≤ P.length := fun j hj => by rcases hc j hj with h | h <;> omega
  have hneO : ∀ j i, j ≤ r → i ≤ P.length → P.getVert i ≠ od j := fun j i hj _ heq =>
    (hodP j hj).1 (heq ▸ P.getVert_mem_support i)
  have hneO0 : ∀ i, i ≤ P.length → P.getVert i ≠ o0 := fun i _ heq =>
    ho0P (heq ▸ P.getVert_mem_support i)
  let q1 := walkTake P a
  let q2 := bridge ho0_1 ho0_2
  let q3 := (walkSeg P b x hbx).reverse
  let q4 := detWalk P h0 hstep hlast
  let q5 := walkDrop P z
  have hp1 : q1.IsPath := isPath_walkTake hP a
  have hp2 : q2.IsPath := isPath_bridge ho0_1 ho0_2 (fun heq => by
    have := getVert_inj hP haL hxL heq; omega)
  have hp3 : q3.IsPath := (isPath_walkSeg hP b x hbx).reverse
  have hp4 : q4.IsPath := detWalk_isPath P hP hbL hzL (by omega) hcL
    (fun j hj => by rcases hc j hj with h | h <;> omega)
    (fun j hj => by rcases hc j hj with h | h <;> omega)
    hcInj (fun j hj => (hodP j hj).1) hodInj h0 hstep hlast
  have hp5 : q5.IsPath := isPath_walkDrop hP z
  have hq3_mem : ∀ v ∈ q3.support, ∃ i, b ≤ i ∧ i ≤ x ∧ v = P.getVert i := by
    intro v hv
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    exact mem_support_walkSeg P b x hbx hxL hv
  have hp45 : (q4.append q5).IsPath := by
    apply isPath_append_of_disjoint hp4 hp5
    intro v hv1 hv2
    obtain ⟨i, hi1, hi2, rfl⟩ := mem_support_walkDrop P z hzL hv2
    rcases detWalk_support P h0 hstep hlast hv1 with
      heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
    · have := getVert_inj hP hi2 hbL heq; omega
    · exact heq
    · exact False.elim (hneO j i hj hi2 heq)
    · have := getVert_inj hP hi2 (hcL j hj) heq; rcases hc j hj with h | h <;> omega
  have hp345 : (q3.append (q4.append q5)).IsPath := by
    apply isPath_append_of_disjoint hp3 hp45
    intro v hv1 hv2
    obtain ⟨i, hi1, hi2, rfl⟩ := hq3_mem v hv1
    have hiL : i ≤ P.length := by omega
    rw [SimpleGraph.Walk.mem_support_append_iff] at hv2
    rcases hv2 with hv2 | hv2
    · rcases detWalk_support P h0 hstep hlast hv2 with
        heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
      · exact heq
      · have := getVert_inj hP hiL hzL heq; omega
      · exact False.elim (hneO j i hj hiL heq)
      · have := getVert_inj hP hiL (hcL j hj) heq; rcases hc j hj with h | h <;> omega
    · obtain ⟨i', hi'1, hi'2, heq⟩ := mem_support_walkDrop P z hzL hv2
      have := getVert_inj hP hiL hi'2 heq; omega
  have hp2345 : (q2.append (q3.append (q4.append q5))).IsPath := by
    apply isPath_append_of_disjoint hp2 hp345
    intro v hv1 hv2
    simp only [q2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv1
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hv2
    rcases hv1 with rfl | rfl | rfl
    · rcases hv2 with hv2 | hv2 | hv2
      · obtain ⟨i, hi1, hi2, heq⟩ := hq3_mem _ hv2
        have := getVert_inj hP haL (by omega) heq; omega
      · rcases detWalk_support P h0 hstep hlast hv2 with
          heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
        · have := getVert_inj hP haL hbL heq; omega
        · have := getVert_inj hP haL hzL heq; omega
        · exact False.elim (hneO j a hj haL heq)
        · have := getVert_inj hP haL (hcL j hj) heq; rcases hc j hj with h | h <;> omega
      · obtain ⟨i, hi1, hi2, heq⟩ := mem_support_walkDrop P z hzL hv2
        have := getVert_inj hP haL hi2 heq; omega
    · rcases hv2 with hv2 | hv2 | hv2
      · obtain ⟨i, hi1, hi2, heq⟩ := hq3_mem _ hv2
        exact False.elim (hneO0 i (by omega) heq.symm)
      · rcases detWalk_support P h0 hstep hlast hv2 with
          heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
        · exact False.elim (hneO0 b hbL heq.symm)
        · exact False.elim (hneO0 z hzL heq.symm)
        · exact False.elim ((hodP j hj).2 heq.symm)
        · exact False.elim (hneO0 (c j) (hcL j hj) heq.symm)
      · obtain ⟨i, hi1, hi2, heq⟩ := mem_support_walkDrop P z hzL hv2
        exact False.elim (hneO0 i hi2 heq.symm)
    · rfl
  have hpAll : (q1.append (q2.append (q3.append (q4.append q5)))).IsPath := by
    apply isPath_append_of_disjoint hp1 hp2345
    intro v hv1 hv2
    obtain ⟨i, hi1, rfl⟩ := mem_support_walkTake P a haL hv1
    have hiL : i ≤ P.length := by omega
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff,
        SimpleGraph.Walk.mem_support_append_iff] at hv2
    rcases hv2 with hv2 | hv2 | hv2 | hv2
    · simp only [q2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with heq | heq | heq
      · exact heq
      · exact False.elim (hneO0 i hiL heq)
      · have := getVert_inj hP hiL hxL heq; omega
    · obtain ⟨i', hi'1, hi'2, heq⟩ := hq3_mem _ hv2
      have := getVert_inj hP hiL (by omega) heq; omega
    · rcases detWalk_support P h0 hstep hlast hv2 with
        heq | heq | ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩
      · have := getVert_inj hP hiL hbL heq; omega
      · have := getVert_inj hP hiL hzL heq; omega
      · exact False.elim (hneO j i hj hiL heq)
      · have := getVert_inj hP hiL (hcL j hj) heq; rcases hc j hj with h | h <;> omega
    · obtain ⟨i', hi'1, hi'2, heq⟩ := mem_support_walkDrop P z hzL hv2
      have := getVert_inj hP hiL hi'2 heq; omega
  refine ⟨q1.append (q2.append (q3.append (q4.append q5))), hpAll, ?_⟩
  simp only [SimpleGraph.Walk.length_append, q1, q2, q3, q4, q5,
    walkTake_length P a haL, bridge_length, SimpleGraph.Walk.length_reverse,
    walkSeg_length P b x hbx hxL, detWalk_length, walkDrop_length]
  omega

end OMA.P_mo_251558_R1_H2_R2_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_251558_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro V _ _ G _ s t P
  dsimp only
  intro _ _ hP _ hdet
  rcases hdet with
    ⟨a, b, r, hab, hbL, hlen, c, od, hc, hcInj, hodP, hodInj, h0, hstep, hlast⟩ |
    ⟨a, b, p, q, r, o0, hab, hbL, hpq, hqL, hdisj, hlen, ho0P, ho0_1, ho0_2,
      c, od, hc, hcInj, hodP, hodInj, h0, hstep, hlast⟩ |
    ⟨a, b, x, z, r, o0, hab, hbx, hxz, hzL, hlen, ho0P, ho0_1, ho0_2,
      c, od, hc, hcInj, hodP, hodInj, h0, hstep, hlast⟩
  · exact OMA.P_mo_251558_R1_H2_R2_H3_R1_H2_R1_H2.case_single
      P hP hab hbL hlen hc hcInj hodP hodInj h0 hstep hlast
  · rcases hdisj with hbp | hqa
    · exact OMA.P_mo_251558_R1_H2_R2_H3_R1_H2_R1_H2.case_parallel_left
        P hP hab hbL hpq hqL hbp hlen ho0P ho0_1 ho0_2 hc hcInj hodP hodInj h0 hstep hlast
    · exact OMA.P_mo_251558_R1_H2_R2_H3_R1_H2_R1_H2.case_parallel_right
        P hP hab hbL hpq hqL hqa hlen ho0P ho0_1 ho0_2 hc hcInj hodP hodInj h0 hstep hlast
  · exact OMA.P_mo_251558_R1_H2_R2_H3_R1_H2_R1_H2.case_crossing
      P hP hab hbx hxz hzL hlen ho0P ho0_1 ho0_2 hc hcInj hodP hodInj h0 hstep hlast
