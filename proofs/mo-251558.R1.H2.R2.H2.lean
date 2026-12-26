import OMAReductions.R_mo_251558_R1_H2_R2
import Mathlib

-- Step mo-251558.R1.H2.R2.H2: short 2- and 3-vertex reroutes
-- Credit: @bigdegenenergy

namespace OMA.P_mo_251558_R1_H2_R2_H2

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

theorem mem_support_append_iff {u w v : V} (q1 : G.Walk u w) (q2 : G.Walk w v) {x : V} :
    x ∈ (q1.append q2).support ↔ x ∈ q1.support ∨ x ∈ q2.support :=
  SimpleGraph.Walk.mem_support_append_iff q1 q2

theorem case2 {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    {a y x z : ℕ} {o1 o2 : V}
    (hay : a < y) (hyx : y < x) (hxz : x < z) (hz : z ≤ P.length)
    (hgap : (y - a) + (z - x) ≤ 3)
    (ho1 : o1 ∉ P.support) (ho2 : o2 ∉ P.support) (ho12 : o1 ≠ o2)
    (h1 : G.Adj (P.getVert a) o1) (h2 : G.Adj o1 (P.getVert x))
    (h3 : G.Adj (P.getVert y) o2) (h4 : G.Adj o2 (P.getVert z)) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  have haL : a ≤ P.length := by omega
  have hyL : y ≤ P.length := by omega
  have hxL : x ≤ P.length := by omega
  let q1 := walkTake P a
  let b1 := bridge h1 h2
  let q2 := (walkSeg P y x (by omega)).reverse
  let b2 := bridge h3 h4
  let q3 := walkDrop P z
  have hp1 : q1.IsPath := isPath_walkTake hP a
  have hpb1 : b1.IsPath := isPath_bridge h1 h2 (fun heq => by
    have := getVert_inj hP haL hxL heq; omega)
  have hp2 : q2.IsPath := (isPath_walkSeg hP y x (by omega)).reverse
  have hpb2 : b2.IsPath := isPath_bridge h3 h4 (fun heq => by
    have := getVert_inj hP hyL hz heq; omega)
  have hp3 : q3.IsPath := isPath_walkDrop hP z
  have hmem_p : ∀ r, r ≤ P.length → P.getVert r ∈ P.support :=
    fun r _ => P.getVert_mem_support r
  have hne_o1 : ∀ r, r ≤ P.length → P.getVert r ≠ o1 := fun r hr heq =>
    ho1 (heq ▸ hmem_p r hr)
  have hne_o2 : ∀ r, r ≤ P.length → P.getVert r ≠ o2 := fun r hr heq =>
    ho2 (heq ▸ hmem_p r hr)
  have hq1_mem : ∀ v ∈ q1.support, ∃ i, i ≤ a ∧ v = P.getVert i :=
    fun v hv => mem_support_walkTake P a haL hv
  have hq2_mem : ∀ v ∈ q2.support, ∃ i, y ≤ i ∧ i ≤ x ∧ v = P.getVert i := by
    intro v hv
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    exact mem_support_walkSeg P y x (by omega) hxL hv
  have hq3_mem : ∀ v ∈ q3.support, ∃ i, z ≤ i ∧ i ≤ P.length ∧ v = P.getVert i :=
    fun v hv => mem_support_walkDrop P z hz hv
  have h_b2_q3 : (b2.append q3).IsPath := by
    apply isPath_append_of_disjoint hpb2 hp3
    intro v hv1 hv2
    obtain ⟨i, hi1, hi2, rfl⟩ := hq3_mem v hv2
    simp only [b2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv1
    rcases hv1 with heq | heq | heq
    · have := getVert_inj hP hi2 hyL heq; omega
    · exact False.elim (hne_o2 i hi2 heq)
    · exact heq
  have h_q2_rest : (q2.append (b2.append q3)).IsPath := by
    apply isPath_append_of_disjoint hp2 h_b2_q3
    intro v hv1 hv2
    obtain ⟨i, hi1, hi2, rfl⟩ := hq2_mem v hv1
    rw [mem_support_append_iff] at hv2
    rcases hv2 with hv2 | hv2
    · simp only [b2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with heq | heq | heq
      · exact heq
      · exact False.elim (hne_o2 i (by omega) heq)
      · have := getVert_inj hP (by omega) hz heq; omega
    · obtain ⟨j, hj1, hj2, heq⟩ := hq3_mem _ hv2
      have := getVert_inj hP (by omega) hj2 heq; omega
  have h_b1_rest : (b1.append (q2.append (b2.append q3))).IsPath := by
    apply isPath_append_of_disjoint hpb1 h_q2_rest
    intro v hv1 hv2
    simp only [b1, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv1
    rw [mem_support_append_iff, mem_support_append_iff] at hv2
    rcases hv1 with rfl | rfl | rfl
    · rcases hv2 with hv2 | hv2 | hv2
      · obtain ⟨i, hi1, hi2, heq⟩ := hq2_mem _ hv2
        have := getVert_inj hP haL (by omega) heq; omega
      · simp only [b2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv2
        rcases hv2 with heq | heq | heq
        · have := getVert_inj hP haL hyL heq; omega
        · exact False.elim (hne_o2 a haL heq)
        · have := getVert_inj hP haL hz heq; omega
      · obtain ⟨i, hi1, hi2, heq⟩ := hq3_mem _ hv2
        have := getVert_inj hP haL hi2 heq; omega
    · rcases hv2 with hv2 | hv2 | hv2
      · obtain ⟨i, hi1, hi2, heq⟩ := hq2_mem _ hv2
        exact False.elim (hne_o1 i (by omega) heq.symm)
      · simp only [b2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv2
        rcases hv2 with heq | heq | heq
        · exact False.elim (hne_o1 y hyL heq.symm)
        · exact False.elim (ho12 heq)
        · exact False.elim (hne_o1 z hz heq.symm)
      · obtain ⟨i, hi1, hi2, heq⟩ := hq3_mem _ hv2
        exact False.elim (hne_o1 i hi2 heq.symm)
    · rfl
  have hQ : (q1.append (b1.append (q2.append (b2.append q3)))).IsPath := by
    apply isPath_append_of_disjoint hp1 h_b1_rest
    intro v hv1 hv2
    obtain ⟨i, hi1, rfl⟩ := hq1_mem v hv1
    rw [mem_support_append_iff, mem_support_append_iff, mem_support_append_iff] at hv2
    rcases hv2 with hv2 | hv2 | hv2 | hv2
    · simp only [b1, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with heq | heq | heq
      · exact heq
      · exact False.elim (hne_o1 i (by omega) heq)
      · have := getVert_inj hP (by omega) hxL heq; omega
    · obtain ⟨j, hj1, hj2, heq⟩ := hq2_mem _ hv2
      have := getVert_inj hP (by omega) (by omega) heq; omega
    · simp only [b2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with heq | heq | heq
      · have := getVert_inj hP (by omega) hyL heq; omega
      · exact False.elim (hne_o2 i (by omega) heq)
      · have := getVert_inj hP (by omega) hz heq; omega
    · obtain ⟨j, hj1, hj2, heq⟩ := hq3_mem _ hv2
      have := getVert_inj hP (by omega) hj2 heq; omega
  refine ⟨q1.append (b1.append (q2.append (b2.append q3))), hQ, ?_⟩
  simp only [SimpleGraph.Walk.length_append, q1, b1, q2, b2, q3,
    SimpleGraph.Walk.length_reverse, bridge_length]
  rw [walkTake_length P a haL, walkSeg_length P y x (by omega) hxL, walkDrop_length P z]
  omega

theorem case3 {s t : V} (P : G.Walk s t) (hP : P.IsPath)
    {a y1 x1 y2 x2 z : ℕ} {o1 o2 o3 : V}
    (hay1 : a < y1) (hy1x1 : y1 ≤ x1) (hx1y2 : x1 < y2)
    (hy2x2 : y2 ≤ x2) (hx2z : x2 < z) (hz : z ≤ P.length)
    (hgap : (y1 - a) + (y2 - x1) + (z - x2) ≤ 5)
    (ho1 : o1 ∉ P.support) (ho2 : o2 ∉ P.support) (ho3 : o3 ∉ P.support)
    (ho12 : o1 ≠ o2) (ho13 : o1 ≠ o3) (ho23 : o2 ≠ o3)
    (h1 : G.Adj (P.getVert a) o1) (h2 : G.Adj o1 (P.getVert x1))
    (h3 : G.Adj (P.getVert y1) o2) (h4 : G.Adj o2 (P.getVert x2))
    (h5 : G.Adj (P.getVert y2) o3) (h6 : G.Adj o3 (P.getVert z)) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  have haL : a ≤ P.length := by omega
  have hy1L : y1 ≤ P.length := by omega
  have hx1L : x1 ≤ P.length := by omega
  have hy2L : y2 ≤ P.length := by omega
  have hx2L : x2 ≤ P.length := by omega
  let q1 := walkTake P a
  let b1 := bridge h1 h2
  let q2 := (walkSeg P y1 x1 hy1x1).reverse
  let b2 := bridge h3 h4
  let q3 := (walkSeg P y2 x2 hy2x2).reverse
  let b3 := bridge h5 h6
  let q4 := walkDrop P z
  have hp1 : q1.IsPath := isPath_walkTake hP a
  have hpb1 : b1.IsPath := isPath_bridge h1 h2 (fun heq => by
    have := getVert_inj hP haL hx1L heq; omega)
  have hp2 : q2.IsPath := (isPath_walkSeg hP y1 x1 hy1x1).reverse
  have hpb2 : b2.IsPath := isPath_bridge h3 h4 (fun heq => by
    have := getVert_inj hP hy1L hx2L heq; omega)
  have hp3 : q3.IsPath := (isPath_walkSeg hP y2 x2 hy2x2).reverse
  have hpb3 : b3.IsPath := isPath_bridge h5 h6 (fun heq => by
    have := getVert_inj hP hy2L hz heq; omega)
  have hp4 : q4.IsPath := isPath_walkDrop hP z
  have hmem_p : ∀ r, r ≤ P.length → P.getVert r ∈ P.support :=
    fun r _ => P.getVert_mem_support r
  have hne_o1 : ∀ r, r ≤ P.length → P.getVert r ≠ o1 := fun r hr heq =>
    ho1 (heq ▸ hmem_p r hr)
  have hne_o2 : ∀ r, r ≤ P.length → P.getVert r ≠ o2 := fun r hr heq =>
    ho2 (heq ▸ hmem_p r hr)
  have hne_o3 : ∀ r, r ≤ P.length → P.getVert r ≠ o3 := fun r hr heq =>
    ho3 (heq ▸ hmem_p r hr)
  have hq1_mem : ∀ v ∈ q1.support, ∃ i, i ≤ a ∧ v = P.getVert i :=
    fun v hv => mem_support_walkTake P a haL hv
  have hq2_mem : ∀ v ∈ q2.support, ∃ i, y1 ≤ i ∧ i ≤ x1 ∧ v = P.getVert i := by
    intro v hv
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    exact mem_support_walkSeg P y1 x1 hy1x1 hx1L hv
  have hq3_mem : ∀ v ∈ q3.support, ∃ i, y2 ≤ i ∧ i ≤ x2 ∧ v = P.getVert i := by
    intro v hv
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    exact mem_support_walkSeg P y2 x2 hy2x2 hx2L hv
  have hq4_mem : ∀ v ∈ q4.support, ∃ i, z ≤ i ∧ i ≤ P.length ∧ v = P.getVert i :=
    fun v hv => mem_support_walkDrop P z hz hv
  -- Suffix R1 = b3 ++ q4
  have hR1 : (b3.append q4).IsPath := by
    apply isPath_append_of_disjoint hpb3 hp4
    intro v hv1 hv2
    obtain ⟨i, hi1, hi2, rfl⟩ := hq4_mem v hv2
    simp only [b3, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv1
    rcases hv1 with heq | heq | heq
    · have := getVert_inj hP hi2 hy2L heq; omega
    · exact False.elim (hne_o3 i hi2 heq)
    · exact heq
  -- Suffix R2 = q3 ++ R1
  have hR2 : (q3.append (b3.append q4)).IsPath := by
    apply isPath_append_of_disjoint hp3 hR1
    intro v hv1 hv2
    obtain ⟨i, hi1, hi2, rfl⟩ := hq3_mem v hv1
    rw [mem_support_append_iff] at hv2
    rcases hv2 with hv2 | hv2
    · simp only [b3, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with heq | heq | heq
      · exact heq
      · exact False.elim (hne_o3 i (by omega) heq)
      · have := getVert_inj hP (by omega) hz heq; omega
    · obtain ⟨j, hj1, hj2, heq⟩ := hq4_mem _ hv2
      have := getVert_inj hP (by omega) hj2 heq; omega
  -- Helper: any vertex in R2 is either o3 or P.getVert j with y2 ≤ j ≤ P.length
  have hR2_mem : ∀ v ∈ (q3.append (b3.append q4)).support,
      v = o3 ∨ ∃ j, y2 ≤ j ∧ j ≤ P.length ∧ v = P.getVert j := by
    intro v hv
    rw [mem_support_append_iff, mem_support_append_iff] at hv
    rcases hv with hv | hv | hv
    · obtain ⟨j, hj1, hj2, rfl⟩ := hq3_mem v hv
      exact Or.inr ⟨j, hj1, by omega, rfl⟩
    · simp only [b3, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inr ⟨y2, le_rfl, hy2L, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨z, by omega, hz, rfl⟩
    · obtain ⟨j, hj1, hj2, rfl⟩ := hq4_mem v hv
      exact Or.inr ⟨j, by omega, hj2, rfl⟩
  -- Suffix R3 = b2 ++ R2
  have hR3 : (b2.append (q3.append (b3.append q4))).IsPath := by
    apply isPath_append_of_disjoint hpb2 hR2
    intro v hv1 hv2
    simp only [b2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv1
    rcases hR2_mem v hv2 with rfl | ⟨j, hj1, hj2, rfl⟩
    · rcases hv1 with heq | heq | heq
      · exact False.elim (hne_o3 y1 hy1L heq.symm)
      · exact False.elim (ho23 heq.symm)
      · exact False.elim (hne_o3 x2 hx2L heq.symm)
    · rcases hv1 with heq | heq | heq
      · have := getVert_inj hP hj2 hy1L heq; omega
      · exact False.elim (hne_o2 j hj2 heq)
      · exact heq
  -- Suffix R4 = q2 ++ R3
  have hR4 : (q2.append (b2.append (q3.append (b3.append q4)))).IsPath := by
    apply isPath_append_of_disjoint hp2 hR3
    intro v hv1 hv2
    obtain ⟨i, hi1, hi2, rfl⟩ := hq2_mem v hv1
    rw [mem_support_append_iff] at hv2
    rcases hv2 with hv2 | hv2
    · simp only [b2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with heq | heq | heq
      · exact heq
      · exact False.elim (hne_o2 i (by omega) heq)
      · have := getVert_inj hP (by omega) hx2L heq; omega
    · rcases hR2_mem _ hv2 with heq | ⟨j, hj1, hj2, heq⟩
      · exact False.elim (hne_o3 i (by omega) heq)
      · have := getVert_inj hP (by omega) hj2 heq; omega
  -- Helper: any vertex in R4 is o2, o3, or P.getVert j with y1 ≤ j ≤ P.length
  have hR4_mem : ∀ v ∈ (q2.append (b2.append (q3.append (b3.append q4)))).support,
      v = o2 ∨ v = o3 ∨ ∃ j, y1 ≤ j ∧ j ≤ P.length ∧ v = P.getVert j := by
    intro v hv
    rw [mem_support_append_iff, mem_support_append_iff] at hv
    rcases hv with hv | hv | hv
    · obtain ⟨j, hj1, hj2, rfl⟩ := hq2_mem v hv
      exact Or.inr (Or.inr ⟨j, hj1, by omega, rfl⟩)
    · simp only [b2, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨y1, le_rfl, hy1L, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨x2, by omega, hx2L, rfl⟩)
    · rcases hR2_mem v hv with rfl | ⟨j, hj1, hj2, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨j, by omega, hj2, rfl⟩)
  -- Suffix R5 = b1 ++ R4
  have hR5 : (b1.append (q2.append (b2.append (q3.append (b3.append q4))))).IsPath := by
    apply isPath_append_of_disjoint hpb1 hR4
    intro v hv1 hv2
    simp only [b1, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv1
    rcases hR4_mem v hv2 with rfl | rfl | ⟨j, hj1, hj2, rfl⟩
    · rcases hv1 with heq | heq | heq
      · exact False.elim (hne_o2 a haL heq.symm)
      · exact False.elim (ho12 heq.symm)
      · exact False.elim (hne_o2 x1 hx1L heq.symm)
    · rcases hv1 with heq | heq | heq
      · exact False.elim (hne_o3 a haL heq.symm)
      · exact False.elim (ho13 heq.symm)
      · exact False.elim (hne_o3 x1 hx1L heq.symm)
    · rcases hv1 with heq | heq | heq
      · have := getVert_inj hP hj2 haL heq; omega
      · exact False.elim (hne_o1 j hj2 heq)
      · exact heq
  -- Full walk Q = q1 ++ R5
  have hQ : (q1.append (b1.append (q2.append (b2.append (q3.append (b3.append q4)))))).IsPath := by
    apply isPath_append_of_disjoint hp1 hR5
    intro v hv1 hv2
    obtain ⟨i, hi1, rfl⟩ := hq1_mem v hv1
    rw [mem_support_append_iff] at hv2
    rcases hv2 with hv2 | hv2
    · simp only [b1, bridge_support, List.mem_cons, List.not_mem_nil, or_false] at hv2
      rcases hv2 with heq | heq | heq
      · exact heq
      · exact False.elim (hne_o1 i (by omega) heq)
      · have := getVert_inj hP (by omega) hx1L heq; omega
    · rcases hR4_mem _ hv2 with heq | heq | ⟨j, hj1, hj2, heq⟩
      · exact False.elim (hne_o2 i (by omega) heq)
      · exact False.elim (hne_o3 i (by omega) heq)
      · have := getVert_inj hP (by omega) hj2 heq; omega
  refine ⟨q1.append (b1.append (q2.append (b2.append (q3.append (b3.append q4))))), hQ, ?_⟩
  simp only [SimpleGraph.Walk.length_append, q1, b1, q2, b2, q3, b3, q4,
    SimpleGraph.Walk.length_reverse, bridge_length]
  rw [walkTake_length P a haL, walkSeg_length P y1 x1 hy1x1 hx1L,
      walkSeg_length P y2 x2 hy2x2 hx2L, walkDrop_length P z]
  omega

end OMA.P_mo_251558_R1_H2_R2_H2

theorem OMA.solution : OMA.R_mo_251558_R1_H2_R2.H2 := by
  intro V _ _ G _ s t P _ _ hP _ hsr
  rcases hsr with
    ⟨a, y, x, z, o1, o2, hay, hyx, hxz, hz, hgap, ho1, ho2, ho12, h1, h2, h3, h4⟩ |
    ⟨a, y1, x1, y2, x2, z, o1, o2, o3, hay1, hy1x1, hx1y2, hy2x2, hx2z, hz, hgap,
      ho1, ho2, ho3, ho12, ho13, ho23, h1, h2, h3, h4, h5, h6⟩
  · exact OMA.P_mo_251558_R1_H2_R2_H2.case2 P hP hay hyx hxz hz hgap ho1 ho2 ho12 h1 h2 h3 h4
  · exact OMA.P_mo_251558_R1_H2_R2_H2.case3 P hP hay1 hy1x1 hx1y2 hy2x2 hx2z hz hgap
      ho1 ho2 ho3 ho12 ho13 ho23 h1 h2 h3 h4 h5 h6
