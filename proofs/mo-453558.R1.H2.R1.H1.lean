import OMAReductions.R_mo_453558_R1_H2_R1
import Mathlib

-- Credit: @longvvy

/-!
Proof of `mo-453558.R1.H2.R1.H1`:
Any two longest paths in a connected simple graph share a vertex.
-/

namespace OMA.P_mo_453558_R1_H2_R1_H1

open OMA.S_mo_453558

private lemma append_isPath_of_inter_eq_mid {V : Type} {G : SimpleGraph V}
    {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ z, z ∈ p.support → z ∈ q.support → z = b) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def] at hp hq ⊢
  rw [SimpleGraph.Walk.support_append]
  have htail_nodup : q.support.tail.Nodup := hq.tail
  have hdisj : ∀ z ∈ p.support, z ∉ q.support.tail := by
    intro z hzp hzt
    have hzq : z ∈ q.support := List.mem_of_mem_tail hzt
    have hzb : z = b := hinter z hzp hzq
    subst hzb
    rw [← SimpleGraph.Walk.cons_tail_support] at hq
    exact (List.nodup_cons.mp hq).1 hzt
  exact List.Nodup.append hp htail_nodup (fun z h1 h2 => hdisj z h1 h2)

private lemma exists_half_path_to {V : Type} {G : SimpleGraph V}
    {u v a : V} (p : G.Walk u v) (hp : p.IsPath) (ha : a ∈ p.support) :
    ∃ (u' : V) (p' : G.Walk u' a),
      p'.IsPath ∧ (∀ z ∈ p'.support, z ∈ p.support) ∧ p.length ≤ 2 * p'.length := by
  classical
  let p₁ := p.takeUntil a ha
  let p₂ := p.dropUntil a ha
  have hcat : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p ha
  have hlen : p₁.length + p₂.length = p.length := by
    rw [← SimpleGraph.Walk.length_append, hcat]
  have hp₁ : p₁.IsPath := hp.takeUntil ha
  have hp₂ : p₂.IsPath := hp.dropUntil ha
  have hsub₁ : ∀ z ∈ p₁.support, z ∈ p.support := fun z hz =>
    SimpleGraph.Walk.support_takeUntil_subset_support p ha hz
  have hsub₂ : ∀ z ∈ p₂.support, z ∈ p.support := fun z hz =>
    SimpleGraph.Walk.support_dropUntil_subset_support p ha hz
  by_cases hle : p₂.length ≤ p₁.length
  · exact ⟨u, p₁, hp₁, hsub₁, by omega⟩
  · refine ⟨v, p₂.reverse, hp₂.reverse, ?_, ?_⟩
    · intro z hz
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact hsub₂ z hz
    · rw [SimpleGraph.Walk.length_reverse]
      omega

private lemma exists_half_path_from {V : Type} {G : SimpleGraph V}
    {x y b : V} (q : G.Walk x y) (hq : q.IsPath) (hb : b ∈ q.support) :
    ∃ (y' : V) (q' : G.Walk b y'),
      q'.IsPath ∧ (∀ z ∈ q'.support, z ∈ q.support) ∧ q.length ≤ 2 * q'.length := by
  obtain ⟨u', r', hr', hsub, hlen⟩ := exists_half_path_to q hq hb
  refine ⟨u', r'.reverse, hr'.reverse, ?_, ?_⟩
  · intro z hz
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact hsub z hz
  · rw [SimpleGraph.Walk.length_reverse]
    exact hlen

end OMA.P_mo_453558_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_453558_R1_H2_R1.H1 := by
  intro V G hconn u v x y p q hp hq
  classical
  by_contra hdisj
  push Not at hdisj
  have hlen_eq : p.length = q.length :=
    le_antisymm (hq.2 u v p hp.1) (hp.2 x y q hq.1)
  have hex : ∃ n : ℕ, ∃ (a b : V) (r : G.Walk a b),
      a ∈ p.support ∧ b ∈ q.support ∧ r.IsPath ∧ r.length = n := by
    obtain ⟨w⟩ := hconn u x
    exact ⟨w.toPath.1.length, u, x, w.toPath.1, p.start_mem_support, q.start_mem_support,
      w.toPath.2, rfl⟩
  let m := Nat.find hex
  obtain ⟨a, b, r, ha, hb, hr_path, hr_len⟩ := Nat.find_spec hex
  have hmin : ∀ (a' b' : V) (r' : G.Walk a' b'),
      a' ∈ p.support → b' ∈ q.support → r'.IsPath → m ≤ r'.length := by
    intro a' b' r' ha' hb' hr'
    exact Nat.find_min' hex ⟨a', b', r', ha', hb', hr', rfl⟩
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : r.length = 0 := by omega
    have hab : a = b := SimpleGraph.Walk.eq_of_length_eq_zero hm0
    exact hdisj a ha (hab ▸ hb)
  have hr_inter_p : ∀ z ∈ r.support, z ∈ p.support → z = a := by
    intro z hzr hzp
    let r₁ := r.takeUntil z hzr
    let r₂ := r.dropUntil z hzr
    have hcat : r₁.append r₂ = r := SimpleGraph.Walk.take_spec r hzr
    have hsum : r₁.length + r₂.length = r.length := by
      rw [← SimpleGraph.Walk.length_append, hcat]
    have hge : m ≤ r₂.length := hmin z b r₂ hzp hb (hr_path.dropUntil hzr)
    have hr1_zero : r₁.length = 0 := by omega
    exact (SimpleGraph.Walk.eq_of_length_eq_zero hr1_zero).symm
  have hr_inter_q : ∀ z ∈ r.support, z ∈ q.support → z = b := by
    intro z hzr hzq
    let r₁ := r.takeUntil z hzr
    let r₂ := r.dropUntil z hzr
    have hcat : r₁.append r₂ = r := SimpleGraph.Walk.take_spec r hzr
    have hsum : r₁.length + r₂.length = r.length := by
      rw [← SimpleGraph.Walk.length_append, hcat]
    have hge : m ≤ r₁.length := hmin a z r₁ ha hzq (hr_path.takeUntil hzr)
    have hr2_zero : r₂.length = 0 := by omega
    exact SimpleGraph.Walk.eq_of_length_eq_zero hr2_zero
  obtain ⟨u', p', hp'_path, hp'_sub, hp'_len⟩ :=
    OMA.P_mo_453558_R1_H2_R1_H1.exists_half_path_to p hp.1 ha
  obtain ⟨y', q', hq'_path, hq'_sub, hq'_len⟩ :=
    OMA.P_mo_453558_R1_H2_R1_H1.exists_half_path_from q hq.1 hb
  have hpr_path : (p'.append r).IsPath := by
    apply OMA.P_mo_453558_R1_H2_R1_H1.append_isPath_of_inter_eq_mid hp'_path hr_path
    intro z hzp hzr
    exact hr_inter_p z hzr (hp'_sub z hzp)
  have hW_path : ((p'.append r).append q').IsPath := by
    apply OMA.P_mo_453558_R1_H2_R1_H1.append_isPath_of_inter_eq_mid hpr_path hq'_path
    intro z hzpr hzq
    have hzq' : z ∈ q.support := hq'_sub z hzq
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hzpr
    rcases hzpr with hzp | hzr
    · exact absurd hzq' (hdisj z (hp'_sub z hzp))
    · exact hr_inter_q z (List.mem_of_mem_tail hzr) hzq'
  have hW_le : ((p'.append r).append q').length ≤ p.length :=
    hp.2 u' y' ((p'.append r).append q') hW_path
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append] at hW_le
  omega
