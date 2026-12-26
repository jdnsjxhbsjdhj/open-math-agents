import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of the Gromov-Bowditch theorem: every finitely presented group with a linear Dehn function
is Gromov word-hyperbolic.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1_H1

section WordMetric

variable {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G)

private noncomputable def dist (u v : G) : ℕ :=
  sInf {k : ℕ | ∃ s : FreeGroup (Fin n), s.toWord.length = k ∧ f s = u⁻¹ * v}

private lemma length_le_of_red {α : Type*} {l₁ l₂ : List (α × Bool)}
    (h : FreeGroup.Red l₁ l₂) : l₂.length ≤ l₁.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    have hlen := FreeGroup.Red.Step.length hstep
    omega

private lemma toWord_mk_length_le (l : List (Fin n × Bool)) :
    (FreeGroup.mk l).toWord.length ≤ l.length := by
  rw [FreeGroup.toWord_mk]
  exact length_le_of_red FreeGroup.reduce.red

private lemma dist_set_nonempty (hf : Function.Surjective f) (u v : G) :
    {k : ℕ | ∃ s : FreeGroup (Fin n), s.toWord.length = k ∧ f s = u⁻¹ * v}.Nonempty := by
  obtain ⟨s, hs⟩ := hf (u⁻¹ * v)
  exact ⟨s.toWord.length, s, rfl, hs⟩

private lemma dist_spec (hf : Function.Surjective f) (u v : G) :
    ∃ s : FreeGroup (Fin n), s.toWord.length = dist f u v ∧ f s = u⁻¹ * v :=
  Nat.sInf_mem (dist_set_nonempty f hf u v)

private lemma dist_le_of_word (s : FreeGroup (Fin n)) (u v : G) (hs : f s = u⁻¹ * v) :
    dist f u v ≤ s.toWord.length :=
  Nat.sInf_le ⟨s, rfl, hs⟩

private lemma dist_le_of_mk (l : List (Fin n × Bool)) (u v : G)
    (hl : f (FreeGroup.mk l) = u⁻¹ * v) :
    dist f u v ≤ l.length :=
  (dist_le_of_word f (FreeGroup.mk l) u v hl).trans (toWord_mk_length_le l)

private lemma dist_self (u : G) : dist f u u = 0 := by
  have h0 : dist f u u ≤ 0 := by
    have h := dist_le_of_word f 1 u u (by simp)
    simpa [FreeGroup.toWord_one] using h
  omega

private lemma dist_symm (hf : Function.Surjective f) (u v : G) :
    dist f u v = dist f v u := by
  apply le_antisymm
  · obtain ⟨s, hslen, hs⟩ := dist_spec f hf v u
    have hinv : f s⁻¹ = u⁻¹ * v := by
      rw [map_inv, hs, mul_inv_rev, inv_inv]
    have hle := dist_le_of_word f s⁻¹ u v hinv
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length, hslen] at hle
    exact hle
  · obtain ⟨s, hslen, hs⟩ := dist_spec f hf u v
    have hinv : f s⁻¹ = v⁻¹ * u := by
      rw [map_inv, hs, mul_inv_rev, inv_inv]
    have hle := dist_le_of_word f s⁻¹ v u hinv
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length, hslen] at hle
    exact hle

private lemma dist_triangle (hf : Function.Surjective f) (u v w : G) :
    dist f u w ≤ dist f u v + dist f v w := by
  obtain ⟨s₁, hs₁len, hs₁⟩ := dist_spec f hf u v
  obtain ⟨s₂, hs₂len, hs₂⟩ := dist_spec f hf v w
  have hmul : f (FreeGroup.mk (s₁.toWord ++ s₂.toWord)) = u⁻¹ * w := by
    have hmk : FreeGroup.mk (s₁.toWord ++ s₂.toWord) = s₁ * s₂ := by
      rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
    rw [hmk, map_mul, hs₁, hs₂]
    group
  have hle := dist_le_of_mk f (s₁.toWord ++ s₂.toWord) u w hmul
  rw [List.length_append, hs₁len, hs₂len] at hle
  exact hle

private def stepVal (a : Fin n × Bool) : G :=
  if a.2 then f (FreeGroup.of a.1) else (f (FreeGroup.of a.1))⁻¹

private lemma map_mk_singleton (a : Fin n × Bool) :
    f (FreeGroup.mk [a]) = stepVal f a := by
  rcases a with ⟨i, b⟩
  cases b
  · change f ((FreeGroup.of i)⁻¹) = (f (FreeGroup.of i))⁻¹
    rw [map_inv]
  · rfl

private lemma map_mk_cons (a : Fin n × Bool) (w : List (Fin n × Bool)) :
    f (FreeGroup.mk (a :: w)) = stepVal f a * f (FreeGroup.mk w) := by
  have h : FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := by
    rw [FreeGroup.mul_mk]
    rfl
  rw [h, map_mul, map_mk_singleton]

private lemma map_mk_append (w₁ w₂ : List (Fin n × Bool)) :
    f (FreeGroup.mk (w₁ ++ w₂)) = f (FreeGroup.mk w₁) * f (FreeGroup.mk w₂) := by
  rw [← FreeGroup.mul_mk, map_mul]

private lemma map_mk_invRev (w : List (Fin n × Bool)) :
    f (FreeGroup.mk (FreeGroup.invRev w)) = (f (FreeGroup.mk w))⁻¹ := by
  have h : FreeGroup.mk (FreeGroup.invRev w) = (FreeGroup.mk w)⁻¹ := rfl
  rw [h, map_inv]

private lemma dist_mul_stepVal_le (g : G) (a : Fin n × Bool) :
    dist f g (g * stepVal f a) ≤ 1 := by
  have h := dist_le_of_mk f [a] g (g * stepVal f a) (by
    rw [map_mk_singleton]
    group)
  simpa using h

private lemma dist_mul_of_le (g : G) (i : Fin n) :
    dist f g (g * f (FreeGroup.of i)) ≤ 1 := by
  simpa [stepVal] using dist_mul_stepVal_le f g (i, true)

private def walkAt (u : G) (w : List (Fin n × Bool)) (k : ℕ) : G :=
  u * f (FreeGroup.mk (w.take k))

private lemma walkAt_zero (u : G) (w : List (Fin n × Bool)) :
    walkAt f u w 0 = u := by
  simp [walkAt, ← FreeGroup.one_eq_mk]

private lemma walkAt_length (u : G) (w : List (Fin n × Bool)) :
    walkAt f u w w.length = u * f (FreeGroup.mk w) := by
  simp [walkAt]

private lemma walkAt_of_ge (u : G) (w : List (Fin n × Bool)) {k : ℕ} (hk : w.length ≤ k) :
    walkAt f u w k = u * f (FreeGroup.mk w) := by
  simp [walkAt, List.take_of_length_le hk]

private lemma walkAt_succ (u : G) (w : List (Fin n × Bool)) (k : ℕ) (hk : k < w.length) :
    walkAt f u w (k + 1) = walkAt f u w k * stepVal f (w[k]'hk) := by
  unfold walkAt
  rw [List.take_succ_eq_append_getElem hk, map_mk_append, map_mk_singleton, mul_assoc]

private lemma walkAt_cons_succ (u : G) (a : Fin n × Bool) (w : List (Fin n × Bool)) (k : ℕ) :
    walkAt f u (a :: w) (k + 1) = walkAt f (u * stepVal f a) w k := by
  simp [walkAt, map_mk_cons, mul_assoc]

private lemma walkAt_append_left (u : G) (w₁ w₂ : List (Fin n × Bool)) {k : ℕ}
    (hk : k ≤ w₁.length) :
    walkAt f u (w₁ ++ w₂) k = walkAt f u w₁ k := by
  simp [walkAt, List.take_append_of_le_length hk]

private lemma walkAt_append_right (u : G) (w₁ w₂ : List (Fin n × Bool)) (k : ℕ) :
    walkAt f u (w₁ ++ w₂) (w₁.length + k) = walkAt f (u * f (FreeGroup.mk w₁)) w₂ k := by
  unfold walkAt
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    map_mk_append, mul_assoc]

private lemma dist_walkAt_succ_le (u : G) (w : List (Fin n × Bool)) (k : ℕ) :
    dist f (walkAt f u w k) (walkAt f u w (k + 1)) ≤ 1 := by
  by_cases hk : k < w.length
  · rw [walkAt_succ f u w k hk]
    exact dist_mul_stepVal_le f _ _
  · have hge : w.length ≤ k := Nat.le_of_not_lt hk
    rw [walkAt_of_ge f u w hge, walkAt_of_ge f u w (Nat.le_succ_of_le hge), dist_self]
    exact Nat.zero_le 1

private lemma dist_walkAt_le (u : G) (w : List (Fin n × Bool)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ w.length) :
    dist f (walkAt f u w i) (walkAt f u w j) ≤ j - i := by
  let sub := (w.drop i).take (j - i)
  have htake : w.take j = w.take i ++ sub := by
    have h1 : w.take i ++ w.drop i = w := List.take_append_drop i w
    have h2 : (w.take i ++ w.drop i).take j = w.take j := by rw [h1]
    rw [← h2, List.take_append]
    have hi : i ≤ w.length := hij.trans hj
    rw [List.length_take, Nat.min_eq_left hi, List.take_take, Nat.min_eq_right hij]
  have hval : f (FreeGroup.mk sub) = (walkAt f u w i)⁻¹ * walkAt f u w j := by
    unfold walkAt
    rw [htake, map_mk_append]
    group
  have hle := dist_le_of_mk f sub (walkAt f u w i) (walkAt f u w j) hval
  have hsublen : sub.length ≤ j - i := List.length_take_le _ _
  exact hle.trans hsublen

private def IsGeod (u v : G) (w : List (Fin n × Bool)) : Prop :=
  u * f (FreeGroup.mk w) = v ∧ w.length = dist f u v

private lemma exists_isGeod (hf : Function.Surjective f) (u v : G) :
    ∃ w : List (Fin n × Bool), IsGeod f u v w := by
  obtain ⟨s, hslen, hs⟩ := dist_spec f hf u v
  refine ⟨s.toWord, ?_, hslen⟩
  rw [FreeGroup.mk_toWord, hs]
  group

private lemma IsGeod.dist_walkAt (hf : Function.Surjective f) {u v : G} {w : List (Fin n × Bool)}
    (hg : IsGeod f u v w) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    dist f (walkAt f u w i) (walkAt f u w j) = j - i := by
  have hle1 : dist f u (walkAt f u w i) ≤ i := by
    simpa [walkAt_zero] using dist_walkAt_le f u w (Nat.zero_le i) (hij.trans hj)
  have hle2 : dist f (walkAt f u w i) (walkAt f u w j) ≤ j - i :=
    dist_walkAt_le f u w hij hj
  have hle3 : dist f (walkAt f u w j) v ≤ w.length - j := by
    have := dist_walkAt_le f u w hj le_rfl
    rwa [walkAt_length, hg.1] at this
  have htri1 := dist_triangle f hf u (walkAt f u w i) (walkAt f u w j)
  have htri2 := dist_triangle f hf u (walkAt f u w j) v
  have hlen : w.length = dist f u v := hg.2
  omega

private lemma IsGeod.dist_walkAt_abs (hf : Function.Surjective f) {u v : G}
    {w : List (Fin n × Bool)} (hg : IsGeod f u v w) {i j : ℕ}
    (hi : i ≤ w.length) (hj : j ≤ w.length) :
    dist f (walkAt f u w i) (walkAt f u w j) = if i ≤ j then j - i else i - j := by
  split_ifs with h
  · exact hg.dist_walkAt f hf h hj
  · rw [dist_symm f hf]
    exact hg.dist_walkAt f hf (Nat.le_of_not_le h) hi

private lemma IsGeod.dist_add_eq (hf : Function.Surjective f) {u v : G}
    {w : List (Fin n × Bool)} (hg : IsGeod f u v w) {i : ℕ} (hi : i ≤ w.length) :
    dist f u (walkAt f u w i) + dist f (walkAt f u w i) v = dist f u v := by
  have h1 := hg.dist_walkAt f hf (Nat.zero_le i) hi
  have h2 := hg.dist_walkAt f hf hi le_rfl
  rw [walkAt_zero] at h1
  rw [walkAt_length, hg.1] at h2
  rw [h1, h2, ← hg.2]
  omega

private lemma walkAt_subword (u : G) (w : List (Fin n × Bool)) {i j t : ℕ}
    (hij : i ≤ j) (hj : j ≤ w.length) (ht : t ≤ j - i) :
    walkAt f (walkAt f u w i) ((w.drop i).take (j - i)) t = walkAt f u w (i + t) := by
  unfold walkAt
  rw [List.take_take, Nat.min_eq_left ht, mul_assoc, ← map_mk_append]
  have htake : w.take i ++ (w.drop i).take t = w.take (i + t) := by
    have h1 : (w.take i ++ w.drop i).take (i + t) = w.take (i + t) := by
      rw [List.take_append_drop]
    rw [← h1, List.take_append, List.length_take, Nat.min_eq_left (hij.trans hj),
      Nat.add_sub_cancel_left, List.take_take, Nat.min_eq_right (Nat.le_add_right i t)]
  rw [htake]

private lemma IsGeod.subword (hf : Function.Surjective f) {u v : G} {w : List (Fin n × Bool)}
    (hg : IsGeod f u v w) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    IsGeod f (walkAt f u w i) (walkAt f u w j) ((w.drop i).take (j - i)) := by
  have hlen : ((w.drop i).take (j - i)).length = j - i := by
    rw [List.length_take, List.length_drop]
    omega
  constructor
  · have h := walkAt_subword f u w hij hj (le_refl (j - i))
    have h2 : i + (j - i) = j := by omega
    rw [h2, walkAt_of_ge f (walkAt f u w i) ((w.drop i).take (j - i)) hlen.le] at h
    exact h
  · rw [hlen, hg.dist_walkAt f hf hij hj]

private lemma take_reverse_aux {α : Type*} (w : List α) {t : ℕ} (ht : t ≤ w.length) :
    w.reverse.take t = (w.drop (w.length - t)).reverse := by
  have hsplit : w = w.take (w.length - t) ++ w.drop (w.length - t) :=
    (List.take_append_drop (w.length - t) w).symm
  have hrev : w.reverse = (w.drop (w.length - t)).reverse ++ (w.take (w.length - t)).reverse := by
    conv_lhs => rw [hsplit]
    rw [List.reverse_append]
  have hlen : (w.drop (w.length - t)).reverse.length = t := by
    rw [List.length_reverse, List.length_drop]
    omega
  rw [hrev, List.take_append_of_le_length (le_of_eq hlen.symm),
    List.take_of_length_le (le_of_eq hlen)]

private lemma take_invRev {α : Type*} (w : List (α × Bool)) {t : ℕ} (ht : t ≤ w.length) :
    (FreeGroup.invRev w).take t = FreeGroup.invRev (w.drop (w.length - t)) := by
  unfold FreeGroup.invRev
  have h1 := take_reverse_aux (w.map fun g => (g.1, !g.2)) (by simpa [List.length_map] using ht)
  rw [List.length_map, ← List.map_drop] at h1
  exact h1

private lemma walkAt_invRev (u : G) (w : List (Fin n × Bool)) {t : ℕ} (ht : t ≤ w.length) :
    walkAt f (u * f (FreeGroup.mk w)) (FreeGroup.invRev w) t = walkAt f u w (w.length - t) := by
  unfold walkAt
  rw [take_invRev w ht, map_mk_invRev]
  have hmul : f (FreeGroup.mk w) =
      f (FreeGroup.mk (w.take (w.length - t))) * f (FreeGroup.mk (w.drop (w.length - t))) := by
    rw [← map_mk_append, List.take_append_drop]
  rw [hmul]
  group

private lemma IsGeod.invRev (hf : Function.Surjective f) {u v : G} {w : List (Fin n × Bool)}
    (hg : IsGeod f u v w) :
    IsGeod f v u (FreeGroup.invRev w) := by
  constructor
  · rw [map_mk_invRev, ← hg.1]
    group
  · rw [FreeGroup.invRev_length, hg.2, dist_symm f hf]

end WordMetric

section Chains

variable {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G)

private def stepEdge (g : G) (a : Fin n × Bool) : G × Fin n :=
  if a.2 then (g, a.1) else (g * (f (FreeGroup.of a.1))⁻¹, a.1)

private def stepSign (a : Fin n × Bool) : ℤ :=
  if a.2 then 1 else -1

private noncomputable def chain : G → List (Fin n × Bool) → ((G × Fin n) →₀ ℤ)
  | _, [] => 0
  | g, a :: w => Finsupp.single (stepEdge f g a) (stepSign a) + chain (g * stepVal f a) w

private lemma chain_append (g : G) (w₁ w₂ : List (Fin n × Bool)) :
    chain f g (w₁ ++ w₂) = chain f g w₁ + chain f (g * f (FreeGroup.mk w₁)) w₂ := by
  induction w₁ generalizing g with
  | nil =>
    simp [chain, ← FreeGroup.one_eq_mk]
  | cons a w₁ ih =>
    simp only [List.cons_append, chain, ih, map_mk_cons, mul_assoc, add_assoc]

private lemma chain_cancel (g : G) (i : Fin n) (b : Bool) (w : List (Fin n × Bool)) :
    chain f g ((i, b) :: (i, !b) :: w) = chain f g w := by
  cases b
  · simp only [chain, stepEdge, stepSign, stepVal, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, inv_mul_cancel_right]
    rw [← add_assoc, ← Finsupp.single_add]
    simp
  · simp only [chain, stepEdge, stepSign, stepVal, ↓reduceIte, Bool.not_true,
      Bool.false_eq_true, mul_inv_cancel_right]
    rw [← add_assoc, ← Finsupp.single_add]
    simp

private lemma chain_red_step (g : G) {l₁ l₂ : List (Fin n × Bool)}
    (h : FreeGroup.Red.Step l₁ l₂) :
    chain f g l₁ = chain f g l₂ := by
  cases h with
  | not =>
    rw [chain_append, chain_append, chain_cancel]

private lemma chain_of_red (g : G) {l₁ l₂ : List (Fin n × Bool)}
    (h : FreeGroup.Red l₁ l₂) :
    chain f g l₁ = chain f g l₂ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (chain_red_step f g hstep)

private lemma chain_eq_of_mk_eq (g : G) {l₁ l₂ : List (Fin n × Bool)}
    (h : FreeGroup.mk l₁ = FreeGroup.mk l₂) :
    chain f g l₁ = chain f g l₂ := by
  have h1 := chain_of_red f g (FreeGroup.reduce.red (L := l₁))
  have h2 := chain_of_red f g (FreeGroup.reduce.red (L := l₂))
  rw [h1, h2, FreeGroup.reduce.sound h]

private noncomputable def chainF (g : G) (s : FreeGroup (Fin n)) : (G × Fin n) →₀ ℤ :=
  chain f g s.toWord

private lemma chain_eq_chainF (g : G) (l : List (Fin n × Bool)) :
    chain f g l = chainF f g (FreeGroup.mk l) :=
  chain_eq_of_mk_eq f g (by rw [FreeGroup.mk_toWord])

private lemma chainF_one (g : G) : chainF f g 1 = 0 := by
  simp [chainF, FreeGroup.toWord_one, chain]

private lemma chainF_mul (g : G) (s₁ s₂ : FreeGroup (Fin n)) :
    chainF f g (s₁ * s₂) = chainF f g s₁ + chainF f (g * f s₁) s₂ := by
  have hmk : FreeGroup.mk (s₁.toWord ++ s₂.toWord) = s₁ * s₂ := by
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
  rw [← hmk, ← chain_eq_chainF, chain_append, FreeGroup.mk_toWord]
  rfl

private lemma chainF_inv (g : G) (s : FreeGroup (Fin n)) :
    chainF f g s⁻¹ = -chainF f (g * f s⁻¹) s := by
  have h := chainF_mul f g s⁻¹ s
  rw [inv_mul_cancel, chainF_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma chainF_conj_of_map_eq_one (g : G) (u r : FreeGroup (Fin n)) (hr : f r = 1) :
    chainF f g (u * r * u⁻¹) = chainF f (g * f u) r := by
  rw [chainF_mul, chainF_mul, map_mul, hr, mul_one, chainF_inv, map_inv, mul_inv_cancel_right]
  abel

private lemma chain_eq_sum_of_prod_conj (g : G) (l : List (Fin n × Bool))
    (L : List (FreeGroup (Fin n) × FreeGroup (Fin n)))
    (hprod : FreeGroup.mk l = (L.map fun q => q.1 * q.2 * q.1⁻¹).prod)
    (hrel : ∀ q ∈ L, f q.2 = 1) :
    chain f g l = (L.map fun q => chainF f (g * f q.1) q.2).sum := by
  rw [chain_eq_chainF, hprod]
  clear hprod l
  induction L with
  | nil =>
    simp [chainF_one]
  | cons q L ih =>
    have hq : f q.2 = 1 := hrel q List.mem_cons_self
    have hL : ∀ q' ∈ L, f q'.2 = 1 := fun q' hq' => hrel q' (List.mem_cons_of_mem _ hq')
    have hfq : f (q.1 * q.2 * q.1⁻¹) = 1 := by
      rw [map_mul, map_mul, hq, map_inv]
      group
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [chainF_mul, hfq, mul_one, chainF_conj_of_map_eq_one f g q.1 q.2 hq, ih hL]

private def pair (h : G → ℤ) (c : (G × Fin n) →₀ ℤ) : ℤ :=
  c.sum fun e v => v * (h (e.1 * f (FreeGroup.of e.2)) - h e.1)

private lemma pair_zero (h : G → ℤ) : pair f h 0 = 0 := by
  simp [pair]

private lemma pair_single (h : G → ℤ) (e : G × Fin n) (v : ℤ) :
    pair f h (Finsupp.single e v) = v * (h (e.1 * f (FreeGroup.of e.2)) - h e.1) := by
  simp [pair]

private lemma pair_add (h : G → ℤ) (c₁ c₂ : (G × Fin n) →₀ ℤ) :
    pair f h (c₁ + c₂) = pair f h c₁ + pair f h c₂ := by
  unfold pair
  exact Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)

private lemma pair_list_sum (h : G → ℤ) (L : List ((G × Fin n) →₀ ℤ)) :
    pair f h L.sum = (L.map (pair f h)).sum := by
  induction L with
  | nil => simp [pair_zero]
  | cons c L ih => simp [pair_add, ih]

private lemma pair_chain (h : G → ℤ) (g : G) (w : List (Fin n × Bool)) :
    pair f h (chain f g w) = h (g * f (FreeGroup.mk w)) - h g := by
  induction w generalizing g with
  | nil =>
    simp [chain, pair_zero, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    rw [chain, pair_add, pair_single, ih, map_mk_cons, ← mul_assoc]
    rcases a with ⟨i, b⟩
    cases b
    · simp only [stepEdge, stepSign, stepVal, Bool.false_eq_true, ↓reduceIte, inv_mul_cancel_right]
      ring
    · simp only [stepEdge, stepSign, stepVal, ↓reduceIte]
      ring

private lemma pair_chainF_eq_zero (h : G → ℤ) (g : G) (r : FreeGroup (Fin n)) (hr : f r = 1) :
    pair f h (chainF f g r) = 0 := by
  unfold chainF
  rw [pair_chain, FreeGroup.mk_toWord, hr, mul_one, sub_self]

private def l1Norm (c : (G × Fin n) →₀ ℤ) : ℕ :=
  c.sum fun _ v => v.natAbs

omit [Group G] in
private lemma l1Norm_zero : l1Norm (n := n) (G := G) 0 = 0 := by
  simp [l1Norm]

omit [Group G] in
private lemma l1Norm_single (e : G × Fin n) (v : ℤ) :
    l1Norm (Finsupp.single e v) = v.natAbs := by
  simp [l1Norm]

omit [Group G] in
private lemma l1Norm_add_le (c₁ c₂ : (G × Fin n) →₀ ℤ) :
    l1Norm (c₁ + c₂) ≤ l1Norm c₁ + l1Norm c₂ := by
  classical
  unfold l1Norm
  have hsub : (c₁ + c₂).support ⊆ c₁.support ∪ c₂.support := Finsupp.support_add
  calc
    (c₁ + c₂).sum (fun _ v => v.natAbs)
      = ∑ e ∈ c₁.support ∪ c₂.support, (c₁ e + c₂ e).natAbs := by
        rw [Finsupp.sum]
        refine Finset.sum_subset hsub (fun e _ he => ?_)
        rw [Finsupp.notMem_support_iff] at he
        simpa [Finsupp.add_apply] using congrArg Int.natAbs he
    _ ≤ ∑ e ∈ c₁.support ∪ c₂.support, ((c₁ e).natAbs + (c₂ e).natAbs) := by
        exact Finset.sum_le_sum fun e _ => Int.natAbs_add_le _ _
    _ = (∑ e ∈ c₁.support ∪ c₂.support, (c₁ e).natAbs) +
          (∑ e ∈ c₁.support ∪ c₂.support, (c₂ e).natAbs) := Finset.sum_add_distrib
    _ = c₁.sum (fun _ v => v.natAbs) + c₂.sum (fun _ v => v.natAbs) := by
        congr 1
        · rw [Finsupp.sum]
          symm
          refine Finset.sum_subset Finset.subset_union_left (fun e _ he => ?_)
          rw [Finsupp.notMem_support_iff] at he
          simp [he]
        · rw [Finsupp.sum]
          symm
          refine Finset.sum_subset Finset.subset_union_right (fun e _ he => ?_)
          rw [Finsupp.notMem_support_iff] at he
          simp [he]

omit [Group G] in
private lemma l1Norm_list_sum_le (L : List ((G × Fin n) →₀ ℤ)) :
    l1Norm L.sum ≤ (L.map l1Norm).sum := by
  induction L with
  | nil => simp [l1Norm_zero]
  | cons c L ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (l1Norm_add_le c L.sum).trans (Nat.add_le_add_left ih _)

private lemma l1Norm_chain_le (g : G) (w : List (Fin n × Bool)) :
    l1Norm (chain f g w) ≤ w.length := by
  induction w generalizing g with
  | nil => simp [chain, l1Norm_zero]
  | cons a w ih =>
    rw [chain]
    have h1 := l1Norm_add_le (Finsupp.single (stepEdge f g a) (stepSign a))
      (chain f (g * stepVal f a) w)
    have h2 : (stepSign a).natAbs = 1 := by
      rcases a with ⟨_, b⟩
      cases b <;> rfl
    rw [l1Norm_single, h2] at h1
    have h3 := ih (g * stepVal f a)
    simp only [List.length_cons]
    omega

omit [Group G] in
private lemma l1Norm_filter_le (P : G × Fin n → Prop) [DecidablePred P]
    (c : (G × Fin n) →₀ ℤ) :
    l1Norm (c.filter P) ≤ l1Norm c := by
  unfold l1Norm
  rw [Finsupp.sum, Finsupp.sum]
  calc
    ∑ e ∈ (c.filter P).support, (c.filter P e).natAbs
      = ∑ e ∈ (c.filter P).support, (c e).natAbs := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finsupp.support_filter, Finset.mem_filter] at he
        rw [Finsupp.filter_apply_pos P c he.2]
    _ ≤ ∑ e ∈ c.support, (c e).natAbs := by
        refine Finset.sum_le_sum_of_subset ?_
        intro e he
        rw [Finsupp.mem_support_iff] at he ⊢
        intro hc
        apply he
        rw [Finsupp.filter_apply, hc, ite_self]

private lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∑ e ∈ s, g e).natAbs ≤ ∑ e ∈ s, (g e).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_pair_le_l1Norm (h : G → ℤ)
    (hlip : ∀ e : G × Fin n, (h (e.1 * f (FreeGroup.of e.2)) - h e.1).natAbs ≤ 1)
    (c : (G × Fin n) →₀ ℤ) :
    (pair f h c).natAbs ≤ l1Norm c := by
  unfold pair l1Norm
  rw [Finsupp.sum, Finsupp.sum]
  calc
    (∑ e ∈ c.support, c e * (h (e.1 * f (FreeGroup.of e.2)) - h e.1)).natAbs
      ≤ ∑ e ∈ c.support, (c e * (h (e.1 * f (FreeGroup.of e.2)) - h e.1)).natAbs :=
        natAbs_finset_sum_le _ _
    _ ≤ ∑ e ∈ c.support, (c e).natAbs := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Int.natAbs_mul]
        calc
          (c e).natAbs * (h (e.1 * f (FreeGroup.of e.2)) - h e.1).natAbs
            ≤ (c e).natAbs * 1 := Nat.mul_le_mul_left _ (hlip e)
          _ = (c e).natAbs := Nat.mul_one _

omit [Group G] in
private lemma filter_list_sum (P : G × Fin n → Prop) [DecidablePred P]
    (L : List ((G × Fin n) →₀ ℤ)) :
    L.sum.filter P = (L.map fun c => c.filter P).sum := by
  induction L with
  | nil => simp [Finsupp.filter_zero]
  | cons c L ih => simp [Finsupp.filter_add, ih]

private lemma stepEdge_endpoints (g : G) (a : Fin n × Bool) :
    ((stepEdge f g a).1 = g ∧ (stepEdge f g a).1 * f (FreeGroup.of (stepEdge f g a).2) = g * stepVal f a) ∨
    ((stepEdge f g a).1 = g * stepVal f a ∧ (stepEdge f g a).1 * f (FreeGroup.of (stepEdge f g a).2) = g) := by
  rcases a with ⟨i, b⟩
  cases b
  · right
    simp [stepEdge, stepVal]
  · left
    simp [stepEdge, stepVal]

private lemma chain_filter_zero_of_forall (P : G × Fin n → Prop) [DecidablePred P]
    (g : G) (w : List (Fin n × Bool))
    (h : ∀ k (hk : k < w.length), ¬ P (stepEdge f (walkAt f g w k) (w[k]'hk))) :
    (chain f g w).filter P = 0 := by
  induction w generalizing g with
  | nil => simp [chain, Finsupp.filter_zero]
  | cons a w ih =>
    rw [chain, Finsupp.filter_add]
    have h0 : ¬ P (stepEdge f g a) := by
      have := h 0 (Nat.zero_lt_succ _)
      simpa [walkAt_zero] using this
    rw [Finsupp.filter_single_of_neg P h0, zero_add]
    apply ih
    intro k hk
    have := h (k + 1) (Nat.succ_lt_succ hk)
    simpa [walkAt_cons_succ] using this

private lemma chain_filter_eq_self_of_forall (P : G × Fin n → Prop) [DecidablePred P]
    (g : G) (w : List (Fin n × Bool))
    (h : ∀ k (hk : k < w.length), P (stepEdge f (walkAt f g w k) (w[k]'hk))) :
    (chain f g w).filter P = chain f g w := by
  induction w generalizing g with
  | nil => simp [chain, Finsupp.filter_zero]
  | cons a w ih =>
    rw [chain, Finsupp.filter_add]
    have h0 : P (stepEdge f g a) := by
      have := h 0 (Nat.zero_lt_succ _)
      simpa [walkAt_zero] using this
    rw [Finsupp.filter_single_of_pos P h0]
    congr 1
    apply ih
    intro k hk
    have := h (k + 1) (Nat.succ_lt_succ hk)
    simpa [walkAt_cons_succ] using this

private lemma sum_odd_eq_sq (K : ℕ) :
    (∑ k ∈ Finset.range K, (2 * k + 1)) = K * K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma quad_bound_of_wide_loop (hf : Function.Surjective f)
    {R : Set (FreeGroup (Fin n))} {C M : ℕ}
    (hM_pos : 1 ≤ M)
    (hR_one : ∀ r ∈ R, f r = 1)
    (hR_len : ∀ r ∈ R, r.toWord.length ≤ M)
    (hDehn : ∀ l : List (Fin n × Bool), f (FreeGroup.mk l) = 1 →
      ∃ L : List (FreeGroup (Fin n) × FreeGroup (Fin n)),
        L.length ≤ C * l.length ∧
        (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧
        FreeGroup.mk l = (L.map fun (u, r) => u * r * u⁻¹).prod)
    {u v : G} {σ τ : List (Fin n × Bool)} {i0 D : ℕ}
    (hσ : IsGeod f u v σ) (hi0 : i0 ≤ σ.length)
    (hD_left : D ≤ i0) (hD_right : D ≤ σ.length - i0)
    (hτ_end : v * f (FreeGroup.mk τ) = u)
    (hτ_far : ∀ j ≤ τ.length, D ≤ dist f (walkAt f u σ i0) (walkAt f v τ j))
    (hlen : σ.length + τ.length ≤ 38 * D) :
    D ≤ 76 * C * M * M + 4 * M := by
  classical
  let p := walkAt f u σ i0
  have hloop_one : f (FreeGroup.mk (σ ++ τ)) = 1 := by
    rw [map_mk_append]
    have hv : u * f (FreeGroup.mk σ) = v := hσ.1
    have h1 : u * (f (FreeGroup.mk σ) * f (FreeGroup.mk τ)) = u * 1 := by
      rw [← mul_assoc, hv, hτ_end, mul_one]
    exact mul_left_cancel h1
  obtain ⟨L, hL_len, hL_rel, hL_prod⟩ := hDehn (σ ++ τ) hloop_one
  have hL_one : ∀ q ∈ L, f q.2 = 1 := by
    intro q hq
    rcases hL_rel q hq with h1 | h2
    · exact hR_one q.2 h1
    · have := hR_one q.2⁻¹ h2
      rw [map_inv, inv_eq_one] at this
      exact this
  have hL_word : ∀ q ∈ L, q.2.toWord.length ≤ M := by
    intro q hq
    rcases hL_rel q hq with h1 | h2
    · exact hR_len q.2 h1
    · have := hR_len q.2⁻¹ h2
      rwa [FreeGroup.toWord_inv, FreeGroup.invRev_length] at this
  have hstokes : chain f u (σ ++ τ) = (L.map fun q => chainF f (u * f q.1) q.2).sum :=
    chain_eq_sum_of_prod_conj f u (σ ++ τ) L hL_prod hL_one
  let cellsLe (r : ℕ) := L.filter (fun q => decide (dist f p (u * f q.1) ≤ r))
  let cnt (r : ℕ) := (cellsLe r).length
  let S (r : ℕ) (e : G × Fin n) : Prop :=
    dist f p e.1 ≤ r - M ∧ dist f p (e.1 * f (FreeGroup.of e.2)) ≤ r - M
  have hstep_bound : ∀ r : ℕ, 2 * M ≤ r → r < D →
      2 * (r - M) ≤ M * (cnt r - cnt (r - 2 * M)) := by
    intro r hr_lo hr_hi
    let Zr : (G × Fin n) →₀ ℤ := ((cellsLe r).map fun q => chainF f (u * f q.1) q.2).sum
    let m := r - M
    have hm_def : m = r - M := rfl
    have hm_lt : m < D := by omega
    have hZ_S : Zr.filter (S r) = (chain f u (σ ++ τ)).filter (S r) := by
      rw [hstokes, filter_list_sum, filter_list_sum]
      have hcell_out : ∀ q ∈ L, ¬ dist f p (u * f q.1) ≤ r →
          (chainF f (u * f q.1) q.2).filter (S r) = 0 := by
        intro q hq hout
        unfold chainF
        apply chain_filter_zero_of_forall
        intro k hk hS
        have hstep_d : dist f (u * f q.1) (walkAt f (u * f q.1) q.2.toWord k) ≤ M := by
          have := dist_walkAt_le f (u * f q.1) q.2.toWord (Nat.zero_le k) (Nat.le_of_lt hk)
          rw [walkAt_zero] at this
          exact this.trans ((Nat.le_of_lt hk).trans (hL_word q hq))
        have hstep_d1 : dist f (u * f q.1) (walkAt f (u * f q.1) q.2.toWord (k + 1)) ≤ M := by
          have := dist_walkAt_le f (u * f q.1) q.2.toWord (Nat.zero_le (k + 1))
            (Nat.succ_le_of_lt hk)
          rw [walkAt_zero] at this
          exact this.trans ((Nat.succ_le_of_lt hk).trans (hL_word q hq))
        have hend := stepEdge_endpoints f (walkAt f (u * f q.1) q.2.toWord k) (q.2.toWord[k]'hk)
        rw [← walkAt_succ f (u * f q.1) q.2.toWord k hk] at hend
        have htri := dist_triangle f hf p (walkAt f (u * f q.1) q.2.toWord k) (u * f q.1)
        have hsym := dist_symm f hf (u * f q.1) (walkAt f (u * f q.1) q.2.toWord k)
        rcases hend with ⟨he1, _⟩ | ⟨_, he2⟩
        · have h1 := hS.1
          rw [he1] at h1
          omega
        · have h2 := hS.2
          rw [he2] at h2
          omega
      have hfilt_eq : ∀ (xs : List (FreeGroup (Fin n) × FreeGroup (Fin n))),
          (∀ q ∈ xs, ¬ dist f p (u * f q.1) ≤ r → (chainF f (u * f q.1) q.2).filter (S r) = 0) →
          (((xs.filter fun q => decide (dist f p (u * f q.1) ≤ r)).map
              fun q => chainF f (u * f q.1) q.2).map fun c => c.filter (S r)).sum =
            ((xs.map fun q => chainF f (u * f q.1) q.2).map fun c => c.filter (S r)).sum := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons q xs ih =>
          have ih' := ih fun q' hq' => hxs q' (List.mem_cons_of_mem _ hq')
          by_cases hq : dist f p (u * f q.1) ≤ r
          · simp only [List.filter_cons, decide_eq_true hq, ↓reduceIte, List.map_cons,
              List.sum_cons, ih']
          · simp only [List.filter_cons, decide_eq_false hq, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons, hxs q List.mem_cons_self hq, zero_add, ih']
      exact hfilt_eq L hcell_out
    have hτ_zero : (chain f v τ).filter (S r) = 0 := by
      apply chain_filter_zero_of_forall
      intro k hk hS
      have hend := stepEdge_endpoints f (walkAt f v τ k) (τ[k]'hk)
      rw [← walkAt_succ f v τ k hk] at hend
      have hfar : D ≤ dist f p (walkAt f v τ k) := hτ_far k (Nat.le_of_lt hk)
      rcases hend with ⟨he1, _⟩ | ⟨_, he2⟩
      · have h1 := hS.1
        rw [he1] at h1
        omega
      · have h2 := hS.2
        rw [he2] at h2
        omega
    have hσ_mid :
        (chain f u σ).filter (S r) =
          chain f (walkAt f u σ (i0 - m)) ((σ.drop (i0 - m)).take (2 * m)) := by
      let σL := σ.take (i0 - m)
      let σM := (σ.drop (i0 - m)).take (2 * m)
      let σR := σ.drop (i0 + m)
      have hsplit : σ = σL ++ σM ++ σR := by
        have h1 : σL ++ σ.drop (i0 - m) = σ := List.take_append_drop _ _
        have h2 : σM ++ (σ.drop (i0 - m)).drop (2 * m) = σ.drop (i0 - m) :=
          List.take_append_drop _ _
        have h3 : (σ.drop (i0 - m)).drop (2 * m) = σR := by
          rw [List.drop_drop]
          congr 1
          omega
        rw [List.append_assoc, ← h3, h2, h1]
      have hσL_len : σL.length = i0 - m := by
        rw [List.length_take]
        omega
      have hσM_len : σM.length = 2 * m := by
        rw [List.length_take, List.length_drop]
        omega
      have hwalkL : u * f (FreeGroup.mk σL) = walkAt f u σ (i0 - m) := rfl
      have hwalkM : u * f (FreeGroup.mk (σL ++ σM)) = walkAt f u σ (i0 + m) := by
        rw [map_mk_append, ← mul_assoc, hwalkL]
        have := walkAt_subword f u σ (i := i0 - m) (j := i0 + m) (t := 2 * m)
          (by omega) (by omega) (by omega)
        have hsub : i0 + m - (i0 - m) = 2 * m := by omega
        have hadd : i0 - m + 2 * m = i0 + m := by omega
        rw [hsub, hadd] at this
        change walkAt f u σ (i0 - m) * f (FreeGroup.mk σM) = walkAt f u σ (i0 + m)
        rw [← walkAt_length f (walkAt f u σ (i0 - m)) σM, hσM_len]
        exact this
      conv_lhs => rw [hsplit]
      rw [chain_append, chain_append, Finsupp.filter_add, Finsupp.filter_add, hwalkL, hwalkM]
      have hL_zero : (chain f u σL).filter (S r) = 0 := by
        apply chain_filter_zero_of_forall
        intro k hk hS
        have hk' : k < i0 - m := by omega
        have hwk : walkAt f u σL k = walkAt f u σ k := by
          unfold walkAt σL
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hwk1 : walkAt f u σL (k + 1) = walkAt f u σ (k + 1) := by
          unfold walkAt σL
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hend := stepEdge_endpoints f (walkAt f u σL k) (σL[k]'hk)
        rw [← walkAt_succ f u σL k hk, hwk, hwk1] at hend
        rw [hwk] at hS
        have hd := hσ.dist_walkAt_abs f hf hi0 (show k ≤ σ.length by omega)
        have hdp : dist f p (walkAt f u σ k) = i0 - k := by
          simpa [p, show ¬ i0 ≤ k by omega] using hd
        rcases hend with ⟨he1, _⟩ | ⟨_, he2⟩
        · have h1 := hS.1
          rw [he1, hdp] at h1
          omega
        · have h2 := hS.2
          rw [he2, hdp] at h2
          omega
      have hR_zero : (chain f (walkAt f u σ (i0 + m)) σR).filter (S r) = 0 := by
        apply chain_filter_zero_of_forall
        intro k hk hS
        have hklen : i0 + m + k + 1 ≤ σ.length := by
          rw [List.length_drop] at hk
          omega
        have hwk : walkAt f (walkAt f u σ (i0 + m)) σR k = walkAt f u σ (i0 + m + k) := by
          have := walkAt_append_right f u (σ.take (i0 + m)) σR k
          rw [List.take_append_drop] at this
          have htlen : (σ.take (i0 + m)).length = i0 + m := by
            rw [List.length_take]; omega
          rw [htlen] at this
          exact this.symm
        have hwk1 : walkAt f (walkAt f u σ (i0 + m)) σR (k + 1) =
            walkAt f u σ (i0 + m + k + 1) := by
          have := walkAt_append_right f u (σ.take (i0 + m)) σR (k + 1)
          rw [List.take_append_drop] at this
          have htlen : (σ.take (i0 + m)).length = i0 + m := by
            rw [List.length_take]; omega
          rw [htlen, ← Nat.add_assoc] at this
          exact this.symm
        have hend := stepEdge_endpoints f (walkAt f (walkAt f u σ (i0 + m)) σR k) (σR[k]'hk)
        rw [← walkAt_succ f _ σR k hk, hwk, hwk1] at hend
        rw [hwk] at hS
        have hd := hσ.dist_walkAt_abs f hf hi0 hklen
        have hdp : dist f p (walkAt f u σ (i0 + m + k + 1)) = m + k + 1 := by
          have : dist f p (walkAt f u σ (i0 + m + k + 1)) = i0 + m + k + 1 - i0 := by
            simpa [p, show i0 ≤ i0 + m + k + 1 by omega] using hd
          omega
        rcases hend with ⟨_, he2⟩ | ⟨he1, _⟩
        · have h2 := hS.2
          rw [he2, hdp] at h2
          omega
        · have h1 := hS.1
          rw [he1, hdp] at h1
          omega
      have hM_all : (chain f (walkAt f u σ (i0 - m)) σM).filter (S r) =
          chain f (walkAt f u σ (i0 - m)) σM := by
        apply chain_filter_eq_self_of_forall
        intro k hk
        have hwk : walkAt f (walkAt f u σ (i0 - m)) σM k = walkAt f u σ (i0 - m + k) := by
          have := walkAt_subword f u σ (i := i0 - m) (j := i0 + m) (t := k)
            (by omega) (by omega) (by omega)
          have hsub : i0 + m - (i0 - m) = 2 * m := by omega
          simpa [σM, hsub] using this
        have hwk1 : walkAt f (walkAt f u σ (i0 - m)) σM (k + 1) =
            walkAt f u σ (i0 - m + (k + 1)) := by
          have := walkAt_subword f u σ (i := i0 - m) (j := i0 + m) (t := k + 1)
            (by omega) (by omega) (by omega)
          have hsub : i0 + m - (i0 - m) = 2 * m := by omega
          simpa [σM, hsub] using this
        have hd0 : dist f p (walkAt f u σ (i0 - m + k)) ≤ m := by
          have := hσ.dist_walkAt_abs f hf hi0 (show i0 - m + k ≤ σ.length by omega)
          change dist f p (walkAt f u σ (i0 - m + k)) ≤ m
          rw [this]
          split_ifs <;> omega
        have hd1 : dist f p (walkAt f u σ (i0 - m + (k + 1))) ≤ m := by
          have := hσ.dist_walkAt_abs f hf hi0 (show i0 - m + (k + 1) ≤ σ.length by omega)
          change dist f p (walkAt f u σ (i0 - m + (k + 1))) ≤ m
          rw [this]
          split_ifs <;> omega
        have hend := stepEdge_endpoints f (walkAt f (walkAt f u σ (i0 - m)) σM k) (σM[k]'hk)
        rw [← walkAt_succ f _ σM k hk, hwk, hwk1] at hend
        dsimp only [S]
        rw [hwk]
        rcases hend with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · exact ⟨by rwa [he1], by rwa [he2]⟩
        · exact ⟨by rwa [he1], by rwa [he2]⟩
      rw [hL_zero, hR_zero, hM_all, zero_add, add_zero]
    have hZ_S_eq : Zr.filter (S r) =
        chain f (walkAt f u σ (i0 - m)) ((σ.drop (i0 - m)).take (2 * m)) := by
      rw [hZ_S, chain_append, hσ.1, Finsupp.filter_add, hτ_zero, add_zero, hσ_mid]
    let a_pt := walkAt f u σ (i0 - m)
    let hfun : G → ℤ := fun x => (dist f a_pt x : ℤ)
    have hlip : ∀ e : G × Fin n, (hfun (e.1 * f (FreeGroup.of e.2)) - hfun e.1).natAbs ≤ 1 := by
      intro e
      have h1 := dist_triangle f hf a_pt e.1 (e.1 * f (FreeGroup.of e.2))
      have h2 := dist_triangle f hf a_pt (e.1 * f (FreeGroup.of e.2)) e.1
      have hstep1 := dist_mul_of_le f e.1 e.2
      have hstep2 : dist f (e.1 * f (FreeGroup.of e.2)) e.1 ≤ 1 := by
        rw [dist_symm f hf]
        exact hstep1
      dsimp only [hfun]
      omega
    have hpair_Z : pair f hfun Zr = 0 := by
      dsimp only [Zr]
      rw [pair_list_sum]
      have hzero : ∀ c ∈ ((cellsLe r).map fun q => chainF f (u * f q.1) q.2).map (pair f hfun),
          c = 0 := by
        intro c hc
        rw [List.mem_map] at hc
        obtain ⟨c0, hc0, rfl⟩ := hc
        rw [List.mem_map] at hc0
        obtain ⟨q, hq, rfl⟩ := hc0
        have hqL : q ∈ L := (List.mem_filter.mp hq).1
        exact pair_chainF_eq_zero f hfun (u * f q.1) q.2 (hL_one q hqL)
      exact List.sum_eq_zero hzero
    have hpair_S : pair f hfun (Zr.filter (S r)) = (2 * m : ℤ) := by
      rw [hZ_S_eq, pair_chain]
      have hend : walkAt f u σ (i0 - m) * f (FreeGroup.mk ((σ.drop (i0 - m)).take (2 * m))) =
          walkAt f u σ (i0 + m) := by
        have := walkAt_subword f u σ (i := i0 - m) (j := i0 + m) (t := 2 * m)
          (by omega) (by omega) (by omega)
        have hsub : i0 + m - (i0 - m) = 2 * m := by omega
        have hadd : i0 - m + 2 * m = i0 + m := by omega
        have hlenM : ((σ.drop (i0 - m)).take (2 * m)).length = 2 * m := by
          rw [List.length_take, List.length_drop]; omega
        rw [hsub, hadd] at this
        rw [← walkAt_length f (walkAt f u σ (i0 - m)) ((σ.drop (i0 - m)).take (2 * m)), hlenM]
        exact this
      rw [hend]
      dsimp only [hfun, a_pt]
      rw [dist_self, hσ.dist_walkAt f hf (by omega) (by omega)]
      have : i0 + m - (i0 - m) = 2 * m := by omega
      rw [this]
      push_cast
      omega
    have hpair_notS : (pair f hfun (Zr.filter (fun e => ¬ S r e))).natAbs = 2 * m := by
      have hsum : pair f hfun (Zr.filter (S r)) + pair f hfun (Zr.filter (fun e => ¬ S r e)) = 0 := by
        rw [← pair_add, Finsupp.filter_add_filter_not, hpair_Z]
      rw [hpair_S] at hsum
      have heq : pair f hfun (Zr.filter (fun e => ¬ S r e)) = -(2 * m : ℤ) := by omega
      rw [heq, Int.natAbs_neg]
      norm_cast
    have hlow : 2 * m ≤ l1Norm (Zr.filter (fun e => ¬ S r e)) := by
      rw [← hpair_notS]
      exact natAbs_pair_le_l1Norm f hfun hlip _
    have hhigh : l1Norm (Zr.filter (fun e => ¬ S r e)) ≤ M * (cnt r - cnt (r - 2 * M)) := by
      let ringCells := (cellsLe r).filter (fun q => decide (¬ dist f p (u * f q.1) ≤ r - 2 * M))
      have hcell_in : ∀ q ∈ cellsLe r, dist f p (u * f q.1) ≤ r - 2 * M →
          (chainF f (u * f q.1) q.2).filter (fun e => ¬ S r e) = 0 := by
        intro q hq hin
        have hqL : q ∈ L := (List.mem_filter.mp hq).1
        unfold chainF
        apply chain_filter_zero_of_forall
        intro k hk hnotS
        apply hnotS
        have hstep_d : dist f (u * f q.1) (walkAt f (u * f q.1) q.2.toWord k) ≤ M := by
          have := dist_walkAt_le f (u * f q.1) q.2.toWord (Nat.zero_le k) (Nat.le_of_lt hk)
          rw [walkAt_zero] at this
          exact this.trans ((Nat.le_of_lt hk).trans (hL_word q hqL))
        have hstep_d1 : dist f (u * f q.1) (walkAt f (u * f q.1) q.2.toWord (k + 1)) ≤ M := by
          have := dist_walkAt_le f (u * f q.1) q.2.toWord (Nat.zero_le (k + 1))
            (Nat.succ_le_of_lt hk)
          rw [walkAt_zero] at this
          exact this.trans ((Nat.succ_le_of_lt hk).trans (hL_word q hqL))
        have htri0 := dist_triangle f hf p (u * f q.1) (walkAt f (u * f q.1) q.2.toWord k)
        have htri1 := dist_triangle f hf p (u * f q.1) (walkAt f (u * f q.1) q.2.toWord (k + 1))
        have hend := stepEdge_endpoints f (walkAt f (u * f q.1) q.2.toWord k) (q.2.toWord[k]'hk)
        rw [← walkAt_succ f (u * f q.1) q.2.toWord k hk] at hend
        rcases hend with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · exact ⟨by rw [he1]; omega, by rw [he2]; omega⟩
        · exact ⟨by rw [he1]; omega, by rw [he2]; omega⟩
      have hfilt_ring :
          Zr.filter (fun e => ¬ S r e) =
            (ringCells.map fun q => (chainF f (u * f q.1) q.2).filter (fun e => ¬ S r e)).sum := by
        dsimp only [Zr, ringCells]
        rw [filter_list_sum]
        have haux : ∀ (xs : List (FreeGroup (Fin n) × FreeGroup (Fin n))),
            (∀ q ∈ xs, dist f p (u * f q.1) ≤ r - 2 * M →
              (chainF f (u * f q.1) q.2).filter (fun e => ¬ S r e) = 0) →
            ((xs.map fun q => chainF f (u * f q.1) q.2).map
                fun c => c.filter (fun e => ¬ S r e)).sum =
              ((xs.filter fun q => decide (¬ dist f p (u * f q.1) ≤ r - 2 * M)).map
                fun q => (chainF f (u * f q.1) q.2).filter (fun e => ¬ S r e)).sum := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons q xs ih =>
            have ih' := ih fun q' hq' => hxs q' (List.mem_cons_of_mem _ hq')
            by_cases hq : dist f p (u * f q.1) ≤ r - 2 * M
            · simp only [List.filter_cons, decide_eq_false (not_not.mpr hq), Bool.false_eq_true,
                ↓reduceIte, List.map_cons, List.sum_cons, hxs q List.mem_cons_self hq, zero_add,
                ih']
            · simp only [List.filter_cons, decide_eq_true hq, ↓reduceIte, List.map_cons,
                List.sum_cons, ih']
        exact haux (cellsLe r) hcell_in
      have hring_len : ringCells.length = cnt r - cnt (r - 2 * M) := by
        have hpart : ∀ (xs : List (FreeGroup (Fin n) × FreeGroup (Fin n))),
            (xs.filter (fun q => decide (dist f p (u * f q.1) ≤ r))).length =
              ((xs.filter (fun q => decide (dist f p (u * f q.1) ≤ r))).filter
                  (fun q => decide (¬ dist f p (u * f q.1) ≤ r - 2 * M))).length +
                (xs.filter (fun q => decide (dist f p (u * f q.1) ≤ r - 2 * M))).length := by
          intro xs
          induction xs with
          | nil => simp
          | cons q xs ih =>
            by_cases h1 : dist f p (u * f q.1) ≤ r
            · by_cases h2 : dist f p (u * f q.1) ≤ r - 2 * M
              · simp only [List.filter_cons, decide_eq_true h1, decide_eq_true h2,
                  decide_eq_false (not_not.mpr h2), Bool.false_eq_true, ↓reduceIte,
                  List.length_cons]
                omega
              · simp only [List.filter_cons, decide_eq_true h1, decide_eq_false h2,
                  decide_eq_true h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                omega
            · have h2 : ¬ dist f p (u * f q.1) ≤ r - 2 * M := by omega
              simp only [List.filter_cons, decide_eq_false h1, decide_eq_false h2,
                Bool.false_eq_true, ↓reduceIte]
              exact ih
        have := hpart L
        dsimp only [ringCells, cnt, cellsLe]
        omega
      rw [hfilt_ring]
      calc
        l1Norm (ringCells.map fun q => (chainF f (u * f q.1) q.2).filter (fun e => ¬ S r e)).sum
          ≤ ((ringCells.map fun q =>
                (chainF f (u * f q.1) q.2).filter (fun e => ¬ S r e)).map l1Norm).sum :=
            l1Norm_list_sum_le _
        _ ≤ (ringCells.map fun _ => M).sum := by
            rw [List.map_map]
            have hle_sum : ∀ (xs : List (FreeGroup (Fin n) × FreeGroup (Fin n))),
                (∀ q ∈ xs, l1Norm ((chainF f (u * f q.1) q.2).filter (fun e => ¬ S r e)) ≤ M) →
                (xs.map fun q => l1Norm ((chainF f (u * f q.1) q.2).filter (fun e => ¬ S r e))).sum ≤
                  (xs.map fun _ => M).sum := by
              intro xs hxs
              induction xs with
              | nil => simp
              | cons q xs ih =>
                simp only [List.map_cons, List.sum_cons]
                exact Nat.add_le_add (hxs q List.mem_cons_self)
                  (ih fun q' hq' => hxs q' (List.mem_cons_of_mem _ hq'))
            apply hle_sum
            intro q hq
            have hqL : q ∈ L := (List.mem_filter.mp (List.mem_filter.mp hq).1).1
            exact (l1Norm_filter_le _ _).trans ((l1Norm_chain_le f _ _).trans (hL_word q hqL))
        _ = M * ringCells.length := by
            rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
        _ = M * (cnt r - cnt (r - 2 * M)) := by rw [hring_len]
    exact hlow.trans hhigh
  by_contra hD_big
  push Not at hD_big
  let K := (D - 1) / (2 * M)
  have hK_def : K = (D - 1) / (2 * M) := rfl
  have hcnt_mono : ∀ a b : ℕ, a ≤ b → cnt a ≤ cnt b := by
    intro a b hab
    dsimp only [cnt, cellsLe]
    have haux : ∀ (xs : List (FreeGroup (Fin n) × FreeGroup (Fin n))),
        (xs.filter fun q => decide (dist f p (u * f q.1) ≤ a)).length ≤
          (xs.filter fun q => decide (dist f p (u * f q.1) ≤ b)).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons q xs ih =>
        by_cases ha : dist f p (u * f q.1) ≤ a
        · have hb : dist f p (u * f q.1) ≤ b := ha.trans hab
          simp [ha, hb, ih]
        · by_cases hb : dist f p (u * f q.1) ≤ b
          · simp [ha, hb]; omega
          · simp [ha, hb, ih]
    exact haux L
  have htele : ∀ j : ℕ, j ≤ K → 2 * j * j ≤ cnt (2 * M * j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ K := Nat.le_of_succ_le hj
      have hih := ih hj_le
      have hr_lo : 2 * M ≤ 2 * M * (j + 1) := by nlinarith
      have hr_hi : 2 * M * (j + 1) < D := by
        have h1 : 2 * M * K ≤ D - 1 := Nat.mul_div_le (D - 1) (2 * M)
        have h2 : 2 * M * (j + 1) ≤ 2 * M * K := Nat.mul_le_mul_left (2 * M) hj
        omega
      have hstep := hstep_bound (2 * M * (j + 1)) hr_lo hr_hi
      have hsub1 : 2 * M * (j + 1) - 2 * M = 2 * M * j := by
        have : 2 * M * (j + 1) = 2 * M * j + 2 * M := by ring
        omega
      have hsub2 : 2 * M * (j + 1) - M = M * (2 * j + 1) := by
        have : 2 * M * (j + 1) = M * (2 * j + 1) + M := by ring
        omega
      rw [hsub1, hsub2] at hstep
      have hcancel : 2 * (2 * j + 1) ≤ cnt (2 * M * (j + 1)) - cnt (2 * M * j) := by
        have hmul : M * (2 * (2 * j + 1)) ≤ M * (cnt (2 * M * (j + 1)) - cnt (2 * M * j)) := by
          calc
            M * (2 * (2 * j + 1)) = 2 * (M * (2 * j + 1)) := by ring
            _ ≤ M * (cnt (2 * M * (j + 1)) - cnt (2 * M * j)) := hstep
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      have hmono : cnt (2 * M * j) ≤ cnt (2 * M * (j + 1)) := hcnt_mono _ _ (by nlinarith)
      have hsq : 2 * (j + 1) * (j + 1) = 2 * j * j + 2 * (2 * j + 1) := by ring
      omega
  have hK_low : 2 * K * K ≤ L.length := by
    calc
      2 * K * K ≤ cnt (2 * M * K) := htele K le_rfl
      _ ≤ L.length := List.length_filter_le _ _
  have hL_upper : L.length ≤ 38 * C * D := by
    calc
      L.length ≤ C * (σ ++ τ).length := hL_len
      _ = C * (σ.length + τ.length) := by rw [List.length_append]
      _ ≤ C * (38 * D) := Nat.mul_le_mul_left C hlen
      _ = 38 * C * D := by ring
  have hbound : 2 * K * K ≤ 38 * C * D := hK_low.trans hL_upper
  have h2MK : D ≤ 2 * M * K + 2 * M := by
    have hmod := Nat.div_add_mod (D - 1) (2 * M)
    rw [← hK_def] at hmod
    have hlt := Nat.mod_lt (D - 1) (show 0 < 2 * M by omega)
    omega
  have h2MK_sub : D - 2 * M ≤ 2 * M * K := by omega
  have hsq1 : (D - 2 * M) * (D - 2 * M) ≤ (2 * M * K) * (2 * M * K) :=
    Nat.mul_le_mul h2MK_sub h2MK_sub
  have hsq2 : 2 * ((2 * M * K) * (2 * M * K)) = 4 * M * M * (2 * K * K) := by ring
  have hsq3 : 2 * ((D - 2 * M) * (D - 2 * M)) ≤ 4 * M * M * (38 * C * D) := by
    calc
      2 * ((D - 2 * M) * (D - 2 * M)) ≤ 2 * ((2 * M * K) * (2 * M * K)) :=
        Nat.mul_le_mul_left 2 hsq1
      _ = 4 * M * M * (2 * K * K) := hsq2
      _ ≤ 4 * M * M * (38 * C * D) := Nat.mul_le_mul_left _ hbound
  have hD_ge : 2 * M ≤ D := by
    have : 0 ≤ 76 * C * M * M := Nat.zero_le _
    omega
  have hD_cast : ((D : ℤ) - 2 * (M : ℤ)) * ((D : ℤ) - 2 * (M : ℤ)) ≤
      76 * (C : ℤ) * (M : ℤ) * (M : ℤ) * (D : ℤ) := by
    have hsub_cast : ((D - 2 * M : ℕ) : ℤ) = (D : ℤ) - 2 * (M : ℤ) :=
      Nat.cast_sub hD_ge
    have h3z : (2 : ℤ) * (((D - 2 * M : ℕ) : ℤ) * ((D - 2 * M : ℕ) : ℤ)) ≤
        4 * (M : ℤ) * (M : ℤ) * (38 * (C : ℤ) * (D : ℤ)) := by
      exact_mod_cast hsq3
    rw [hsub_cast] at h3z
    linarith
  have hD_big_z : 76 * (C : ℤ) * (M : ℤ) * (M : ℤ) + 4 * (M : ℤ) < (D : ℤ) := by
    exact_mod_cast hD_big
  have hM_z : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_pos
  nlinarith

end Chains

section ThickTriangles

variable {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G)

private noncomputable def distToWalk (q u : G) (w : List (Fin n × Bool)) : ℕ :=
  (Finset.range (w.length + 1)).inf' Finset.nonempty_range_add_one
    (fun j => dist f q (walkAt f u w j))

private lemma distToWalk_le (q u : G) (w : List (Fin n × Bool)) {j : ℕ} (hj : j ≤ w.length) :
    distToWalk f q u w ≤ dist f q (walkAt f u w j) :=
  Finset.inf'_le (f := fun j => dist f q (walkAt f u w j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private lemma exists_distToWalk (q u : G) (w : List (Fin n × Bool)) :
    ∃ j ≤ w.length, dist f q (walkAt f u w j) = distToWalk f q u w := by
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
    (fun j => dist f q (walkAt f u w j))
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), heq.symm⟩

private noncomputable def sideSlim (u1 : G) (w1 : List (Fin n × Bool))
    (u2 : G) (w2 : List (Fin n × Bool)) (u3 : G) (w3 : List (Fin n × Bool)) : ℕ :=
  (Finset.range (w1.length + 1)).sup' Finset.nonempty_range_add_one
    (fun i => min (distToWalk f (walkAt f u1 w1 i) u2 w2)
                  (distToWalk f (walkAt f u1 w1 i) u3 w3))

private lemma le_sideSlim (u1 : G) (w1 : List (Fin n × Bool))
    (u2 : G) (w2 : List (Fin n × Bool)) (u3 : G) (w3 : List (Fin n × Bool))
    {i : ℕ} (hi : i ≤ w1.length) :
    min (distToWalk f (walkAt f u1 w1 i) u2 w2) (distToWalk f (walkAt f u1 w1 i) u3 w3) ≤
      sideSlim f u1 w1 u2 w2 u3 w3 :=
  Finset.le_sup' (f := fun i => min (distToWalk f (walkAt f u1 w1 i) u2 w2)
      (distToWalk f (walkAt f u1 w1 i) u3 w3))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

private lemma exists_sideSlim (u1 : G) (w1 : List (Fin n × Bool))
    (u2 : G) (w2 : List (Fin n × Bool)) (u3 : G) (w3 : List (Fin n × Bool)) :
    ∃ i ≤ w1.length,
      min (distToWalk f (walkAt f u1 w1 i) u2 w2) (distToWalk f (walkAt f u1 w1 i) u3 w3) =
        sideSlim f u1 w1 u2 w2 u3 w3 := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun i => min (distToWalk f (walkAt f u1 w1 i) u2 w2)
                  (distToWalk f (walkAt f u1 w1 i) u3 w3))
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), heq.symm⟩

private lemma geod_between_far (hf : Function.Surjective f) {p a b : G}
    {w : List (Fin n × Bool)} (hg : IsGeod f a b w) {D : ℕ}
    (hpa : D + dist f a b ≤ dist f p a) :
    ∀ j ≤ w.length, D ≤ dist f p (walkAt f a w j) := by
  intro j hj
  have h1 := dist_triangle f hf p (walkAt f a w j) a
  have h2 : dist f (walkAt f a w j) a ≤ dist f a b := by
    rw [dist_symm f hf]
    have := dist_walkAt_le f a w (Nat.zero_le j) hj
    rw [walkAt_zero] at this
    exact this.trans (hj.trans (le_of_eq hg.2))
  omega

private lemma geod_subseg (hf : Function.Surjective f) {a b : G} {w : List (Fin n × Bool)}
    (hg : IsGeod f a b w) (i j : ℕ) (hi : i ≤ w.length) (hj : j ≤ w.length) :
    ∃ sub : List (Fin n × Bool),
      walkAt f a w i * f (FreeGroup.mk sub) = walkAt f a w j ∧
      sub.length = dist f (walkAt f a w i) (walkAt f a w j) ∧
      ∀ k ≤ sub.length, ∃ t ≤ w.length, walkAt f (walkAt f a w i) sub k = walkAt f a w t := by
  by_cases hij : i ≤ j
  · refine ⟨(w.drop i).take (j - i), ?_, ?_, ?_⟩
    · exact (hg.subword f hf hij hj).1
    · exact (hg.subword f hf hij hj).2
    · intro k hk
      have hlen : ((w.drop i).take (j - i)).length = j - i := by
        rw [List.length_take, List.length_drop]; omega
      rw [hlen] at hk
      exact ⟨i + k, by omega, walkAt_subword f a w hij hj hk⟩
  · have hji : j ≤ i := Nat.le_of_not_le hij
    let sub0 := (w.drop j).take (i - j)
    have hsub0 := hg.subword f hf hji hi
    have hinv := hsub0.invRev f hf
    refine ⟨FreeGroup.invRev sub0, hinv.1, hinv.2, ?_⟩
    intro k hk
    have hlen : sub0.length = i - j := by
      rw [List.length_take, List.length_drop]; omega
    rw [FreeGroup.invRev_length] at hk
    have h1 : walkAt f (walkAt f a w i) (FreeGroup.invRev sub0) k =
        walkAt f (walkAt f a w j) sub0 (sub0.length - k) := by
      have := walkAt_invRev f (walkAt f a w j) sub0 hk
      rwa [hsub0.1] at this
    rw [h1]
    exact ⟨j + (sub0.length - k), by omega,
      walkAt_subword f a w hji hi (by omega)⟩

private lemma concat_far {p a b : G} {w₁ w₂ : List (Fin n × Bool)} {D : ℕ}
    (hend : a * f (FreeGroup.mk w₁) = b)
    (h1 : ∀ j ≤ w₁.length, D ≤ dist f p (walkAt f a w₁ j))
    (h2 : ∀ j ≤ w₂.length, D ≤ dist f p (walkAt f b w₂ j)) :
    ∀ j ≤ (w₁ ++ w₂).length, D ≤ dist f p (walkAt f a (w₁ ++ w₂) j) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases hle : j ≤ w₁.length
  · rw [walkAt_append_left f a w₁ w₂ hle]
    exact h1 j hle
  · have hgt : w₁.length ≤ j := Nat.le_of_not_le hle
    have heq : j = w₁.length + (j - w₁.length) := by omega
    rw [heq, walkAt_append_right f a w₁ w₂ (j - w₁.length), hend]
    exact h2 (j - w₁.length) (by omega)

private lemma wide_loop_of_thick_triangle (hf : Function.Surjective f)
    {x y z : G} {g1 g2 g3 : List (Fin n × Bool)}
    (hg1 : IsGeod f x y g1) (hg2 : IsGeod f y z g2) (hg3 : IsGeod f z x g3)
    {pi D : ℕ} (hpi : pi ≤ g1.length) (hD_pos : 1 ≤ D)
    (hp2 : ∀ j ≤ g2.length, D ≤ dist f (walkAt f x g1 pi) (walkAt f y g2 j))
    (hp3 : ∀ j ≤ g3.length, D ≤ dist f (walkAt f x g1 pi) (walkAt f z g3 j))
    (hmax1 : ∀ i ≤ g1.length,
      (∃ j ≤ g2.length, dist f (walkAt f x g1 i) (walkAt f y g2 j) ≤ D) ∨
      (∃ j ≤ g3.length, dist f (walkAt f x g1 i) (walkAt f z g3 j) ≤ D))
    (hmax2 : ∀ i ≤ g2.length,
      (∃ j ≤ g3.length, dist f (walkAt f y g2 i) (walkAt f z g3 j) ≤ D) ∨
      (∃ j ≤ g1.length, dist f (walkAt f y g2 i) (walkAt f x g1 j) ≤ D))
    (hmax3 : ∀ i ≤ g3.length,
      (∃ j ≤ g1.length, dist f (walkAt f z g3 i) (walkAt f x g1 j) ≤ D) ∨
      (∃ j ≤ g2.length, dist f (walkAt f z g3 i) (walkAt f y g2 j) ≤ D)) :
    ∃ (u v : G) (σ τ : List (Fin n × Bool)) (i0 : ℕ),
      IsGeod f u v σ ∧ i0 ≤ σ.length ∧ D ≤ i0 ∧ D ≤ σ.length - i0 ∧
      v * f (FreeGroup.mk τ) = u ∧
      (∀ j ≤ τ.length, D ≤ dist f (walkAt f u σ i0) (walkAt f v τ j)) ∧
      σ.length + τ.length ≤ 38 * D := by
  let p := walkAt f x g1 pi
  have hpx : D ≤ pi := by
    have h1 := hp3 g3.length le_rfl
    rw [walkAt_length, hg3.1] at h1
    have h2 := hg1.dist_walkAt f hf (Nat.zero_le pi) hpi
    rw [walkAt_zero, dist_symm f hf] at h2
    omega
  have hpy : D ≤ g1.length - pi := by
    have h1 := hp2 0 (Nat.zero_le _)
    rw [walkAt_zero] at h1
    have h2 := hg1.dist_walkAt f hf hpi le_rfl
    rw [walkAt_length, hg1.1] at h2
    omega
  let ui := pi - 3 * D
  let vi := min g1.length (pi + 3 * D)
  let u := walkAt f x g1 ui
  let v := walkAt f x g1 vi
  have hui_le : ui ≤ pi := Nat.sub_le pi (3 * D)
  have hpi_le : pi ≤ vi := by omega
  have hvi_le : vi ≤ g1.length := Nat.min_le_left _ _
  have hpu_lo : D ≤ pi - ui := by omega
  have hpv_lo : D ≤ vi - pi := by omega
  have hpu_hi : pi - ui ≤ 3 * D := by omega
  have hpv_hi : vi - pi ≤ 3 * D := by omega
  have hdist_pu : dist f p u = pi - ui := by
    rw [dist_symm f hf]
    exact hg1.dist_walkAt f hf hui_le hpi
  have hdist_pv : dist f p v = vi - pi := hg1.dist_walkAt f hf hpi_le hvi_le
  have hdist_uv : dist f u v = vi - ui := hg1.dist_walkAt f hf (hui_le.trans hpi_le) hvi_le
  -- Choose u' on g3 or g2 with forced choice u' = x on g3 when ui = 0
  have hu_choice :
      (∃ j3 ≤ g3.length, dist f u (walkAt f z g3 j3) ≤ D ∧
        ∀ w, IsGeod f (walkAt f z g3 j3) u w → ∀ k ≤ w.length, D ≤ dist f p (walkAt f (walkAt f z g3 j3) w k)) ∨
      (ui > 0 ∧ ∃ j2 ≤ g2.length, dist f u (walkAt f y g2 j2) ≤ D ∧
        ∀ w, IsGeod f (walkAt f y g2 j2) u w → ∀ k ≤ w.length, D ≤ dist f p (walkAt f (walkAt f y g2 j2) w k)) := by
    by_cases hui0 : ui = 0
    · left
      refine ⟨g3.length, le_rfl, ?_, ?_⟩
      · rw [walkAt_length, hg3.1]
        have hu_eq : u = x := by simp [u, hui0, walkAt_zero]
        rw [hu_eq, dist_self]
        exact Nat.zero_le D
      · intro w hw k hk
        have hu_eq : u = x := by simp [u, hui0, walkAt_zero]
        have hw0 : w.length = 0 := by
          rw [hw.2, walkAt_length, hg3.1, hu_eq, dist_self]
        have hk0 : k = 0 := by omega
        rw [hk0, walkAt_zero]
        exact hp3 g3.length le_rfl
    · have hpu3 : pi - ui = 3 * D := by omega
      rcases hmax1 ui (hui_le.trans hpi) with ⟨j2, hj2, hd2⟩ | ⟨j3, hj3, hd3⟩
      · right
        have hd2' : dist f u (walkAt f y g2 j2) ≤ D := hd2
        refine ⟨by omega, j2, hj2, hd2', fun w hw k hk => ?_⟩
        have htri := dist_triangle f hf p (walkAt f (walkAt f y g2 j2) w k) u
        have hku : dist f (walkAt f (walkAt f y g2 j2) w k) u ≤ dist f u (walkAt f y g2 j2) := by
          have := dist_walkAt_le f (walkAt f y g2 j2) w hk le_rfl
          rw [walkAt_length, hw.1] at this
          have hlen : w.length = dist f (walkAt f y g2 j2) u := hw.2
          rw [dist_symm f hf] at hlen
          omega
        omega
      · left
        have hd3' : dist f u (walkAt f z g3 j3) ≤ D := hd3
        refine ⟨j3, hj3, hd3', fun w hw k hk => ?_⟩
        have htri := dist_triangle f hf p (walkAt f (walkAt f z g3 j3) w k) u
        have hku : dist f (walkAt f (walkAt f z g3 j3) w k) u ≤ dist f u (walkAt f z g3 j3) := by
          have := dist_walkAt_le f (walkAt f z g3 j3) w hk le_rfl
          rw [walkAt_length, hw.1] at this
          have hlen : w.length = dist f (walkAt f z g3 j3) u := hw.2
          rw [dist_symm f hf] at hlen
          omega
        omega
  -- Choose v' on g2 or g3 with forced choice v' = y on g2 when vi = g1.length
  have hv_choice :
      (∃ j2 ≤ g2.length, dist f v (walkAt f y g2 j2) ≤ D ∧
        ∀ w, IsGeod f v (walkAt f y g2 j2) w → ∀ k ≤ w.length, D ≤ dist f p (walkAt f v w k)) ∨
      (vi < g1.length ∧ ∃ j3 ≤ g3.length, dist f v (walkAt f z g3 j3) ≤ D ∧
        ∀ w, IsGeod f v (walkAt f z g3 j3) w → ∀ k ≤ w.length, D ≤ dist f p (walkAt f v w k)) := by
    by_cases hvi1 : vi = g1.length
    · left
      refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · rw [walkAt_zero]
        have hv_eq : v = y := by simp [v, hvi1, walkAt_length, hg1.1]
        rw [hv_eq, dist_self]
        exact Nat.zero_le D
      · intro w hw k hk
        have hv_eq : v = y := by simp [v, hvi1, walkAt_length, hg1.1]
        have hw0 : w.length = 0 := by
          rw [hw.2, walkAt_zero, hv_eq, dist_self]
        have hk0 : k = 0 := by omega
        rw [hk0, walkAt_zero, hv_eq]
        simpa [walkAt_zero] using hp2 0 (Nat.zero_le _)
    · have hpv3 : vi - pi = 3 * D := by omega
      rcases hmax1 vi hvi_le with ⟨j2, hj2, hd2⟩ | ⟨j3, hj3, hd3⟩
      · left
        have hd2' : dist f v (walkAt f y g2 j2) ≤ D := hd2
        refine ⟨j2, hj2, hd2', fun w hw k hk => ?_⟩
        exact geod_between_far f hf hw (by omega) k hk
      · right
        have hd3' : dist f v (walkAt f z g3 j3) ≤ D := hd3
        refine ⟨by omega, j3, hj3, hd3', fun w hw k hk => ?_⟩
        exact geod_between_far f hf hw (by omega) k hk
  -- Helper to assemble a wide loop from a subsegment [a_idx, b_idx] of g1 containing pi
  have mk_ans : ∀ (ai bi : ℕ) (τ : List (Fin n × Bool)),
      ai ≤ pi → pi ≤ bi → bi ≤ g1.length →
      D ≤ pi - ai → D ≤ bi - pi →
      walkAt f x g1 bi * f (FreeGroup.mk τ) = walkAt f x g1 ai →
      (∀ k ≤ τ.length, D ≤ dist f p (walkAt f (walkAt f x g1 bi) τ k)) →
      (bi - ai) + τ.length ≤ 38 * D →
      ∃ (u0 v0 : G) (σ0 τ0 : List (Fin n × Bool)) (i0 : ℕ),
        IsGeod f u0 v0 σ0 ∧ i0 ≤ σ0.length ∧ D ≤ i0 ∧ D ≤ σ0.length - i0 ∧
        v0 * f (FreeGroup.mk τ0) = u0 ∧
        (∀ j ≤ τ0.length, D ≤ dist f (walkAt f u0 σ0 i0) (walkAt f v0 τ0 j)) ∧
        σ0.length + τ0.length ≤ 38 * D := by
    intro ai bi τ hai hbi hbi_le hdl hdr hτe hτf htot
    let σ0 := (g1.drop ai).take (bi - ai)
    have hσ0 := hg1.subword f hf (hai.trans hbi) hbi_le
    have hσ0_len : σ0.length = bi - ai := by
      rw [List.length_take, List.length_drop]; omega
    have hp_eq : walkAt f (walkAt f x g1 ai) σ0 (pi - ai) = p := by
      have := walkAt_subword f x g1 (hai.trans hbi) hbi_le (show pi - ai ≤ bi - ai by omega)
      have hadd : ai + (pi - ai) = pi := by omega
      rwa [hadd] at this
    refine ⟨walkAt f x g1 ai, walkAt f x g1 bi, σ0, τ, pi - ai, hσ0, by omega, hdl, by omega,
      hτe, ?_, by omega⟩
    rw [hp_eq]
    exact hτf
  rcases hu_choice with ⟨ju3, hju3, hdu3, hwu3_far⟩ | ⟨hui_pos, ju2, hju2, hdu2, hwu2_far⟩
  · rcases hv_choice with ⟨jv2, hjv2, hdv2, hwv2_far⟩ | ⟨hvi_lt, jv3, hjv3, hdv3, hwv3_far⟩
    · -- Case 4: u' on g3 and v' on g2
      obtain ⟨wvv', hwvv'⟩ := exists_isGeod f hf v (walkAt f y g2 jv2)
      obtain ⟨wu'u, hwu'u⟩ := exists_isGeod f hf (walkAt f z g3 ju3) u
      by_cases hclose : ju3 ≤ 10 * D ∧ g2.length - jv2 ≤ 10 * D
      · -- Subcase 4a: go through z
        obtain ⟨seg2, hseg2_e, hseg2_l, hseg2_v⟩ :=
          geod_subseg f hf hg2 jv2 g2.length hjv2 le_rfl
        obtain ⟨seg3, hseg3_e, hseg3_l, hseg3_v⟩ :=
          geod_subseg f hf hg3 0 ju3 (Nat.zero_le _) hju3
        rw [walkAt_length, hg2.1] at hseg2_e hseg2_l
        rw [walkAt_zero] at hseg3_e hseg3_l hseg3_v
        have hlen2 : seg2.length = g2.length - jv2 := by
          rw [hseg2_l, ← hg2.1, ← walkAt_length]
          exact hg2.dist_walkAt f hf hjv2 le_rfl
        have hlen3 : seg3.length = ju3 := by
          rw [hseg3_l]
          have := hg3.dist_walkAt f hf (Nat.zero_le ju3) hju3
          rw [walkAt_zero] at this
          simpa using this
        let τ := wvv' ++ seg2 ++ seg3 ++ wu'u
        apply mk_ans ui vi τ hui_le hpi_le hvi_le hpu_lo hpv_lo
        · change v * f (FreeGroup.mk (wvv' ++ seg2 ++ seg3 ++ wu'u)) = u
          simp only [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e, hseg3_e, hwu'u.1]
        · have h1 := concat_far f hwvv'.1 (hwv2_far wvv' hwvv') (fun k hk => by
            obtain ⟨t, ht, hteq⟩ := hseg2_v k hk
            rw [hteq]
            exact hp2 t ht)
          have h2 := concat_far f (by rw [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e]) h1
            (fun k hk => by
              obtain ⟨t, ht, hteq⟩ := hseg3_v k hk
              rw [hteq]
              exact hp3 t ht)
          exact concat_far f
            (by change v * _ = _; simp only [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e, hseg3_e])
            h2 (hwu3_far wu'u hwu'u)
        · have hl1 : wvv'.length ≤ D := by rw [hwvv'.2]; exact hdv2
          have hl4 : wu'u.length ≤ D := by rw [hwu'u.2, dist_symm f hf]; exact hdu3
          simp only [τ, List.length_append]
          omega
      · by_cases hju3_big : 10 * D < ju3
        · -- Subcase 4b: step 10*D from u' toward z along g3
          let jq := ju3 - 10 * D
          let q := walkAt f z g3 jq
          have hjq_le : jq ≤ ju3 := Nat.sub_le _ _
          have hd_u'q : dist f (walkAt f z g3 ju3) q = 10 * D := by
            rw [dist_symm f hf]
            have h1 : dist f q (walkAt f z g3 ju3) = ju3 - jq :=
              hg3.dist_walkAt f hf hjq_le hju3
            omega
          have hd_pq : 6 * D ≤ dist f p q := by
            have h1 := dist_triangle f hf (walkAt f z g3 ju3) u p
            have h2 := dist_triangle f hf (walkAt f z g3 ju3) p q
            rw [dist_symm f hf (walkAt f z g3 ju3) u, dist_symm f hf u p] at h1
            rw [dist_symm f hf (walkAt f z g3 ju3) p] at h1 h2
            omega
          rcases hmax3 jq (hjq_le.trans hju3) with ⟨jq1, hjq1, hd_qq1⟩ | ⟨jq2, hjq2, hd_qq2⟩
          · -- Subcase 4b(ii): q' on g1
            let q1 := walkAt f x g1 jq1
            have hd_qq1' : dist f q q1 ≤ D := hd_qq1
            have hjq1_gt : pi < jq1 := by
              by_contra hle
              push Not at hle
              have hdx_q1 : dist f x q1 = jq1 := by
                have := hg1.dist_walkAt f hf (Nat.zero_le jq1) hjq1
                rwa [walkAt_zero] at this
              have hdx_u : dist f x u = ui := by
                have := hg1.dist_walkAt f hf (Nat.zero_le ui) (hui_le.trans hpi)
                rwa [walkAt_zero] at this
              have hdx_u' : dist f x (walkAt f z g3 ju3) = g3.length - ju3 := by
                rw [dist_symm f hf]
                have := hg3.dist_walkAt f hf hju3 le_rfl
                rwa [walkAt_length, hg3.1] at this
              have hdx_q : dist f x q = g3.length - jq := by
                rw [dist_symm f hf]
                have := hg3.dist_walkAt f hf (hjq_le.trans hju3) le_rfl
                rwa [walkAt_length, hg3.1] at this
              have htri1 := dist_triangle f hf x (walkAt f z g3 ju3) u
              have htri2 := dist_triangle f hf x q1 q
              rw [dist_symm f hf (walkAt f z g3 ju3) u] at htri1
              rw [dist_symm f hf q1 q] at htri2
              omega
            have hd_pq1 : 5 * D ≤ jq1 - pi := by
              have h1 := dist_triangle f hf p q1 q
              rw [dist_symm f hf q1 q] at h1
              have h2 : dist f p q1 = jq1 - pi :=
                hg1.dist_walkAt f hf (Nat.le_of_lt hjq1_gt) hjq1
              omega
            obtain ⟨wq1q, hwq1q⟩ := exists_isGeod f hf q1 q
            obtain ⟨seg3, hseg3_e, hseg3_l, hseg3_v⟩ :=
              geod_subseg f hf hg3 jq ju3 (hjq_le.trans hju3) hju3
            let τ := wq1q ++ seg3 ++ wu'u
            apply mk_ans ui jq1 τ hui_le (Nat.le_of_lt hjq1_gt) hjq1 hpu_lo (by omega)
            · change q1 * f (FreeGroup.mk (wq1q ++ seg3 ++ wu'u)) = u
              have hstep1 : q1 * f (FreeGroup.mk wq1q) = walkAt f z g3 jq := hwq1q.1
              simp only [map_mk_append, ← mul_assoc, hstep1, hseg3_e, hwu'u.1]
            · have hq1q_far : ∀ k ≤ wq1q.length, D ≤ dist f p (walkAt f q1 wq1q k) := by
                intro k hk
                have h1 := dist_triangle f hf p (walkAt f q1 wq1q k) q
                have h2 : dist f (walkAt f q1 wq1q k) q ≤ dist f q q1 := by
                  have := dist_walkAt_le f q1 wq1q hk le_rfl
                  rw [walkAt_length, hwq1q.1] at this
                  have hlen := hwq1q.2
                  rw [dist_symm f hf] at hlen
                  omega
                omega
              have hstep1 : q1 * f (FreeGroup.mk wq1q) = walkAt f z g3 jq := hwq1q.1
              have h1 := concat_far f hstep1 hq1q_far (fun k hk => by
                obtain ⟨t, ht, hteq⟩ := hseg3_v k hk
                rw [hteq]
                exact hp3 t ht)
              exact concat_far f
                (by change q1 * _ = _; rw [map_mk_append, ← mul_assoc, hstep1, hseg3_e]) h1
                (hwu3_far wu'u hwu'u)
            · have hdu_q1 : jq1 - ui ≤ 12 * D := by
                have h1 := dist_triangle f hf u (walkAt f z g3 ju3) q
                have h2 := dist_triangle f hf u q q1
                have h3 : dist f u q1 = jq1 - ui :=
                  hg1.dist_walkAt f hf (hui_le.trans (Nat.le_of_lt hjq1_gt)) hjq1
                omega
              have hl1 : wq1q.length ≤ D := by rw [hwq1q.2, dist_symm f hf]; exact hd_qq1'
              have hl2 : seg3.length = 10 * D := by rw [hseg3_l, dist_symm f hf]; exact hd_u'q
              have hl3 : wu'u.length ≤ D := by rw [hwu'u.2, dist_symm f hf]; exact hdu3
              simp only [τ, List.length_append]
              omega
          · -- Subcase 4b(i): q' on g2
            let q2 := walkAt f y g2 jq2
            have hd_qq2' : dist f q q2 ≤ D := hd_qq2
            obtain ⟨seg2, hseg2_e, hseg2_l, hseg2_v⟩ := geod_subseg f hf hg2 jv2 jq2 hjv2 hjq2
            obtain ⟨wq2q, hwq2q⟩ := exists_isGeod f hf q2 q
            obtain ⟨seg3, hseg3_e, hseg3_l, hseg3_v⟩ :=
              geod_subseg f hf hg3 jq ju3 (hjq_le.trans hju3) hju3
            let τ := wvv' ++ seg2 ++ wq2q ++ seg3 ++ wu'u
            apply mk_ans ui vi τ hui_le hpi_le hvi_le hpu_lo hpv_lo
            · change v * f (FreeGroup.mk (wvv' ++ seg2 ++ wq2q ++ seg3 ++ wu'u)) = u
              have hstepq : walkAt f y g2 jq2 * f (FreeGroup.mk wq2q) = walkAt f z g3 jq := hwq2q.1
              simp only [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e, hstepq, hseg3_e, hwu'u.1]
            · have hq2q_far : ∀ k ≤ wq2q.length, D ≤ dist f p (walkAt f (walkAt f y g2 jq2) wq2q k) := by
                intro k hk
                change D ≤ dist f p (walkAt f q2 wq2q k)
                have h1 := dist_triangle f hf p (walkAt f q2 wq2q k) q
                have h2 : dist f (walkAt f q2 wq2q k) q ≤ dist f q q2 := by
                  have := dist_walkAt_le f q2 wq2q hk le_rfl
                  rw [walkAt_length, hwq2q.1] at this
                  have hlen := hwq2q.2
                  rw [dist_symm f hf] at hlen
                  omega
                omega
              have hstepq : walkAt f y g2 jq2 * f (FreeGroup.mk wq2q) = walkAt f z g3 jq := hwq2q.1
              have h1 := concat_far f hwvv'.1 (hwv2_far wvv' hwvv') (fun k hk => by
                obtain ⟨t, ht, hteq⟩ := hseg2_v k hk
                rw [hteq]
                exact hp2 t ht)
              have h2 := concat_far f (by rw [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e]) h1
                hq2q_far
              have h3 := concat_far f
                (by simp only [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e, hstepq]; rfl) h2
                (fun k hk => by
                  obtain ⟨t, ht, hteq⟩ := hseg3_v k hk
                  rw [hteq]
                  exact hp3 t ht)
              exact concat_far f
                (by change v * _ = _; simp only [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e, hstepq, hseg3_e]) h3
                (hwu3_far wu'u hwu'u)
            · have hseg2_bd : seg2.length ≤ 19 * D := by
                have hseg2_l' : seg2.length = dist f (walkAt f y g2 jv2) q2 := hseg2_l
                have h1 := dist_triangle f hf (walkAt f y g2 jv2) v u
                have h2 := dist_triangle f hf (walkAt f y g2 jv2) u (walkAt f z g3 ju3)
                have h3 := dist_triangle f hf (walkAt f y g2 jv2) (walkAt f z g3 ju3) q
                have h4 := dist_triangle f hf (walkAt f y g2 jv2) q q2
                rw [dist_symm f hf (walkAt f y g2 jv2) v, dist_symm f hf v u] at h1
                omega
              have hl1 : wvv'.length ≤ D := by rw [hwvv'.2]; exact hdv2
              have hl3 : wq2q.length ≤ D := by rw [hwq2q.2, dist_symm f hf]; exact hd_qq2'
              have hl4 : seg3.length = 10 * D := by rw [hseg3_l, dist_symm f hf]; exact hd_u'q
              have hl5 : wu'u.length ≤ D := by rw [hwu'u.2, dist_symm f hf]; exact hdu3
              simp only [τ, List.length_append]
              omega
        · -- Subcase 4c: symmetric, g2.length - jv2 > 10*D, step 10*D from v' toward z along g2
          have hjv2_big : 10 * D < g2.length - jv2 := by omega
          let jq := jv2 + 10 * D
          let q := walkAt f y g2 jq
          have hjq_le : jq ≤ g2.length := by omega
          have hd_v'q : dist f (walkAt f y g2 jv2) q = 10 * D := by
            have h1 : dist f (walkAt f y g2 jv2) q = jq - jv2 :=
              hg2.dist_walkAt f hf (Nat.le_add_right jv2 (10 * D)) hjq_le
            omega
          have hd_pq : 6 * D ≤ dist f p q := by
            have h1 := dist_triangle f hf (walkAt f y g2 jv2) v p
            have h2 := dist_triangle f hf (walkAt f y g2 jv2) p q
            rw [dist_symm f hf (walkAt f y g2 jv2) v, dist_symm f hf v p] at h1
            rw [dist_symm f hf (walkAt f y g2 jv2) p] at h1 h2
            omega
          rcases hmax2 jq hjq_le with ⟨jq3, hjq3, hd_qq3⟩ | ⟨jq1, hjq1, hd_qq1⟩
          · -- Subcase 4c(i): q' on g3
            let q3 := walkAt f z g3 jq3
            have hd_qq3' : dist f q q3 ≤ D := hd_qq3
            obtain ⟨seg2, hseg2_e, hseg2_l, hseg2_v⟩ :=
              geod_subseg f hf hg2 jv2 jq hjv2 hjq_le
            obtain ⟨wqq3, hwqq3⟩ := exists_isGeod f hf q q3
            obtain ⟨seg3, hseg3_e, hseg3_l, hseg3_v⟩ := geod_subseg f hf hg3 jq3 ju3 hjq3 hju3
            let τ := wvv' ++ seg2 ++ wqq3 ++ seg3 ++ wu'u
            apply mk_ans ui vi τ hui_le hpi_le hvi_le hpu_lo hpv_lo
            · change v * f (FreeGroup.mk (wvv' ++ seg2 ++ wqq3 ++ seg3 ++ wu'u)) = u
              have hstepq : walkAt f y g2 jq * f (FreeGroup.mk wqq3) = walkAt f z g3 jq3 := hwqq3.1
              simp only [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e, hstepq, hseg3_e, hwu'u.1]
            · have hqq3_far : ∀ k ≤ wqq3.length, D ≤ dist f p (walkAt f (walkAt f y g2 jq) wqq3 k) :=
                geod_between_far f hf hwqq3 (by omega)
              have hstepq : walkAt f y g2 jq * f (FreeGroup.mk wqq3) = walkAt f z g3 jq3 := hwqq3.1
              have h1 := concat_far f hwvv'.1 (hwv2_far wvv' hwvv') (fun k hk => by
                obtain ⟨t, ht, hteq⟩ := hseg2_v k hk
                rw [hteq]
                exact hp2 t ht)
              have h2 := concat_far f (by rw [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e]) h1
                hqq3_far
              have h3 := concat_far f
                (by simp only [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e, hstepq]; rfl) h2
                (fun k hk => by
                  obtain ⟨t, ht, hteq⟩ := hseg3_v k hk
                  rw [hteq]
                  exact hp3 t ht)
              exact concat_far f
                (by change v * _ = _; simp only [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e, hstepq, hseg3_e]) h3
                (hwu3_far wu'u hwu'u)
            · have hseg3_bd : seg3.length ≤ 19 * D := by
                have hseg3_l' : seg3.length = dist f q3 (walkAt f z g3 ju3) := hseg3_l
                have h1 := dist_triangle f hf q3 q (walkAt f y g2 jv2)
                have h2 := dist_triangle f hf q3 (walkAt f y g2 jv2) v
                have h3 := dist_triangle f hf q3 v u
                have h4 := dist_triangle f hf q3 u (walkAt f z g3 ju3)
                rw [dist_symm f hf q3 q, dist_symm f hf q (walkAt f y g2 jv2)] at h1
                rw [dist_symm f hf (walkAt f y g2 jv2) v] at h2
                rw [dist_symm f hf v u] at h3
                omega
              have hl1 : wvv'.length ≤ D := by rw [hwvv'.2]; exact hdv2
              have hl2 : seg2.length = 10 * D := by rw [hseg2_l]; exact hd_v'q
              have hl3 : wqq3.length ≤ D := by rw [hwqq3.2]; exact hd_qq3'
              have hl5 : wu'u.length ≤ D := by rw [hwu'u.2, dist_symm f hf]; exact hdu3
              simp only [τ, List.length_append]
              omega
          · -- Subcase 4c(ii): q' on g1
            let q1 := walkAt f x g1 jq1
            have hd_qq1' : dist f q q1 ≤ D := hd_qq1
            have hjq1_lt : jq1 < pi := by
              by_contra hge
              push Not at hge
              have hdy_q1 : dist f q1 y = g1.length - jq1 := by
                have := hg1.dist_walkAt f hf hjq1 le_rfl
                rwa [walkAt_length, hg1.1] at this
              have hdy_v : dist f v y = g1.length - vi := by
                have := hg1.dist_walkAt f hf hvi_le le_rfl
                rwa [walkAt_length, hg1.1] at this
              have hdy_v' : dist f y (walkAt f y g2 jv2) = jv2 := by
                have := hg2.dist_walkAt f hf (Nat.zero_le jv2) hjv2
                rwa [walkAt_zero] at this
              have hdy_q : dist f y q = jq := by
                have := hg2.dist_walkAt f hf (Nat.zero_le jq) hjq_le
                rwa [walkAt_zero] at this
              have htri1 := dist_triangle f hf y (walkAt f y g2 jv2) v
              have htri2 := dist_triangle f hf y q1 q
              rw [dist_symm f hf (walkAt f y g2 jv2) v, dist_symm f hf y v] at htri1
              rw [dist_symm f hf y q1, dist_symm f hf q1 q] at htri2
              omega
            have hd_pq1 : 5 * D ≤ pi - jq1 := by
              have h1 := dist_triangle f hf p q1 q
              rw [dist_symm f hf q1 q] at h1
              have h2 : dist f q1 p = pi - jq1 := hg1.dist_walkAt f hf (Nat.le_of_lt hjq1_lt) hpi
              rw [dist_symm f hf] at h2
              omega
            obtain ⟨seg2, hseg2_e, hseg2_l, hseg2_v⟩ :=
              geod_subseg f hf hg2 jv2 jq hjv2 hjq_le
            obtain ⟨wqq1, hwqq1⟩ := exists_isGeod f hf q q1
            let τ := wvv' ++ seg2 ++ wqq1
            apply mk_ans jq1 vi τ (Nat.le_of_lt hjq1_lt) hpi_le hvi_le (by omega) hpv_lo
            · change v * f (FreeGroup.mk (wvv' ++ seg2 ++ wqq1)) = q1
              have hstepq : walkAt f y g2 jq * f (FreeGroup.mk wqq1) = q1 := hwqq1.1
              simp only [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e, hstepq]
            · have hqq1_far : ∀ k ≤ wqq1.length, D ≤ dist f p (walkAt f (walkAt f y g2 jq) wqq1 k) :=
                geod_between_far f hf hwqq1 (by omega)
              have h1 := concat_far f hwvv'.1 (hwv2_far wvv' hwvv') (fun k hk => by
                obtain ⟨t, ht, hteq⟩ := hseg2_v k hk
                rw [hteq]
                exact hp2 t ht)
              exact concat_far f
                (by change v * _ = _; rw [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e]) h1
                hqq1_far
            · have hdv_q1 : vi - jq1 ≤ 12 * D := by
                have h1 := dist_triangle f hf v (walkAt f y g2 jv2) q
                have h2 := dist_triangle f hf v q q1
                have h3 : dist f q1 v = vi - jq1 :=
                  hg1.dist_walkAt f hf ((Nat.le_of_lt hjq1_lt).trans hpi_le) hvi_le
                rw [dist_symm f hf] at h3
                omega
              have hl1 : wvv'.length ≤ D := by rw [hwvv'.2]; exact hdv2
              have hl2 : seg2.length = 10 * D := by rw [hseg2_l]; exact hd_v'q
              have hl3 : wqq1.length ≤ D := by rw [hwqq1.2]; exact hd_qq1'
              simp only [τ, List.length_append]
              omega
    · -- Case 1: u' on g3 and v' on g3
      obtain ⟨wvv', hwvv'⟩ := exists_isGeod f hf v (walkAt f z g3 jv3)
      obtain ⟨seg3, hseg3_e, hseg3_l, hseg3_v⟩ := geod_subseg f hf hg3 jv3 ju3 hjv3 hju3
      obtain ⟨wu'u, hwu'u⟩ := exists_isGeod f hf (walkAt f z g3 ju3) u
      let τ := wvv' ++ seg3 ++ wu'u
      apply mk_ans ui vi τ hui_le hpi_le hvi_le hpu_lo hpv_lo
      · change v * f (FreeGroup.mk (wvv' ++ seg3 ++ wu'u)) = u
        simp only [map_mk_append, ← mul_assoc, hwvv'.1, hseg3_e, hwu'u.1]
      · have h1 := concat_far f hwvv'.1 (hwv3_far wvv' hwvv') (fun k hk => by
          obtain ⟨t, ht, hteq⟩ := hseg3_v k hk
          rw [hteq]
          exact hp3 t ht)
        exact concat_far f
          (by change v * _ = _; rw [map_mk_append, ← mul_assoc, hwvv'.1, hseg3_e]) h1
          (hwu3_far wu'u hwu'u)
      · have hseg3_bd : seg3.length ≤ 8 * D := by
          rw [hseg3_l]
          have h1 := dist_triangle f hf (walkAt f z g3 jv3) v u
          have h2 := dist_triangle f hf (walkAt f z g3 jv3) u (walkAt f z g3 ju3)
          rw [dist_symm f hf (walkAt f z g3 jv3) v, dist_symm f hf v u] at h1
          omega
        have hl1 : wvv'.length ≤ D := by rw [hwvv'.2]; exact hdv3
        have hl3 : wu'u.length ≤ D := by rw [hwu'u.2, dist_symm f hf]; exact hdu3
        simp only [τ, List.length_append]
        omega
  · rcases hv_choice with ⟨jv2, hjv2, hdv2, hwv2_far⟩ | ⟨hvi_lt, jv3, hjv3, hdv3, hwv3_far⟩
    · -- Case 2: u' on g2 and v' on g2
      obtain ⟨wvv', hwvv'⟩ := exists_isGeod f hf v (walkAt f y g2 jv2)
      obtain ⟨seg2, hseg2_e, hseg2_l, hseg2_v⟩ := geod_subseg f hf hg2 jv2 ju2 hjv2 hju2
      obtain ⟨wu'u, hwu'u⟩ := exists_isGeod f hf (walkAt f y g2 ju2) u
      let τ := wvv' ++ seg2 ++ wu'u
      apply mk_ans ui vi τ hui_le hpi_le hvi_le hpu_lo hpv_lo
      · change v * f (FreeGroup.mk (wvv' ++ seg2 ++ wu'u)) = u
        simp only [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e, hwu'u.1]
      · have h1 := concat_far f hwvv'.1 (hwv2_far wvv' hwvv') (fun k hk => by
          obtain ⟨t, ht, hteq⟩ := hseg2_v k hk
          rw [hteq]
          exact hp2 t ht)
        exact concat_far f
          (by change v * _ = _; rw [map_mk_append, ← mul_assoc, hwvv'.1, hseg2_e]) h1
          (hwu2_far wu'u hwu'u)
      · have hseg2_bd : seg2.length ≤ 8 * D := by
          rw [hseg2_l]
          have h1 := dist_triangle f hf (walkAt f y g2 jv2) v u
          have h2 := dist_triangle f hf (walkAt f y g2 jv2) u (walkAt f y g2 ju2)
          rw [dist_symm f hf (walkAt f y g2 jv2) v, dist_symm f hf v u] at h1
          omega
        have hl1 : wvv'.length ≤ D := by rw [hwvv'.2]; exact hdv2
        have hl3 : wu'u.length ≤ D := by rw [hwu'u.2, dist_symm f hf]; exact hdu2
        simp only [τ, List.length_append]
        omega
    · -- Case 3: u' on g2 and v' on g3 (impossible!)
      exfalso
      have hduv : vi - ui = 6 * D := by omega
      have hdx_u : dist f x u = ui := by
        have := hg1.dist_walkAt f hf (Nat.zero_le ui) (hui_le.trans hpi)
        rwa [walkAt_zero] at this
      have hdx_v : dist f x v = vi := by
        have := hg1.dist_walkAt f hf (Nat.zero_le vi) hvi_le
        rwa [walkAt_zero] at this
      have hdy_u : dist f u y = g1.length - ui := by
        have := hg1.dist_walkAt f hf (hui_le.trans hpi) le_rfl
        rwa [walkAt_length, hg1.1] at this
      have hdy_v : dist f v y = g1.length - vi := by
        have := hg1.dist_walkAt f hf hvi_le le_rfl
        rwa [walkAt_length, hg1.1] at this
      have hxz : dist f x z = dist f x (walkAt f z g3 jv3) + dist f (walkAt f z g3 jv3) z := by
        have := hg3.dist_add_eq f hf hjv3
        rw [dist_symm f hf z (walkAt f z g3 jv3), dist_symm f hf (walkAt f z g3 jv3) x,
          dist_symm f hf z x] at this
        omega
      have hyz : dist f y z = dist f y (walkAt f y g2 ju2) + dist f (walkAt f y g2 ju2) z :=
        (hg2.dist_add_eq f hf hju2).symm
      have htri_xv : dist f x v ≤ dist f x (walkAt f z g3 jv3) + dist f v (walkAt f z g3 jv3) := by
        have := dist_triangle f hf x (walkAt f z g3 jv3) v
        rwa [dist_symm f hf (walkAt f z g3 jv3) v] at this
      have htri_xz : dist f x z ≤ dist f x u + dist f u (walkAt f y g2 ju2) +
          dist f (walkAt f y g2 ju2) z := by
        have h1 := dist_triangle f hf x u (walkAt f y g2 ju2)
        have h2 := dist_triangle f hf x (walkAt f y g2 ju2) z
        omega
      have htri_yu : dist f u y ≤ dist f y (walkAt f y g2 ju2) + dist f u (walkAt f y g2 ju2) := by
        have := dist_triangle f hf y (walkAt f y g2 ju2) u
        rw [dist_symm f hf y u, dist_symm f hf (walkAt f y g2 ju2) u] at this
        exact this
      have htri_yz : dist f y z ≤ dist f v y + dist f v (walkAt f z g3 jv3) +
          dist f (walkAt f z g3 jv3) z := by
        have h1 := dist_triangle f hf y v (walkAt f z g3 jv3)
        have h2 := dist_triangle f hf y (walkAt f z g3 jv3) z
        rw [dist_symm f hf y v] at h1
        omega
      omega

private lemma slim_geod_triangles (hf : Function.Surjective f)
    {R : Set (FreeGroup (Fin n))} {C M : ℕ}
    (hM_pos : 1 ≤ M)
    (hR_one : ∀ r ∈ R, f r = 1)
    (hR_len : ∀ r ∈ R, r.toWord.length ≤ M)
    (hDehn : ∀ l : List (Fin n × Bool), f (FreeGroup.mk l) = 1 →
      ∃ L : List (FreeGroup (Fin n) × FreeGroup (Fin n)),
        L.length ≤ C * l.length ∧
        (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧
        FreeGroup.mk l = (L.map fun (u, r) => u * r * u⁻¹).prod)
    (x y z : G) {g1 : List (Fin n × Bool)} (hg1 : IsGeod f x y g1)
    {i : ℕ} (hi : i ≤ g1.length) :
    ∃ w : G, (dist f x w + dist f w z = dist f x z ∨ dist f y w + dist f w z = dist f y z) ∧
      dist f (walkAt f x g1 i) w ≤ 76 * C * M * M + 4 * M := by
  obtain ⟨g2, hg2⟩ := exists_isGeod f hf y z
  obtain ⟨g3, hg3⟩ := exists_isGeod f hf z x
  let d1 := sideSlim f x g1 y g2 z g3
  let d2 := sideSlim f y g2 z g3 x g1
  let d3 := sideSlim f z g3 x g1 y g2
  let D := max d1 (max d2 d3)
  have hD_le : D ≤ 76 * C * M * M + 4 * M := by
    by_cases hD0 : D = 0
    · omega
    · have hD_pos : 1 ≤ D := by omega
      have hmax1 : ∀ k ≤ g1.length,
          (∃ j ≤ g2.length, dist f (walkAt f x g1 k) (walkAt f y g2 j) ≤ D) ∨
          (∃ j ≤ g3.length, dist f (walkAt f x g1 k) (walkAt f z g3 j) ≤ D) := by
        intro k hk
        have hle : min (distToWalk f (walkAt f x g1 k) y g2)
            (distToWalk f (walkAt f x g1 k) z g3) ≤ D :=
          (le_sideSlim f x g1 y g2 z g3 hk).trans (le_max_left _ _)
        rcases min_le_iff.mp hle with h2 | h3
        · obtain ⟨j, hj, heq⟩ := exists_distToWalk f (walkAt f x g1 k) y g2
          exact Or.inl ⟨j, hj, heq.trans_le h2⟩
        · obtain ⟨j, hj, heq⟩ := exists_distToWalk f (walkAt f x g1 k) z g3
          exact Or.inr ⟨j, hj, heq.trans_le h3⟩
      have hmax2 : ∀ k ≤ g2.length,
          (∃ j ≤ g3.length, dist f (walkAt f y g2 k) (walkAt f z g3 j) ≤ D) ∨
          (∃ j ≤ g1.length, dist f (walkAt f y g2 k) (walkAt f x g1 j) ≤ D) := by
        intro k hk
        have hle : min (distToWalk f (walkAt f y g2 k) z g3)
            (distToWalk f (walkAt f y g2 k) x g1) ≤ D :=
          (le_sideSlim f y g2 z g3 x g1 hk).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        rcases min_le_iff.mp hle with h3 | h1
        · obtain ⟨j, hj, heq⟩ := exists_distToWalk f (walkAt f y g2 k) z g3
          exact Or.inl ⟨j, hj, heq.trans_le h3⟩
        · obtain ⟨j, hj, heq⟩ := exists_distToWalk f (walkAt f y g2 k) x g1
          exact Or.inr ⟨j, hj, heq.trans_le h1⟩
      have hmax3 : ∀ k ≤ g3.length,
          (∃ j ≤ g1.length, dist f (walkAt f z g3 k) (walkAt f x g1 j) ≤ D) ∨
          (∃ j ≤ g2.length, dist f (walkAt f z g3 k) (walkAt f y g2 j) ≤ D) := by
        intro k hk
        have hle : min (distToWalk f (walkAt f z g3 k) x g1)
            (distToWalk f (walkAt f z g3 k) y g2) ≤ D :=
          (le_sideSlim f z g3 x g1 y g2 hk).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        rcases min_le_iff.mp hle with h1 | h2
        · obtain ⟨j, hj, heq⟩ := exists_distToWalk f (walkAt f z g3 k) x g1
          exact Or.inl ⟨j, hj, heq.trans_le h1⟩
        · obtain ⟨j, hj, heq⟩ := exists_distToWalk f (walkAt f z g3 k) y g2
          exact Or.inr ⟨j, hj, heq.trans_le h2⟩
      have hcase : D = d1 ∨ D = d2 ∨ D = d3 := by omega
      rcases hcase with hD1 | hD2 | hD3
      · obtain ⟨pi, hpi, heq⟩ := exists_sideSlim f x g1 y g2 z g3
        have heq' : min (distToWalk f (walkAt f x g1 pi) y g2)
            (distToWalk f (walkAt f x g1 pi) z g3) = D := heq.trans hD1.symm
        obtain ⟨u, v, σ, τ, i0, hσ, hi0, hdl, hdr, hτe, hτf, hlen⟩ :=
          wide_loop_of_thick_triangle f hf hg1 hg2 hg3 hpi hD_pos
            (fun j hj => by
              have h1 : D ≤ distToWalk f (walkAt f x g1 pi) y g2 := by
                rw [← heq']; exact min_le_left _ _
              exact h1.trans (distToWalk_le f _ _ _ hj))
            (fun j hj => by
              have h1 : D ≤ distToWalk f (walkAt f x g1 pi) z g3 := by
                rw [← heq']; exact min_le_right _ _
              exact h1.trans (distToWalk_le f _ _ _ hj))
            hmax1 hmax2 hmax3
        exact quad_bound_of_wide_loop f hf hM_pos hR_one hR_len hDehn hσ hi0 hdl hdr hτe hτf hlen
      · obtain ⟨pi, hpi, heq⟩ := exists_sideSlim f y g2 z g3 x g1
        have heq' : min (distToWalk f (walkAt f y g2 pi) z g3)
            (distToWalk f (walkAt f y g2 pi) x g1) = D := heq.trans hD2.symm
        obtain ⟨u, v, σ, τ, i0, hσ, hi0, hdl, hdr, hτe, hτf, hlen⟩ :=
          wide_loop_of_thick_triangle f hf hg2 hg3 hg1 hpi hD_pos
            (fun j hj => by
              have h1 : D ≤ distToWalk f (walkAt f y g2 pi) z g3 := by
                rw [← heq']; exact min_le_left _ _
              exact h1.trans (distToWalk_le f _ _ _ hj))
            (fun j hj => by
              have h1 : D ≤ distToWalk f (walkAt f y g2 pi) x g1 := by
                rw [← heq']; exact min_le_right _ _
              exact h1.trans (distToWalk_le f _ _ _ hj))
            hmax2 hmax3 hmax1
        exact quad_bound_of_wide_loop f hf hM_pos hR_one hR_len hDehn hσ hi0 hdl hdr hτe hτf hlen
      · obtain ⟨pi, hpi, heq⟩ := exists_sideSlim f z g3 x g1 y g2
        have heq' : min (distToWalk f (walkAt f z g3 pi) x g1)
            (distToWalk f (walkAt f z g3 pi) y g2) = D := heq.trans hD3.symm
        obtain ⟨u, v, σ, τ, i0, hσ, hi0, hdl, hdr, hτe, hτf, hlen⟩ :=
          wide_loop_of_thick_triangle f hf hg3 hg1 hg2 hpi hD_pos
            (fun j hj => by
              have h1 : D ≤ distToWalk f (walkAt f z g3 pi) x g1 := by
                rw [← heq']; exact min_le_left _ _
              exact h1.trans (distToWalk_le f _ _ _ hj))
            (fun j hj => by
              have h1 : D ≤ distToWalk f (walkAt f z g3 pi) y g2 := by
                rw [← heq']; exact min_le_right _ _
              exact h1.trans (distToWalk_le f _ _ _ hj))
            hmax3 hmax1 hmax2
        exact quad_bound_of_wide_loop f hf hM_pos hR_one hR_len hDehn hσ hi0 hdl hdr hτe hτf hlen
  have hle : min (distToWalk f (walkAt f x g1 i) y g2)
      (distToWalk f (walkAt f x g1 i) z g3) ≤ D :=
    (le_sideSlim f x g1 y g2 z g3 hi).trans (le_max_left _ _)
  rcases min_le_iff.mp hle with h2 | h3
  · obtain ⟨j, hj, heq⟩ := exists_distToWalk f (walkAt f x g1 i) y g2
    refine ⟨walkAt f y g2 j, Or.inr (hg2.dist_add_eq f hf hj), ?_⟩
    exact (heq.trans_le h2).trans hD_le
  · obtain ⟨j, hj, heq⟩ := exists_distToWalk f (walkAt f x g1 i) z g3
    refine ⟨walkAt f z g3 j, Or.inl ?_, (heq.trans_le h3).trans hD_le⟩
    have hadd := hg3.dist_add_eq f hf hj
    rw [dist_symm f hf z (walkAt f z g3 j), dist_symm f hf (walkAt f z g3 j) x,
      dist_symm f hf z x] at hadd
    omega

end ThickTriangles

section FourPoint

variable {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G)

private lemma exists_color_switch {L : ℕ} {P Q : ℕ → Prop}
    (hcov : ∀ i ≤ L, P i ∨ Q i) (h0 : P 0) (hL : Q L) :
    ∃ i ≤ L, P i ∧ (Q i ∨ (i + 1 ≤ L ∧ Q (i + 1))) := by
  induction L with
  | zero => exact ⟨0, le_rfl, h0, Or.inl hL⟩
  | succ L ih =>
    rcases hcov L (Nat.le_succ L) with hPL | hQL
    · exact ⟨L, Nat.le_succ L, hPL, Or.inr ⟨le_rfl, hL⟩⟩
    · obtain ⟨i, hi, hPi, hQi⟩ := ih (fun k hk => hcov k (Nat.le_succ_of_le hk)) hQL
      refine ⟨i, Nat.le_succ_of_le hi, hPi, ?_⟩
      rcases hQi with h1 | ⟨h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨Nat.le_succ_of_le h2, h3⟩

private lemma four_point_of_slim (hf : Function.Surjective f) {δ : ℕ}
    (hslim : ∀ (a b c : G) (g : List (Fin n × Bool)), IsGeod f a b g → ∀ i ≤ g.length,
      ∃ q : G, (dist f a q + dist f q c = dist f a c ∨ dist f b q + dist f q c = dist f b c) ∧
        dist f (walkAt f a g i) q ≤ δ)
    (x y z w : G) :
    dist f x y + dist f z w ≤
      max (dist f x z + dist f y w) (dist f x w + dist f y z) + 2 * (2 * δ + 1) := by
  obtain ⟨γ, hγ⟩ := exists_isGeod f hf x y
  let P (i : ℕ) : Prop :=
    ∃ u : G, dist f x u + dist f u w = dist f x w ∧ dist f (walkAt f x γ i) u ≤ δ
  let Q (i : ℕ) : Prop :=
    ∃ v : G, dist f y v + dist f v w = dist f y w ∧ dist f (walkAt f x γ i) v ≤ δ
  have hcov : ∀ i ≤ γ.length, P i ∨ Q i := by
    intro i hi
    obtain ⟨q, hq, hdq⟩ := hslim x y w γ hγ i hi
    rcases hq with h1 | h2
    · exact Or.inl ⟨q, h1, hdq⟩
    · exact Or.inr ⟨q, h2, hdq⟩
  have hP0 : P 0 := ⟨x, by simp [dist_self], by simp [walkAt_zero, dist_self]⟩
  have hQL : Q γ.length := ⟨y, by simp [dist_self], by simp [walkAt_length, hγ.1, dist_self]⟩
  obtain ⟨i, hi, ⟨u, hu_geod, hu_dist⟩, hQi⟩ := exists_color_switch hcov hP0 hQL
  have hv_ex : ∃ v : G, dist f y v + dist f v w = dist f y w ∧
      dist f (walkAt f x γ i) v ≤ δ + 1 := by
    rcases hQi with ⟨v, hv_geod, hv_dist⟩ | ⟨hi1, v, hv_geod, hv_dist⟩
    · exact ⟨v, hv_geod, by omega⟩
    · refine ⟨v, hv_geod, ?_⟩
      have h1 := dist_triangle f hf (walkAt f x γ i) (walkAt f x γ (i + 1)) v
      have h2 := dist_walkAt_succ_le f x γ i
      omega
  obtain ⟨v, hv_geod, hv_dist⟩ := hv_ex
  let m := walkAt f x γ i
  have hm_geod : dist f x m + dist f m y = dist f x y := hγ.dist_add_eq f hf hi
  have hu_dist' : dist f m u ≤ δ := hu_dist
  have hv_dist' : dist f m v ≤ δ + 1 := hv_dist
  obtain ⟨r, hr_geod, hr_dist⟩ := hslim x y z γ hγ i hi
  have hr_dist' : dist f m r ≤ δ := hr_dist
  rcases hr_geod with hr_xz | hr_yz
  · have h1 := dist_triangle f hf x r m
    have h2 := dist_triangle f hf m v y
    have h3 := dist_triangle f hf z r m
    have h4 := dist_triangle f hf z m v
    have h5 := dist_triangle f hf z v w
    rw [dist_symm f hf r m] at h1 h3
    rw [dist_symm f hf v y] at h2
    rw [dist_symm f hf z r] at h3
    have hle : dist f x y + dist f z w ≤ dist f x z + dist f y w + 2 * (2 * δ + 1) := by
      omega
    exact hle.trans (Nat.add_le_add_right (le_max_left _ _) _)
  · have h1 := dist_triangle f hf x u m
    have h2 := dist_triangle f hf m r y
    have h3 := dist_triangle f hf z r m
    have h4 := dist_triangle f hf z m u
    have h5 := dist_triangle f hf z u w
    rw [dist_symm f hf u m] at h1
    rw [dist_symm f hf r y] at h2
    rw [dist_symm f hf r m, dist_symm f hf z r] at h3
    have hle : dist f x y + dist f z w ≤ dist f x w + dist f y z + 2 * (2 * δ + 1) := by
      omega
    exact hle.trans (Nat.add_le_add_right (le_max_right _ _) _)

end FourPoint

end OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1.H1 := by
  intro G _ hlin
  rcases hlin with ⟨n, f, R, C, hf, hR_fin, hR_one, hDehn⟩
  let M : ℕ := max 1 (hR_fin.toFinset.sup fun r => r.toWord.length)
  have hM_pos : 1 ≤ M := le_max_left _ _
  have hR_len : ∀ r ∈ R, r.toWord.length ≤ M := by
    intro r hr
    have hmem : r ∈ hR_fin.toFinset := hR_fin.mem_toFinset.mpr hr
    exact (Finset.le_sup (f := fun r : FreeGroup (Fin n) => r.toWord.length) hmem).trans
      (le_max_right _ _)
  let δ0 : ℕ := 76 * C * M * M + 4 * M
  refine ⟨n, f, hf, 2 * δ0 + 1, fun x y z w => ?_⟩
  exact OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1_H1.four_point_of_slim f hf
    (fun a b c g hg i hi =>
      OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1_H1.slim_geod_triangles f hf hM_pos hR_one
        hR_len hDehn a b c hg hi)
    x y z w
