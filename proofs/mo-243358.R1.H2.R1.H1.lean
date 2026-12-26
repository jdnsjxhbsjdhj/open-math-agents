import OMAReductions.R_mo_243358_R1_H2_R1

/-!
A finite two-label packing followed by an eight-copy construction.
Each new block contains items of at most two original labels. One bit
distinguishes them. Pairing the copies separately for each coordinate
keeps all fibers uniform. The three pairings are bipartite, so a triangle
of shared coordinates must come from just one copy.
-/

open Finset

namespace RectangleBalance

/-- Fill one bin from a small fiber and at most one other fiber. -/
theorem take_bin {E A : Type} [DecidableEq A] (f : E → A) (d : ℕ)
    (s : Finset E) (t : Finset A) (ht : t.Nonempty)
    (hf : ∀ i ∈ s, f i ∈ t) (hc : s.card = t.card * d) :
    ∃ a ∈ t, ∃ b : A, ∃ u : Finset E, u ⊆ s ∧ u.card = d ∧
      (∀ i ∈ s, f i = a → i ∈ u) ∧ (∀ i ∈ u, f i = a ∨ f i = b) := by
  classical
  obtain ⟨a, ha, small⟩ := exists_card_fiber_le_of_card_le_mul (f := f) ht hc.le
  obtain ⟨b, _, large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (f := f) hf ht hc.ge
  let both := s.filter fun i => f i = a ∨ f i = b
  have sa : (s.filter fun i => f i = a) ⊆ both := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, Or.inl (mem_filter.mp hi).2⟩
  have sb : (s.filter fun i => f i = b) ⊆ both := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, Or.inr (mem_filter.mp hi).2⟩
  obtain ⟨u, hu, hub, size⟩ := exists_subsuperset_card_eq sa small (large.trans (card_le_card sb))
  exact ⟨a, ha, b, u, fun _ hi => (mem_filter.mp (hub hi)).1, size,
    fun _ hi h => hu (mem_filter.mpr ⟨hi, h⟩), fun _ hi => (mem_filter.mp (hub hi)).2⟩

/-- The pair consisting of the bin and one bit determines the original label. -/
theorem pack {E A : Type} [DecidableEq A] (f : E → A) (d : ℕ)
    (s : Finset E) (t : Finset A) (hf : ∀ i ∈ s, f i ∈ t) (hc : s.card = t.card * d) :
    ∃ (g : E → A) (w : E → Bool),
      (∀ i ∈ s, g i ∈ t) ∧ (∀ a ∈ t, (s.filter fun i => g i = a).card = d) ∧
      ∀ i ∈ s, ∀ j ∈ s, g i = g j → w i = w j → f i = f j := by
  classical
  induction t using Finset.strongInductionOn generalizing s with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have hs : s = ∅ := card_eq_zero.mp (by simpa using hc)
      subst s
      exact ⟨f, fun _ => false, by simp⟩
    obtain ⟨a, ha, b, u, hus, hu, allA, two⟩ := take_bin f d s t ht hf hc
    have rest (i) (hi : i ∈ s \ u) : f i ∈ t.erase a := by
      obtain ⟨his, hiu⟩ := mem_sdiff.mp hi
      exact mem_erase.mpr ⟨fun h => hiu (allA i his h), hf i his⟩
    have size : (s \ u).card = (t.erase a).card * d := by
      rw [card_sdiff_of_subset hus, hc, hu, card_erase_of_mem ha, Nat.sub_mul, Nat.one_mul]
    obtain ⟨g, w, maps, counts, old⟩ := ih (t.erase a) (erase_ssubset ha) (s \ u) rest size
    let G (i : E) := if i ∈ u then a else g i
    let W (i : E) := if i ∈ u then decide (f i = a) else w i
    have key (i) (hi : i ∈ s) : G i = a ↔ i ∈ u := by
      by_cases h : i ∈ u
      · simp [G, h]
      · have hne := (mem_erase.mp (maps i (mem_sdiff.mpr ⟨hi, h⟩))).1
        simp [G, h, hne]
    refine ⟨G, W, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i ∈ u
      · simpa only [G, if_pos h] using ha
      · have m := (mem_erase.mp (maps i (mem_sdiff.mpr ⟨hi, h⟩))).2
        simpa only [G, if_neg h] using m
    · intro c hct
      by_cases ca : c = a
      · subst c
        have eq : (s.filter fun i => G i = a) = u := by
          ext i
          rw [mem_filter]
          exact ⟨fun h => (key i h.1).mp h.2, fun h => ⟨hus h, (key i (hus h)).mpr h⟩⟩
        rw [eq, hu]
      · have eq : (s.filter fun i => G i = c) = ((s \ u).filter fun i => g i = c) := by
          ext i
          by_cases hi : i ∈ u
          · simp [G, hi, Ne.symm ca]
          · simp [G, hi]
        rw [eq]
        exact counts c (mem_erase.mpr ⟨ca, hct⟩)
    · intro i hi j hj eq bit
      have both : i ∈ u ↔ j ∈ u := by rw [← key i hi, ← key j hj, eq]
      by_cases h : i ∈ u
      · have h' := both.mp h
        have c : f i = a ↔ f j = a := by
          simpa only [W, if_pos h, if_pos h', decide_eq_decide] using bit
        by_cases t1 : f i = a
        · exact t1.trans (c.mp t1).symm
        · exact ((two i h).resolve_left t1).trans
            ((two j h').resolve_left (mt c.mpr t1)).symm
      · have h' : j ∉ u := mt both.mpr h
        exact old i (mem_sdiff.mpr ⟨hi, h⟩) j (mem_sdiff.mpr ⟨hj, h'⟩)
          (by simpa only [G, if_neg h, if_neg h'] using eq)
          (by simpa only [W, if_neg h, if_neg h'] using bit)

/-- Use the bit to exchange items between two copies. The first coordinate
identifies the pair of copies assigned to this axis. -/
theorem axis {n d : ℕ} {E : Type} [Fintype E] (hc : Fintype.card E = n * d)
    (f : E → Fin n) (offset : Bool → Fin 4) :
    ∃ F : Fin 4 × Bool × E → Fin 4 × Bool × Fin n,
      (∀ a, Nat.card {i // F i = a} = d) ∧
      (∀ i, (F i).1 = i.1 + offset i.2.1) ∧
      ∀ i j : Fin 4 × Bool × E, i.2.1 = j.2.1 → F i = F j → f i.2.2 = f j.2.2 := by
  classical
  obtain ⟨g, w, _, count, key⟩ := pack f d univ univ (fun _ _ => mem_univ _)
    (by simp only [card_univ, Fintype.card_fin, hc])
  let flip (b c : Bool) := if c then !b else b
  have undo (b c : Bool) : flip (flip b c) c = b := by cases b <;> cases c <;> rfl
  have cancel (b c e : Bool) : flip b c = flip b e → c = e := by
    cases b <;> cases c <;> cases e <;> simp [flip]
  let F (i : Fin 4 × Bool × E) := (i.1 + offset i.2.1, flip i.2.1 (w i.2.2), g i.2.2)
  refine ⟨F, ?_, fun _ => rfl, ?_⟩
  · rintro ⟨p, b, a⟩
    let back (i : E) := (p - offset (flip b (w i)), flip b (w i), i)
    have good (i) (h : g i = a) : F (back i) = (p, b, a) := by
      simp only [F, back, sub_add_cancel, undo, h]
    let e : {i // F i = (p, b, a)} ≃ {i // g i = a} :=
      { toFun := fun u => ⟨u.val.2.2, congrArg (fun v : Fin 4 × Bool × Fin n => v.2.2) u.property⟩
        invFun := fun u => ⟨back u.val, good _ u.property⟩
        left_inv := by
          rintro ⟨⟨r, t, i⟩, hi⟩
          have eq : r + offset t = p ∧ flip t (w i) = b ∧ g i = a := by
            simpa only [F, Prod.mk.injEq] using hi
          apply Subtype.ext
          change back i = (r, t, i)
          dsimp only [back]
          rw [← eq.2.1, undo, ← eq.1, add_sub_cancel_right]
        right_inv := fun _ => Subtype.ext rfl }
    exact (Nat.card_congr e).trans
      ((Nat.subtype_card (p := fun i => g i = a)
          (univ.filter fun i => g i = a) (fun i => by simp)).trans
        (count a (mem_univ _)))
  · intro i j hb eq
    have he : flip i.2.1 (w i.2.2) = flip j.2.1 (w j.2.2) :=
      congrArg (fun v : Fin 4 × Bool × Fin n => v.2.1) eq
    rw [hb] at he
    exact key i.2.2 (mem_univ _) j.2.2 (mem_univ _)
      (congrArg (fun v : Fin 4 × Bool × Fin n => v.2.2) eq) (cancel _ _ _ he)

/-- Three incidences around a triangle force a single copy. -/
theorem tags (a b c : Fin 4) (u v w : Bool)
    (hz : a + (if u then 2 else 0) = b + (if v then 2 else 0))
    (hx : a + 0 = c + 0)
    (hy : b + (if v then 1 else 0) = c + (if w then 1 else 0)) :
    (a = b ∧ u = v) ∧ (a = c ∧ u = w) := by
  have ac : a = c := add_right_cancel hx
  subst c
  have test : ∀ i j k : Bool,
      (if i then (2 : Fin 4) else 0) + (if j then 1 else 0) =
      (if j then (2 : Fin 4) else 0) + (if k then 1 else 0) → i = j ∧ i = k := by decide
  have sum : a + ((if u then 2 else 0) + (if v then 1 else 0)) =
      a + ((if v then 2 else 0) + (if w then 1 else 0)) := by
    rw [← add_assoc, hz, add_right_comm b, hy, add_right_comm a, add_assoc]
  obtain ⟨uv, uw⟩ := test u v w (add_left_cancel sum)
  rw [uv] at hz
  exact ⟨⟨add_right_cancel hz, uv⟩, rfl, uw⟩

/-- Enumerate every fiber of one balanced coordinate. -/
theorem address {A E : Type} [Fintype A] [Fintype E] {n d : ℕ}
    (hA : Fintype.card A = n) (f : E → A)
    (deg : ∀ a, Nat.card {i // f i = a} = d) :
    ∃ e : E ≃ Fin n × Fin d, ∀ i j, (e i).1 = (e j).1 → f i = f j := by
  classical
  let a := Fintype.equivFinOfCardEq hA
  let b (u : A) : {i // f i = u} ≃ Fin d :=
    Fintype.equivFinOfCardEq (Fintype.card_eq_nat_card.trans (deg u))
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaEquivProdOfEquiv b).trans (Equiv.prodCongr a (Equiv.refl (Fin d))))
  have fst (i : E) : (e i).1 = a (f i) := rfl
  exact ⟨e, fun i j h => a.injective ((fst i).symm.trans (h.trans (fst j)))⟩

/-- Write two balanced coordinates as permutations of the row addresses. -/
theorem recode {A E : Type} [Fintype A] [Fintype E] {n d : ℕ}
    (hA : Fintype.card A = n) (x y z : E → A)
    (dx : ∀ a, Nat.card {i // x i = a} = d)
    (dy : ∀ a, Nat.card {i // y i = a} = d)
    (dz : ∀ a, Nat.card {i // z i = a} = d)
    (h : ∀ i j k l, z i = z j → x i = x k → y j = y k → x j = x l → y i = y l →
      i = j ∧ i = k ∧ i = l) :
    ∃ s t : Equiv.Perm (Fin n × Fin d), ∀ i j k l : Fin n × Fin d,
      (t i).1 = (t j).1 → i.1 = k.1 → (s j).1 = (s k).1 →
      j.1 = l.1 → (s i).1 = (s l).1 → i = j ∧ i = k ∧ i = l := by
  obtain ⟨u, hu⟩ := address hA x dx
  obtain ⟨v, hv⟩ := address hA y dy
  obtain ⟨w, hw⟩ := address hA z dz
  refine ⟨u.symm.trans v, u.symm.trans w, ?_⟩
  intro i j k l zij xik yjk xjl yil
  have row {a b : Fin n × Fin d} (ab : a.1 = b.1) : x (u.symm a) = x (u.symm b) :=
    hu (u.symm a) (u.symm b) (by simpa only [u.apply_symm_apply] using ab)
  obtain ⟨ij, ik, il⟩ := h (u.symm i) (u.symm j) (u.symm k) (u.symm l)
    (hw (u.symm i) (u.symm j) zij) (row xik) (hv (u.symm j) (u.symm k) yjk)
    (row xjl) (hv (u.symm i) (u.symm l) yil)
  exact ⟨u.symm.injective ij, u.symm.injective ik, u.symm.injective il⟩

end RectangleBalance

theorem OMA.solution : OMA.R_mo_243358_R1_H2_R1.H1 := by
  intro n d E _ x y z hc near
  obtain ⟨X, dx, px, sx⟩ := RectangleBalance.axis hc x (fun _ => 0)
  obtain ⟨Y, dy, py, sy⟩ := RectangleBalance.axis hc y (fun t => if t then 1 else 0)
  obtain ⟨Z, dz, pz, sz⟩ := RectangleBalance.axis hc z (fun t => if t then 2 else 0)
  have hA : Fintype.card (Fin 4 × Bool × Fin n) = 8 * n := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  refine RectangleBalance.recode hA X Y Z dx dy dz ?_
  have same (i j k : Fin 4 × Bool × E) (hz : Z i = Z j) (hx : X i = X k) (hy : Y j = Y k) :
      (i.1 = j.1 ∧ i.2.1 = j.2.1) ∧ (i.1 = k.1 ∧ i.2.1 = k.2.1) := by
    apply RectangleBalance.tags
    · exact (pz i).symm.trans ((congrArg Prod.fst hz).trans (pz j))
    · exact (px i).symm.trans ((congrArg Prod.fst hx).trans (px k))
    · exact (py j).symm.trans ((congrArg Prod.fst hy).trans (py k))
  intro i j k l zij xik yjk xjl yil
  obtain ⟨ij, ik⟩ := same i j k zij xik yjk
  obtain ⟨ji, jl⟩ := same j i l zij.symm xjl yil
  have il := ij.2.trans jl.2
  obtain ⟨a, b, c⟩ := near i.2.2 j.2.2 k.2.2 l.2.2 (sz i j ij.2 zij)
    (sx i k ik.2 xik) (sy j k (ji.2.trans ik.2) yjk) (sx j l jl.2 xjl) (sy i l il yil)
  exact ⟨Prod.ext ij.1 (Prod.ext ij.2 a), Prod.ext ik.1 (Prod.ext ik.2 b),
    Prod.ext (ij.1.trans jl.1) (Prod.ext il c)⟩
