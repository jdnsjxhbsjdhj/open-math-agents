import OMAReductions.R_Erdos107_erdos_107_R3_H2_R1

/-!
The nine-point theorem. We sort about a leftmost vertex. The signs on the
remaining eight vertices obey short implications on four and five indices.
The last lemma on signs is a finite propositional proof.
-/

open Finset
open scoped Classical

namespace NinePoints

variable {I : Type}

private def det (p : I → ℚ × ℚ) (a b c : I) : ℚ :=
  ((p b).1 - (p a).1) * ((p c).2 - (p a).2) -
  ((p b).2 - (p a).2) * ((p c).1 - (p a).1)

private def Win (p : I → ℚ × ℚ) : Prop :=
  ∃ T : Finset I, T.card = 5 ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ r ∈ T, ∃ e ∈ T,
      (i = r ∨ i = e) ∧ 0 < det p r e j ∧ ∀ k ∈ T, 0 ≤ det p r e k

variable {p : I → ℚ × ℚ} {o a b c d e : I}

private lemma rot (h : 0 < det p a b c) : 0 < det p b c a := by
  rwa [show det p b c a = det p a b c by unfold det; ring]

private lemma rev (h : det p a b c < 0) : 0 < det p c b a := by
  rw [show det p c b a = -det p a b c by unfold det; ring]
  exact neg_pos.mpr h

private lemma diff (h : 0 < det p a b c) : a ≠ b := by
  rintro rfl
  simp [det] at h

private def Edge (p : I → ℚ × ℚ) (T : Finset I) (a b : I) : Prop :=
  a ∈ T ∧ b ∈ T ∧ ∀ j ∈ T, j ≠ a → j ≠ b → 0 < det p a b j

private lemma edge {T : Finset I} (ht : T = {a,b,c,d,e})
    (hc : 0 < det p a b c) (hd : 0 < det p a b d) (he : 0 < det p a b e) :
    Edge p T a b := by
  subst T
  refine ⟨by simp, by simp, ?_⟩
  simp only [mem_insert, mem_singleton]
  grind

private lemma weak {T : Finset I} (h : Edge p T a b) (k : I) (hk : k ∈ T) :
    0 ≤ det p a b k := by
  by_cases ha : k = a
  · simp [ha, det]
  by_cases hb : k = b
  · simp [hb, det, mul_comm]
  exact (h.2.2 k hk ha hb).le

private lemma corner {T : Finset I} (hab : Edge p T a b) (hbc : Edge p T b c)
    (hac : a ≠ c) (j : I) (hj : j ∈ T) (hne : b ≠ j) :
    ∃ r ∈ T, ∃ e ∈ T, (b = r ∨ b = e) ∧ 0 < det p r e j ∧ ∀ k ∈ T, 0 ≤ det p r e k := by
  by_cases h : j = a
  · exact ⟨b, hbc.1, c, hbc.2.1, Or.inl rfl, hbc.2.2 j hj hne.symm (h ▸ hac), weak hbc⟩
  · exact ⟨a, hab.1, b, hab.2.1, Or.inr rfl, hab.2.2 j hj h hne.symm, weak hab⟩

private lemma pentagon
    (abc : 0 < det p a b c) (abd : 0 < det p a b d) (abe : 0 < det p a b e)
    (acd : 0 < det p a c d) (ace : 0 < det p a c e) (ade : 0 < det p a d e)
    (bcd : 0 < det p b c d) (bce : 0 < det p b c e) (bde : 0 < det p b d e)
    (cde : 0 < det p c d e) : Win p := by
  let T : Finset I := {a,b,c,d,e}
  have ab : Edge p T a b := edge rfl abc abd abe
  have bc : Edge p T b c := edge (by ext; simp [T]; tauto) bcd bce (rot abc)
  have cd : Edge p T c d := edge (by ext; simp [T]; tauto) cde (rot acd) (rot bcd)
  have de : Edge p T d e := edge (by ext; simp [T]; tauto) (rot ade) (rot bde) (rot cde)
  have ea : Edge p T e a := edge (by ext; simp [T]; tauto)
    (rot (rot abe)) (rot (rot ace)) (rot (rot ade))
  have ae := (diff (rot (rot abe))).symm
  have be := diff (rot abe)
  have ce := diff (rot ace)
  have bd := diff (rot abd)
  have ad := diff ade
  have ac := diff acd
  refine ⟨T, ?_, ?_⟩
  · simp [T, card_insert_of_notMem, diff abc, ac, ad, ae, diff bcd, bd, be,
      diff cde, ce, diff (rot cde)]
  intro i hi
  simp only [T, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact corner ea ab be.symm
  · exact corner ab bc ac
  · exact corner bc cd bd
  · exact corner cd de ce
  · exact corner de ea ad.symm

/-- The other eight points, in increasing angular order about a leftmost point. -/
private lemma angular [Fintype I] (hi : Fintype.card I = 9)
    (gp : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → det p a b c ≠ 0) :
    ∃ o : I, ∃ f : Fin 8 → I, ∀ i j, i < j → 0 < det p o (f i) (f j) := by
  obtain ⟨o, _, ho⟩ := univ.exists_min_image (fun i => (p i).1)
    (card_pos.mp (by rw [card_univ, hi]; decide))
  have left (x : I) : 0 ≤ (p x).1 - (p o).1 := sub_nonneg.mpr (ho x (mem_univ _))
  let J := {x : I // x ≠ o}
  let R := fun x y : J => 0 ≤ det p o x.val y.val
  have strict (x y : J) (h : R x y) (hne : x ≠ y) : 0 < det p o x.val y.val :=
    lt_of_le_of_ne h (gp o _ _ x.property.symm (mt Subtype.ext hne) y.property.symm).symm
  have flip (x y : J) : det p o x.val y.val = -det p o y.val x.val := by
    unfold det
    ring
  let : Std.Total R := ⟨by
    intro x y
    unfold R
    rw [flip x y]
    exact (le_total 0 (det p o y.val x.val)).symm.imp_left neg_nonneg.mpr⟩
  let : Std.Antisymm R := ⟨by
    intro x y h k
    by_contra ne
    have h' := strict x y h ne
    rw [flip] at h'
    exact (neg_pos.mp h').not_ge k⟩
  let : IsTrans J R := ⟨by
    intro x y z h k
    by_cases hxy : x = y
    · exact hxy.symm ▸ k
    by_cases hyz : y = z
    · exact hyz ▸ h
    have h₁ := strict x y h hxy
    have h₂ := strict y z k hyz
    rcases (left y.val).eq_or_lt with hy | hy
    · unfold det at h₁ h₂
      rw [← hy, mul_zero, sub_zero] at h₁
      rw [← hy, zero_mul, zero_sub] at h₂
      have hpos := (pos_of_mul_pos_right h₁ (left x.val))
      exact False.elim <| (neg_pos.mp h₂).not_ge (mul_nonneg hpos.le (left z.val))
    · change 0 ≤ det p o x.val z.val
      apply nonneg_of_mul_nonneg_left _ hy
      rw [show det p o x.val z.val * ((p y.val).1 - (p o).1) =
          det p o x.val y.val * ((p z.val).1 - (p o).1) +
          det p o y.val z.val * ((p x.val).1 - (p o).1) by unfold det; ring]
      exact add_nonneg (mul_nonneg h₁.le (left _)) (mul_nonneg h₂.le (left _))⟩
  let l := (univ : Finset J).sort R
  have hl : l.length = 8 := by
    unfold l
    rw [length_sort, card_univ]
    simp [J, Fintype.card_subtype_compl, hi]
  let g := fun i : Fin 8 => l.get (i.cast hl.symm)
  refine ⟨o, fun i => (g i).val, ?_⟩
  intro i j hij
  have hp : l.Pairwise R := pairwise_sort _ _
  refine strict _ _ (List.pairwise_iff_get.mp hp _ _ hij) ?_
  intro he
  have hn : l.Nodup := sort_nodup _ _
  exact hij.ne (Fin.ext (congrArg (@Fin.val l.length) (hn.get_inj_iff.mp he)))

/-- The sign of the middle entry agrees with one of the outer signs. -/
private structure Blend (x y z : ℚ) : Prop where
  pp : 0 < x → 0 < z → 0 < y
  nn : x < 0 → z < 0 → y < 0
  pnL : 0 < y → z < 0 → 0 < x
  npL : y < 0 → 0 < z → x < 0
  pnR : 0 < y → x < 0 → 0 < z
  npR : y < 0 → 0 < x → z < 0

private lemma blend {x y z A B C : ℚ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (eq : B * y = A * x + C * z) : Blend x y z where
  pp hx hz := pos_of_mul_pos_right (eq.symm ▸ add_pos (mul_pos ha hx) (mul_pos hc hz) :
    0 < B * y) hb.le
  nn hx hz := neg_of_mul_neg_right (eq.symm ▸ add_neg (mul_neg_of_pos_of_neg ha hx)
    (mul_neg_of_pos_of_neg hc hz) : B * y < 0) hb.le
  pnL hy hz := by
    apply pos_of_mul_pos_right _ ha.le
    linarith only [eq, mul_pos hb hy, mul_neg_of_pos_of_neg hc hz]
  npL hy hz := by
    apply neg_of_mul_neg_right _ ha.le
    linarith only [eq, mul_neg_of_pos_of_neg hb hy, mul_pos hc hz]
  pnR hy hx := by
    apply pos_of_mul_pos_right _ hc.le
    linarith only [eq, mul_pos hb hy, mul_neg_of_pos_of_neg ha hx]
  npR hy hx := by
    apply neg_of_mul_neg_right _ hc.le
    linarith only [eq, mul_neg_of_pos_of_neg hb hy, mul_pos ha hx]

private structure Quad (x y z w : ℚ) : Prop where
  xyz : Blend x y z
  xyw : Blend x y w
  xzw : Blend x z w
  yzw : Blend y z w

private lemma quad (ab : 0 < det p o a b) (ac : 0 < det p o a c)
    (ad : 0 < det p o a d) (bc : 0 < det p o b c)
    (bd : 0 < det p o b d) (cd : 0 < det p o c d) :
    Quad (det p a b c) (det p a b d) (det p a c d) (det p b c d) where
  xyz := blend ad ac ab (by unfold det; ring)
  xyw := blend bd bc ab (by unfold det; ring)
  xzw := blend cd bc ac (by unfold det; ring)
  yzw := blend cd bd ad (by unfold det; ring)

private lemma allCap
    (qabcd : Quad (det p a b c) (det p a b d) (det p a c d) (det p b c d))
    (qabce : Quad (det p a b c) (det p a b e) (det p a c e) (det p b c e))
    (qacde : Quad (det p a c d) (det p a c e) (det p a d e) (det p c d e))
    (qbcde : Quad (det p b c d) (det p b c e) (det p b d e) (det p c d e))
    (nabc : det p a b c < 0) (nbcd : det p b c d < 0) (ncde : det p c d e < 0) : Win p := by
  have nabd := qabcd.xyw.nn nabc nbcd
  have nacd := qabcd.xzw.nn nabc nbcd
  have nace := qacde.xyw.nn nacd ncde
  have nade := qacde.xzw.nn nacd ncde
  have nbce := qbcde.xyw.nn nbcd ncde
  have nbde := qbcde.xzw.nn nbcd ncde
  have nabe := qabce.xyz.nn nabc nace
  exact pentagon (rot (rot (rev nade))) (rot (rot (rev nace))) (rot (rot (rev nabe))) (rot (rot (rev nacd))) (rot (rot (rev nabd)))
    (rot (rot (rev nabc))) (rev ncde) (rev nbde) (rev nbce) (rev nbcd)

private lemma mixed2
    (qabce : Quad (det p a b c) (det p a b e) (det p a c e) (det p b c e))
    (qabde : Quad (det p a b d) (det p a b e) (det p a d e) (det p b d e))
    (qacde : Quad (det p a c d) (det p a c e) (det p a d e) (det p c d e))
    (qbcde : Quad (det p b c d) (det p b c e) (det p b d e) (det p c d e))
    (nabc : det p a b c < 0) (nbce : det p b c e < 0) (pade : 0 < det p a d e) : Win p := by
  have nabe := qabce.xyw.nn nabc nbce
  have nace := qabce.xzw.nn nabc nbce
  have nabd := qabde.xyz.npL nabe pade
  have pbde := qabde.xzw.pnR pade nabd
  have nacd := qacde.xyz.npL nace pade
  have pcde := qacde.xzw.pnR pade nacd
  have nbcd := qbcde.xyz.npL nbce pbde
  exact pentagon pade (rot (rot (rev nacd))) (rot (rot (rev nabd))) (rot (rot (rev nace))) (rot (rot (rev nabe)))
    (rot (rot (rev nabc))) (rot pcde) (rot pbde) (rev nbcd) (rev nbce)

private lemma mixed1
    (qabcd : Quad (det p a b c) (det p a b d) (det p a c d) (det p b c d))
    (qabce : Quad (det p a b c) (det p a b e) (det p a c e) (det p b c e))
    (qabde : Quad (det p a b d) (det p a b e) (det p a d e) (det p b d e))
    (qacde : Quad (det p a c d) (det p a c e) (det p a d e) (det p c d e))
    (nabd : det p a b d < 0) (nbde : det p b d e < 0) (pace : 0 < det p a c e) : Win p := by
  have nabe := qabde.xyw.nn nabd nbde
  have nade := qabde.xzw.nn nabd nbde
  have pacd := qacde.xyz.pnL pace nade
  have ncde := qacde.xzw.npR nade pacd
  have nabc := qabcd.xyz.npL nabd pacd
  have pbcd := qabcd.xzw.pnR pacd nabc
  have pbce := qabce.xzw.pnR pace nabc
  exact pentagon pace pacd (rot (rot (rev nabc))) (rot (rot (rev nade))) (rot (rot (rev nabe)))
    (rot (rot (rev nabd))) (rot (rot (rev ncde))) (rot pbce) (rot pbcd) (rev nbde)

private lemma mixed0
    (qabcd : Quad (det p a b c) (det p a b d) (det p a c d) (det p b c d))
    (qabce : Quad (det p a b c) (det p a b e) (det p a c e) (det p b c e))
    (qabde : Quad (det p a b d) (det p a b e) (det p a d e) (det p b d e))
    (qacde : Quad (det p a c d) (det p a c e) (det p a d e) (det p c d e))
    (nacd : det p a c d < 0) (ncde : det p c d e < 0) (pabe : 0 < det p a b e) : Win p := by
  have nace := qacde.xyw.nn nacd ncde
  have nade := qacde.xzw.nn nacd ncde
  have pabc := qabce.xyz.pnL pabe nace
  have nbce := qabce.xzw.npR nace pabc
  have pabd := qabde.xyz.pnL pabe nade
  have nbde := qabde.xzw.npR nade pabd
  have nbcd := qabcd.xzw.npR nacd pabc
  exact pentagon pabe pabd pabc (rot (rot (rev nade))) (rot (rot (rev nace)))
    (rot (rot (rev nacd))) (rot (rot (rev nbde))) (rot (rot (rev nbce))) (rot (rot (rev nbcd))) (rev ncde)

/- Finite sign argument. A positive triple is written P. The first rule
excludes two consecutive positive triples. The next four rules exclude a
negative chain of length five and a negative chain of length four with an
intermediate vertex on the opposite side of its chord, respectively.

In the proof the letters a through h index positions 0 through 7.
For instance ncef denotes the negation of P 2 4 5. -/
set_option maxHeartbeats 1000000 in
private lemma eight (P : Fin 8 → Fin 8 → Fin 8 → Prop)
    (cup : ∀ a b c d : Fin 8, a < b ∧ b < c ∧ c < d →
      P a b c → P b c d → False)
    (cap : ∀ a b c d e : Fin 8, a < b ∧ b < c ∧ c < d ∧ d < e →
      ¬ P a b c → ¬ P b c d → ¬ P c d e → False)
    (mix₁ : ∀ a b c d e : Fin 8, a < b ∧ b < c ∧ c < d ∧ d < e →
      ¬ P a c d → ¬ P c d e → P a b e → False)
    (mix₂ : ∀ a b c d e : Fin 8, a < b ∧ b < c ∧ c < d ∧ d < e →
      ¬ P a b d → ¬ P b d e → P a c e → False)
    (mix₃ : ∀ a b c d e : Fin 8, a < b ∧ b < c ∧ c < d ∧ d < e →
      ¬ P a b c → ¬ P b c e → P a d e → False) : False := by
  have r1 (pefh : P 4 5 7) (nefg : ¬ P 4 5 6) : False := by
    have ncef : ¬ P 2 4 5 := fun h => cup 2 4 5 7 (by decide) h pefh
    have ndef : ¬ P 3 4 5 := fun h => cup 3 4 5 7 (by decide) h pefh
    have pbce : P 1 2 4 := Classical.byContradiction (fun h => cap 1 2 4 5 6 (by decide) h ncef nefg)
    have ncdg : ¬ P 2 3 6 := mix₁ 2 3 4 5 6 (by decide) ncef nefg
    have nabc : ¬ P 0 1 2 := fun h => cup 0 1 2 4 (by decide) h pbce
    have pcde : P 2 3 4 := Classical.byContradiction (fun h => cap 2 3 4 5 6 (by decide) h ndef nefg)
    have nbcd : ¬ P 1 2 3 := fun h => cup 1 2 3 4 (by decide) h pcde
    exact cap 0 1 2 3 6 (by decide) nabc nbcd ncdg
  have r2 (ndef : ¬ P 3 4 5) (nceg : ¬ P 2 4 6) (nefg : ¬ P 4 5 6) : False := by
    have pbde : P 1 3 4 := Classical.byContradiction (fun h => cap 1 3 4 5 6 (by decide) h ndef nefg)
    have nabd : ¬ P 0 1 3 := fun h => cup 0 1 3 4 (by decide) h pbde
    have pcde : P 2 3 4 := Classical.byContradiction (fun h => cap 2 3 4 5 6 (by decide) h ndef nefg)
    have nefh : ¬ P 4 5 7 := fun h => r1 h nefg
    have nbcd : ¬ P 1 2 3 := fun h => cup 1 2 3 4 (by decide) h pcde
    have ndgh : ¬ P 3 6 7 := mix₃ 3 4 5 6 7 (by decide) ndef nefh
    have pcdg : P 2 3 6 := Classical.byContradiction (fun h => cap 1 2 3 6 7 (by decide) nbcd h ndgh)
    have pcef : P 2 4 5 := Classical.byContradiction (fun h => mix₁ 2 3 4 5 6 (by decide) h nefg pcdg)
    have nbce : ¬ P 1 2 4 := fun h => cup 1 2 4 5 (by decide) h pcef
    have nbdg : ¬ P 1 3 6 := mix₂ 1 2 3 4 6 (by decide) nbce nceg
    exact cap 0 1 3 6 7 (by decide) nabd nbdg ndgh
  have r3 (pegh : P 4 6 7) (nefg : ¬ P 4 5 6) : False := by
    have nceg : ¬ P 2 4 6 := fun h => cup 2 4 6 7 (by decide) h pegh
    have ndeg : ¬ P 3 4 6 := fun h => cup 3 4 6 7 (by decide) h pegh
    have nefh : ¬ P 4 5 7 := fun h => r1 h nefg
    have pdef : P 3 4 5 := Classical.byContradiction (fun h => r2 h nceg nefg)
    have nbde : ¬ P 1 3 4 := fun h => cup 1 3 4 5 (by decide) h pdef
    have nbcg : ¬ P 1 2 6 := mix₁ 1 2 3 4 6 (by decide) nbde ndeg
    have ncde : ¬ P 2 3 4 := fun h => cup 2 3 4 5 (by decide) h pdef
    have pbcd : P 1 2 3 := Classical.byContradiction (fun h => cap 1 2 3 4 6 (by decide) h ncde ndeg)
    have nabc : ¬ P 0 1 2 := fun h => cup 0 1 2 3 (by decide) h pbcd
    have pcgh : P 2 6 7 := Classical.byContradiction (fun h => cap 0 1 2 6 7 (by decide) nabc nbcg h)
    have pcef : P 2 4 5 := Classical.byContradiction (fun h => mix₃ 2 4 5 6 7 (by decide) h nefh pcgh)
    have pbce : P 1 2 4 := Classical.byContradiction (fun h => cap 0 1 2 4 6 (by decide) nabc h nceg)
    exact cup 1 2 4 5 (by decide) pbce pcef
  have r4 (ncef : ¬ P 2 4 5) (nbde : ¬ P 1 3 4) (pfgh : P 5 6 7) : False := by
    have ndfg : ¬ P 3 5 6 := fun h => cup 3 5 6 7 (by decide) h pfgh
    have nefg : ¬ P 4 5 6 := fun h => cup 4 5 6 7 (by decide) h pfgh
    have nefh : ¬ P 4 5 7 := fun h => r1 h nefg
    have ncgh : ¬ P 2 6 7 := mix₃ 2 4 5 6 7 (by decide) ncef nefh
    have pbce : P 1 2 4 := Classical.byContradiction (fun h => cap 1 2 4 5 6 (by decide) h ncef nefg)
    have pace : P 0 2 4 := Classical.byContradiction (fun h => cap 0 2 4 5 6 (by decide) h ncef nefg)
    have nabc : ¬ P 0 1 2 := fun h => cup 0 1 2 4 (by decide) h pbce
    have pabd : P 0 1 3 := Classical.byContradiction (fun h => mix₂ 0 1 2 3 4 (by decide) h nbde pace)
    have nbdf : ¬ P 1 3 5 := cup 0 1 3 5 (by decide) pabd
    have pbcg : P 1 2 6 := Classical.byContradiction (fun h => cap 0 1 2 6 7 (by decide) nabc h ncgh)
    exact mix₁ 1 2 3 5 6 (by decide) nbdf ndfg pbcg
  have r5 (pdef : P 3 4 5) (pfgh : P 5 6 7) : False := by
    have nbde : ¬ P 1 3 4 := fun h => cup 1 3 4 5 (by decide) h pdef
    have nefg : ¬ P 4 5 6 := cup 3 4 5 6 (by decide) pdef
    have ncfg : ¬ P 2 5 6 := fun h => cup 2 5 6 7 (by decide) h pfgh
    have ndfg : ¬ P 3 5 6 := fun h => cup 3 5 6 7 (by decide) h pfgh
    have ncde : ¬ P 2 3 4 := fun h => cup 2 3 4 5 (by decide) h pdef
    have negh : ¬ P 4 6 7 := fun h => r3 h nefg
    have pcef : P 2 4 5 := Classical.byContradiction (fun h => r4 h nbde pfgh)
    have nace : ¬ P 0 2 4 := fun h => cup 0 2 4 5 (by decide) h pcef
    have pceg : P 2 4 6 := Classical.byContradiction (fun h => cap 0 2 4 6 7 (by decide) nace h negh)
    have pcdf : P 2 3 5 := Classical.byContradiction (fun h => mix₂ 2 3 4 5 6 (by decide) h ndfg pceg)
    have nacd : ¬ P 0 2 3 := fun h => cup 0 2 3 5 (by decide) h pcdf
    have nbcd : ¬ P 1 2 3 := fun h => cup 1 2 3 5 (by decide) h pcdf
    have nabe : ¬ P 0 1 4 := mix₁ 0 1 2 3 4 (by decide) nacd ncde
    have pabc : P 0 1 2 := Classical.byContradiction (fun h => cap 0 1 2 3 4 (by decide) h nbcd ncde)
    have nbcf : ¬ P 1 2 5 := cup 0 1 2 5 (by decide) pabc
    have pbeg : P 1 4 6 := Classical.byContradiction (fun h => cap 0 1 4 6 7 (by decide) nabe h negh)
    exact mix₂ 1 2 4 5 6 (by decide) nbcf ncfg pbeg
  have nfgh : ¬ P 5 6 7 := by
    intro pfgh
    have ncfg : ¬ P 2 5 6 := fun h => cup 2 5 6 7 (by decide) h pfgh
    have nefg : ¬ P 4 5 6 := fun h => cup 4 5 6 7 (by decide) h pfgh
    have nefh : ¬ P 4 5 7 := fun h => r1 h nefg
    have ndef : ¬ P 3 4 5 := fun h => r5 h pfgh
    have ndgh : ¬ P 3 6 7 := mix₃ 3 4 5 6 7 (by decide) ndef nefh
    have pbde : P 1 3 4 := Classical.byContradiction (fun h => cap 1 3 4 5 7 (by decide) h ndef nefh)
    have pade : P 0 3 4 := Classical.byContradiction (fun h => cap 0 3 4 5 7 (by decide) h ndef nefh)
    have nabd : ¬ P 0 1 3 := fun h => cup 0 1 3 4 (by decide) h pbde
    have pceg : P 2 4 6 := Classical.byContradiction (fun h => r2 ndef h nefg)
    have pbdg : P 1 3 6 := Classical.byContradiction (fun h => cap 0 1 3 6 7 (by decide) nabd h ndgh)
    have pbcf : P 1 2 5 := Classical.byContradiction (fun h => mix₂ 1 2 3 5 6 (by decide) h ncfg pbdg)
    have nbce : ¬ P 1 2 4 := fun h => cup 1 2 4 6 (by decide) h pceg
    have nabc : ¬ P 0 1 2 := fun h => cup 0 1 2 5 (by decide) h pbcf
    exact mix₃ 0 1 2 3 4 (by decide) nabc nbce pade
  have r7 (nbce : ¬ P 1 2 4) (ndef : ¬ P 3 4 5) : False := by
    have pefg : P 4 5 6 := Classical.byContradiction (fun h => cap 3 4 5 6 7 (by decide) ndef h nfgh)
    have ncef : ¬ P 2 4 5 := fun h => cup 2 4 5 6 (by decide) h pefg
    have nbdf : ¬ P 1 3 5 := mix₂ 1 2 3 4 5 (by decide) nbce ncef
    have pabc : P 0 1 2 := Classical.byContradiction (fun h => cap 0 1 2 4 5 (by decide) h nbce ncef)
    have pdfg : P 3 5 6 := Classical.byContradiction (fun h => cap 1 3 5 6 7 (by decide) nbdf h nfgh)
    have ncdf : ¬ P 2 3 5 := fun h => cup 2 3 5 6 (by decide) h pdfg
    have nbcd : ¬ P 1 2 3 := cup 0 1 2 3 (by decide) pabc
    have pdfh : P 3 5 7 := Classical.byContradiction (fun h => cap 1 2 3 5 7 (by decide) nbcd ncdf h)
    have pcde : P 2 3 4 := Classical.byContradiction (fun h => cap 1 2 3 4 5 (by decide) nbcd h ndef)
    have nacd : ¬ P 0 2 3 := fun h => cup 0 2 3 4 (by decide) h pcde
    have ndeg : ¬ P 3 4 6 := cup 2 3 4 6 (by decide) pcde
    have pegh : P 4 6 7 := Classical.byContradiction (fun h => mix₂ 3 4 5 6 7 (by decide) ndeg h pdfh)
    have nabf : ¬ P 0 1 5 := mix₁ 0 1 2 3 5 (by decide) nacd ncdf
    have nceg : ¬ P 2 4 6 := fun h => cup 2 4 6 7 (by decide) h pegh
    have nbfg : ¬ P 1 5 6 := mix₃ 1 2 4 5 6 (by decide) nbce nceg
    exact cap 0 1 5 6 7 (by decide) nabf nbfg nfgh
  have r8 (ncfg : ¬ P 2 5 6) (nbdf : ¬ P 1 3 5) (ndef : ¬ P 3 4 5) : False := by
    have pacf : P 0 2 5 := Classical.byContradiction (fun h => cap 0 2 5 6 7 (by decide) h ncfg nfgh)
    have pbcf : P 1 2 5 := Classical.byContradiction (fun h => cap 1 2 5 6 7 (by decide) h ncfg nfgh)
    have pabd : P 0 1 3 := Classical.byContradiction (fun h => mix₂ 0 1 2 3 5 (by decide) h nbdf pacf)
    have pbde : P 1 3 4 := Classical.byContradiction (fun h => mix₁ 1 2 3 4 5 (by decide) h ndef pbcf)
    exact cup 0 1 3 4 (by decide) pabd pbde
  have r9 (pdfg : P 3 5 6) (ndef : ¬ P 3 4 5) : False := by
    have nbdf : ¬ P 1 3 5 := fun h => cup 1 3 5 6 (by decide) h pdfg
    have ncdf : ¬ P 2 3 5 := fun h => cup 2 3 5 6 (by decide) h pdfg
    have pbce : P 1 2 4 := Classical.byContradiction (fun h => r7 h ndef)
    have pcfg : P 2 5 6 := Classical.byContradiction (fun h => r8 h nbdf ndef)
    have nceg : ¬ P 2 4 6 := cup 1 2 4 6 (by decide) pbce
    have nbcf : ¬ P 1 2 5 := fun h => cup 1 2 5 6 (by decide) h pcfg
    have nabc : ¬ P 0 1 2 := fun h => cup 0 1 2 4 (by decide) h pbce
    have pbcd : P 1 2 3 := Classical.byContradiction (fun h => cap 0 1 2 3 5 (by decide) nabc h ncdf)
    have pcfh : P 2 5 7 := Classical.byContradiction (fun h => cap 0 1 2 5 7 (by decide) nabc nbcf h)
    have ncde : ¬ P 2 3 4 := cup 1 2 3 4 (by decide) pbcd
    have pdeg : P 3 4 6 := Classical.byContradiction (fun h => mix₃ 2 3 4 5 6 (by decide) ncde h pcfg)
    have pegh : P 4 6 7 := Classical.byContradiction (fun h => mix₂ 2 4 5 6 7 (by decide) nceg h pcfh)
    exact cup 3 4 6 7 (by decide) pdeg pegh
  have pdef : P 3 4 5 := by
    by_contra ndef
    have pbce : P 1 2 4 := Classical.byContradiction (fun h => r7 h ndef)
    have ndfg : ¬ P 3 5 6 := fun h => r9 h ndef
    have pcdf : P 2 3 5 := Classical.byContradiction (fun h => cap 2 3 5 6 7 (by decide) h ndfg nfgh)
    have nbcd : ¬ P 1 2 3 := fun h => cup 1 2 3 5 (by decide) h pcdf
    have padf : P 0 3 5 := Classical.byContradiction (fun h => cap 0 3 5 6 7 (by decide) h ndfg nfgh)
    have nabc : ¬ P 0 1 2 := fun h => cup 0 1 2 4 (by decide) h pbce
    have pcdh : P 2 3 7 := Classical.byContradiction (fun h => cap 0 1 2 3 7 (by decide) nabc nbcd h)
    have pbcf : P 1 2 5 := Classical.byContradiction (fun h => mix₃ 0 1 2 3 5 (by decide) nabc h padf)
    have pcfg : P 2 5 6 := Classical.byContradiction (fun h => mix₁ 2 3 5 6 7 (by decide) h nfgh pcdh)
    exact cup 1 2 5 6 (by decide) pbcf pcfg
  have nefg : ¬ P 4 5 6 := by
    intro pefg
    have ndef : ¬ P 3 4 5 := fun h => cup 3 4 5 6 (by decide) h pefg
    exact ndef pdef
  have ncde : ¬ P 2 3 4 := by
    intro pcde
    have ndef : ¬ P 3 4 5 := cup 2 3 4 5 (by decide) pcde
    exact ndef pdef
  have pbef : P 1 4 5 := Classical.byContradiction (fun h => cap 1 4 5 6 7 (by decide) h nefg nfgh)
  have pcef : P 2 4 5 := Classical.byContradiction (fun h => cap 2 4 5 6 7 (by decide) h nefg nfgh)
  have paef : P 0 4 5 := Classical.byContradiction (fun h => cap 0 4 5 6 7 (by decide) h nefg nfgh)
  have nbce : ¬ P 1 2 4 := by
    intro pbce
    have ncef : ¬ P 2 4 5 := cup 1 2 4 5 (by decide) pbce
    exact ncef pcef
  have pdfg : P 3 5 6 := by
    by_contra ndfg
    have pcdf : P 2 3 5 := Classical.byContradiction (fun h => cap 2 3 5 6 7 (by decide) h ndfg nfgh)
    have nacd : ¬ P 0 2 3 := fun h => cup 0 2 3 5 (by decide) h pcdf
    have pdeh : P 3 4 7 := Classical.byContradiction (fun h => cap 0 2 3 4 7 (by decide) nacd ncde h)
    exact mix₁ 3 4 5 6 7 (by decide) ndfg nfgh pdeh
  have ncdf : ¬ P 2 3 5 := by
    intro pcdf
    have ndfg : ¬ P 3 5 6 := cup 2 3 5 6 (by decide) pcdf
    exact ndfg pdfg
  have pbcd : P 1 2 3 := Classical.byContradiction (fun h => mix₃ 1 2 3 4 5 (by decide) h ncdf pbef)
  have nabc : ¬ P 0 1 2 := by
    intro pabc
    have nbcd : ¬ P 1 2 3 := cup 0 1 2 3 (by decide) pabc
    exact nbcd pbcd
  have pceh : P 2 4 7 := Classical.byContradiction (fun h => cap 0 1 2 4 7 (by decide) nabc nbce h)
  have pbcf : P 1 2 5 := Classical.byContradiction (fun h => mix₃ 0 1 2 4 5 (by decide) nabc h paef)
  have pcfg : P 2 5 6 := Classical.byContradiction (fun h => mix₁ 2 4 5 6 7 (by decide) h nfgh pceh)
  exact cup 1 2 5 6 (by decide) pbcf pcfg

private lemma nine [Fintype I] (hi : Fintype.card I = 9)
    (gp : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → det p a b c ≠ 0) : Win p := by
  obtain ⟨o, f, hf⟩ := angular hi gp
  have Q {a b c d : Fin 8} (ab : a < b) (bc : b < c) (cd : c < d) :
      Quad (det p (f a) (f b) (f c)) (det p (f a) (f b) (f d))
        (det p (f a) (f c) (f d)) (det p (f b) (f c) (f d)) :=
    quad (hf a b ab) (hf a c (ab.trans bc)) (hf a d (ab.trans (bc.trans cd)))
      (hf b c bc) (hf b d (bc.trans cd)) (hf c d cd)
  have N {a b c : Fin 8} (ab : a < b) (bc : b < c) (h : ¬ 0 < det p (f a) (f b) (f c)) :
      det p (f a) (f b) (f c) < 0 :=
    lt_of_le_of_ne (not_lt.mp h) (gp _ _ _ (diff (rot (hf a b ab)))
      (diff (rot (hf b c bc))) (diff (rot (hf a c (ab.trans bc)))))
  by_contra hw
  refine eight (fun i j k => 0 < det p (f i) (f j) (f k)) ?_ ?_ ?_ ?_ ?_
  · rintro a b c d ⟨ab, bc, cd⟩ x w
    have q := Q ab bc cd
    exact hw (pentagon (hf a b ab) (hf a c (ab.trans bc)) (hf a d (ab.trans (bc.trans cd)))
      (hf b c bc) (hf b d (bc.trans cd)) (hf c d cd) x (q.xyw.pp x w) (q.xzw.pp x w) w)
  · rintro a b c d e ⟨ab, bc, cd, de⟩ x y z
    exact hw (allCap (Q ab bc cd) (Q ab bc (cd.trans de)) (Q (ab.trans bc) cd de)
      (Q bc cd de) (N ab bc x) (N bc cd y) (N cd de z))
  · rintro a b c d e ⟨ab, bc, cd, de⟩ x y z
    exact hw (mixed0 (Q ab bc cd) (Q ab bc (cd.trans de)) (Q ab (bc.trans cd) de)
      (Q (ab.trans bc) cd de) (N (ab.trans bc) cd x) (N cd de y) z)
  · rintro a b c d e ⟨ab, bc, cd, de⟩ x y z
    exact hw (mixed1 (Q ab bc cd) (Q ab bc (cd.trans de)) (Q ab (bc.trans cd) de)
      (Q (ab.trans bc) cd de) (N ab (bc.trans cd) x) (N (bc.trans cd) de y) z)
  · rintro a b c d e ⟨ab, bc, cd, de⟩ x y z
    exact hw (mixed2 (Q ab bc (cd.trans de)) (Q ab (bc.trans cd) de)
      (Q (ab.trans bc) cd de) (Q bc cd de) (N ab bc x) (N bc (cd.trans de) y) z)

end NinePoints

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos107_erdos_107_R3_H2_R1.H1
  intro orient I inst hi p gp
  exact NinePoints.nine (p := p) hi gp
