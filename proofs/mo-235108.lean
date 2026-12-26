import OMAStatements.S_mo_235108

/-!
The snake recipe on every page of the spectral sequences of a strict exact sequence.
-/

namespace OMA.S_mo_235108

section one
variable {M : Type} [AddCommGroup M] (S : FD M)

lemma F_mono {p p' : ℤ} (h : p ≤ p') {x : M} (hx : x ∈ S.F p') : x ∈ S.F p := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    refine ih (by omega) (S.anti _ ?_)
    rw [add_assoc]; exact_mod_cast hx

lemma mem_Z {r p : ℤ} {x : M} : x ∈ Z S r p ↔ x ∈ S.F p ∧ S.D x ∈ S.F (p + r) := Iff.rfl

lemma D_mem {p p' : ℤ} (h : p' ≤ p + 1) {x : M} (hx : x ∈ S.F p) : S.D x ∈ S.F p' :=
  F_mono S h (S.raise p x hx)

lemma mem_Bd {r p : ℤ} {x : M} : x ∈ Bd S r p ↔ ∃ u w, u ∈ S.F (p + 1) ∧ S.D u ∈ S.F (p + r) ∧
    w ∈ S.F (p - r + 1) ∧ S.D w ∈ S.F p ∧ x = u + S.D w := by
  unfold Bd
  rw [AddSubgroup.mem_sup]
  have e1 : p + 1 + (r - 1) = p + r := by ring
  have e2 : p - r + 1 + (r - 1) = p := by ring
  constructor
  · rintro ⟨u, hu, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_Z S).1 hu
    obtain ⟨h3, h4⟩ := (mem_Z S).1 hw
    rw [e1] at h2
    rw [e2] at h4
    exact ⟨u, w, h1, h2, h3, h4, rfl⟩
  · rintro ⟨u, w, h1, h2, h3, h4, rfl⟩
    refine ⟨u, (mem_Z S).2 ⟨h1, ?_⟩, _, ⟨w, (mem_Z S).2 ⟨h3, ?_⟩, rfl⟩, rfl⟩
    · rw [e1]; exact h2
    · rw [e2]; exact h4

lemma cl_eq {r p : ℤ} {x y : M} (hx : x ∈ Z S r p) (hy : y ∈ Z S r p) :
    cl S r p x hx = cl S r p y hy ↔ x - y ∈ Bd S r p := by
  unfold cl
  rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  simp [neg_add_eq_sub]

lemma cl_zero {r p : ℤ} {x : M} (hx : x ∈ Z S r p) :
    cl S r p x hx = 0 ↔ x ∈ Bd S r p := by
  unfold cl
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

lemma cl_surj {r p : ℤ} (e : E S r p) : ∃ x hx, cl S r p x hx = e := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective e
  exact ⟨x, hx, rfl⟩

lemma cl_add {r p : ℤ} {x y : M} (hx : x ∈ Z S r p) (hy : y ∈ Z S r p) :
    cl S r p (x + y) (add_mem hx hy) = cl S r p x hx + cl S r p y hy := rfl

lemma cl_neg {r p : ℤ} {x : M} (hx : x ∈ Z S r p) :
    cl S r p (-x) (neg_mem hx) = - cl S r p x hx := rfl

lemma D_Z {r p p' : ℤ} (h : p' = p + r) (hr : 0 ≤ r) {x : M} (hx : x ∈ Z S r p) :
    S.D x ∈ Z S r p' := by
  subst h
  refine (mem_Z S).2 ⟨hx.2, ?_⟩
  rw [S.D_sq]
  exact zero_mem _

lemma D_Bd {r p p' : ℤ} (h : p' = p + r) {x : M} (hx : x ∈ Bd S r p) : S.D x ∈ Bd S r p' := by
  subst h
  obtain ⟨u, w, h1, h2, -, -, rfl⟩ := (mem_Bd S).1 hx
  refine (mem_Bd S).2 ⟨0, u, zero_mem _, by simp [zero_mem], F_mono S (by omega) h1, h2, ?_⟩
  simp [S.D_sq]

/-- A homomorphism out of a page from a relation on representatives. -/
lemma exists_hom {N : Type} [AddCommGroup N] {r p : ℤ} (R : M → N → Prop)
    (ex : ∀ x ∈ Z S r p, ∃ y, R x y) (add : ∀ x x' y y', R x y → R x' y' → R (x + x') (y + y'))
    (neg : ∀ x y, R x y → R (-x) (-y)) (van : ∀ x y, x ∈ Bd S r p → R x y → y = 0) :
    ∃! f : E S r p →+ N, ∀ x hx y, R x y → f (cl S r p x hx) = y := by
  classical
  have uniq : ∀ x x' y y', R x y → R x' y' → x - x' ∈ Bd S r p → y = y' := by
    intro x x' y y' h h' hd
    have := van _ _ (by rw [← sub_eq_add_neg]; exact hd) (add _ _ _ _ h (neg _ _ h'))
    rw [← sub_eq_add_neg] at this
    exact sub_eq_zero.1 this
  choose f hf using ex
  let f0 : Z S r p →+ N := AddMonoidHom.mk' (fun x => f x x.2) (by
    intro a b
    refine uniq _ _ _ _ (hf _ _) (add _ _ _ _ (hf a a.2) (hf b b.2)) ?_
    simp [zero_mem])
  refine ⟨QuotientAddGroup.lift _ f0 ?_, ?_, ?_⟩
  · intro x hx
    exact van _ _ (AddSubgroup.mem_addSubgroupOf.1 hx) (hf x x.2)
  · intro x hx y hy
    exact uniq _ _ _ _ (hf x hx) hy (by simp [zero_mem])
  · intro g hg
    ext e
    obtain ⟨x, hx⟩ := e
    exact hg x hx _ (hf x hx)

lemma diff_exists {r p : ℤ} (hr : 2 ≤ r) :
    ∃! d : E S r p →+ E S r (p + r), IsDiff S r p (p + r) d := by
  have h := exists_hom S (r := r) (p := p) (N := E S r (p + r))
    (fun x y => ∃ hx', cl S r (p + r) (S.D x) hx' = y)
    (fun x hx => ⟨_, D_Z S rfl (by omega) hx, rfl⟩)
    (by
      rintro x x' _ _ ⟨h1, rfl⟩ ⟨h2, rfl⟩
      refine ⟨by rw [map_add]; exact add_mem h1 h2, ?_⟩
      rw [← cl_add]
      congr 1
      exact map_add _ _ _)
    (by
      rintro x _ ⟨h1, rfl⟩
      refine ⟨by rw [map_neg]; exact neg_mem h1, ?_⟩
      rw [← cl_neg]
      congr 1
      exact map_neg _ _)
    (by
      rintro x _ hx ⟨h1, rfl⟩
      exact (cl_zero S h1).2 (D_Bd S rfl hx))
  refine (existsUnique_congr fun d => ?_).1 h
  constructor
  · intro H x hx hx'; exact H x hx _ ⟨hx', rfl⟩
  · rintro H x hx _ ⟨hx', rfl⟩; exact H x hx hx'

lemma ker_d {r p : ℤ} (hr : 2 ≤ r) (d : E S r p →+ E S r (p + r)) (hd : IsDiff S r p (p + r) d)
    (x : M) (hx : x ∈ Z S r p) : d (cl S r p x hx) = 0 ↔
      ∃ z, z ∈ Z S (r + 1) p ∧ ∃ hz, cl S r p z hz = cl S r p x hx := by
  rw [hd x hx (D_Z S rfl (by omega) hx), cl_zero]
  constructor
  · intro h
    obtain ⟨u, w, h1, h2, h3, h4, h5⟩ := (mem_Bd S).1 h
    have hw : w ∈ S.F (p + 1) := F_mono S (by omega) h3
    have hz : x - w ∈ Z S (r + 1) p := by
      refine (mem_Z S).2 ⟨sub_mem hx.1 (F_mono S (by omega) hw), ?_⟩
      rw [map_sub, h5, add_sub_cancel_right]
      exact F_mono S (by omega) h1
    refine ⟨x - w, hz, (mem_Z S).2 ⟨hz.1, F_mono S (by omega) hz.2⟩, ?_⟩
    rw [cl_eq, mem_Bd]
    refine ⟨-w, 0, neg_mem hw, ?_, zero_mem _, by simp [zero_mem], by simp⟩
    rw [map_neg]; exact neg_mem h4
  · rintro ⟨z, hz, hz', h⟩
    rw [cl_eq] at h
    have h2 := D_Bd S (p' := p + r) rfl h
    have h3 : S.D z ∈ Bd S r (p + r) := by
      refine (mem_Bd S).2 ⟨S.D z, 0, F_mono S (by omega) hz.2, by simp [S.D_sq, zero_mem],
        zero_mem _, by simp [zero_mem], by simp⟩
    have h4 := sub_mem h3 h2
    rwa [map_sub, sub_sub_cancel] at h4

lemma im_d {r p : ℤ} (hr : 2 ≤ r) (d : E S r (p - r) →+ E S r p) (hd : IsDiff S r (p - r) p d)
    (z : M) (hz : z ∈ Z S (r + 1) p) (hz' : z ∈ Z S r p) : cl S (r + 1) p z hz = 0 ↔
      ∃ y, d y = cl S r p z hz' := by
  rw [cl_zero]
  constructor
  · intro h
    obtain ⟨u, w, h1, h2, h3, h4, h5⟩ := (mem_Bd S).1 h
    have hw : w ∈ Z S r (p - r) :=
      (mem_Z S).2 ⟨F_mono S (by omega) h3, F_mono S (by omega) h4⟩
    refine ⟨cl S r (p - r) w hw, ?_⟩
    rw [hd w hw (D_Z S (by ring) (by omega) hw), cl_eq, h5, mem_Bd]
    refine ⟨-u, 0, neg_mem h1, ?_, zero_mem _, by simp [zero_mem], by simp⟩
    rw [map_neg]; exact neg_mem (F_mono S (by omega) h2)
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw, rfl⟩ := cl_surj S y
    rw [hd w hw (D_Z S (by ring) (by omega) hw), cl_eq] at hy
    obtain ⟨u, t, h1, h2, h3, h4, h5⟩ := (mem_Bd S).1 hy
    have e : z = -u + S.D (w - t) := by
      rw [map_sub]
      have : z = S.D w - (S.D w - z) := by abel
      rw [this, h5]; abel
    refine (mem_Bd S).2 ⟨-u, w - t, neg_mem h1, ?_, ?_, ?_, e⟩
    · have : S.D (-u) = S.D z := by rw [e, map_add, S.D_sq, add_zero]
      rw [this]; exact hz.2
    · exact sub_mem (F_mono S (by omega) hw.1) (F_mono S (by omega) h3)
    · rw [map_sub]
      exact sub_mem (F_mono S (by omega) hw.2) h4

end one

section two
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {SA : FD A} {SB : FD B} {SC : FD C} (T : SES SA SB SC)

/-- Existence of the snake data. -/
lemma snake {r p : ℤ} (hr : 1 ≤ r) (c : C) (hc : c ∈ Z SC r p) : ∃ a b b', b ∈ SB.F p ∧
    b' ∈ SB.F (p + r) ∧ T.i a = SB.D b - b' ∧ T.q b = c := by
  obtain ⟨b, hb, hq⟩ := T.lift p c hc.1
  obtain ⟨b', hb', hq'⟩ := T.lift (p + r) (SC.D c) hc.2
  obtain ⟨a, ha⟩ := (T.exact (SB.D b - b')).1 (by rw [map_sub, T.q_D, hq, hq', sub_self])
  exact ⟨a, b, b', hb, hb', ha, hq⟩

lemma snake_Z {r p : ℤ} (hr : 1 ≤ r) {a : A} {b b' : B} (hb : b ∈ SB.F p)
    (hb' : b' ∈ SB.F (p + r)) (h : T.i a = SB.D b - b') : a ∈ Z SA r (p + 1) := by
  refine (mem_Z SA).2 ⟨?_, ?_⟩
  · rw [← T.i_F, h]
    exact sub_mem (SB.raise p b hb) (F_mono SB (by omega) hb')
  · rw [← T.i_F, T.i_D, h, map_sub, SB.D_sq, zero_sub]
    exact neg_mem (D_mem SB (by omega) hb')

lemma snake_van {r p : ℤ} (hr : 2 ≤ r) {a : A} {b b' : B} (hb : b ∈ SB.F p)
    (hb' : b' ∈ SB.F (p + r)) (h : T.i a = SB.D b - b') (hc : T.q b ∈ Bd SC r p) :
    a ∈ Bd SA r (p + 1) := by
  obtain ⟨u, c0, h1, h2, h3, h4, h5⟩ := (mem_Bd SC).1 hc
  obtain ⟨bu, hbu, qbu⟩ := T.lift _ _ h1
  obtain ⟨b0, hb0, qb0⟩ := T.lift _ _ h3
  obtain ⟨β, hβ, qβ⟩ := T.lift _ _ h4
  obtain ⟨a0, ha0⟩ := (T.exact (SB.D b0 - β)).1 (by rw [map_sub, T.q_D, qb0, qβ, sub_self])
  obtain ⟨a1, ha1⟩ := (T.exact (b - bu - β)).1 (by rw [map_sub, map_sub, qbu, qβ, h5]; abel)
  have fa0 : a0 ∈ SA.F (p - r + 2) := by
    rw [← T.i_F, ha0]
    exact sub_mem (D_mem SB (by omega) hb0) (F_mono SB (by omega) hβ)
  have fa1 : a1 ∈ SA.F p := by
    rw [← T.i_F, ha1]
    exact sub_mem (sub_mem hb (F_mono SB (by omega) hbu)) hβ
  have haZ := snake_Z T (by omega) hb hb' h
  have e1 : T.i (a - SA.D (a1 - a0)) = SB.D bu - b' := by
    rw [map_sub, T.i_D, map_sub, h, ha0, ha1]
    simp only [map_sub, SB.D_sq]
    abel
  refine (mem_Bd SA).2 ⟨a - SA.D (a1 - a0), a1 - a0, ?_, ?_, ?_, ?_, by abel⟩
  · rw [← T.i_F, e1]
    exact sub_mem (D_mem SB (by omega) hbu) (F_mono SB (by omega) hb')
  · rw [map_sub, SA.D_sq, sub_zero]; exact haZ.2
  · exact sub_mem (F_mono SA (by omega) fa1) (F_mono SA (by omega) fa0)
  · have e2 : SA.D (a1 - a0) = a - (a - SA.D (a1 - a0)) := by abel
    rw [e2]
    refine sub_mem haZ.1 ?_
    rw [← T.i_F, e1]
    exact sub_mem (D_mem SB (by omega) hbu) (F_mono SB (by omega) hb')

lemma bock_exists {r p : ℤ} (hr : 2 ≤ r) :
    ∃! δ : E SC r p →+ E SA r (p + 1), IsBock T r p (p + 1) δ := by
  have h := exists_hom SC (r := r) (p := p) (N := E SA r (p + 1))
    (fun c y => ∃ a b b', b ∈ SB.F p ∧ b' ∈ SB.F (p + r) ∧ T.i a = SB.D b - b' ∧ T.q b = c ∧
      ∃ ha, cl SA r (p + 1) a ha = y)
    (by
      intro c hc
      obtain ⟨a, b, b', h1, h2, h3, h4⟩ := snake T (by omega) c hc
      exact ⟨_, a, b, b', h1, h2, h3, h4, snake_Z T (by omega) h1 h2 h3, rfl⟩)
    (by
      rintro _ _ _ _ ⟨a, b, b', h1, h2, h3, rfl, h5, rfl⟩ ⟨a', d, d', k1, k2, k3, rfl, k5, rfl⟩
      refine ⟨a + a', b + d, b' + d', add_mem h1 k1, add_mem h2 k2, ?_, map_add _ _ _,
        add_mem h5 k5, rfl⟩
      rw [map_add, map_add, h3, k3]; abel)
    (by
      rintro _ _ ⟨a, b, b', h1, h2, h3, rfl, h5, rfl⟩
      refine ⟨-a, -b, -b', neg_mem h1, neg_mem h2, ?_, map_neg _ _, neg_mem h5, rfl⟩
      rw [map_neg, map_neg, h3]; abel)
    (by
      rintro _ _ hc ⟨a, b, b', h1, h2, h3, rfl, h5, rfl⟩
      exact (cl_zero SA h5).2 (snake_van T hr h1 h2 h3 hc))
  refine (existsUnique_congr fun d => ?_).1 h
  constructor
  · intro H a b b' h1 h2 h3 hc ha
    exact H _ hc _ ⟨a, b, b', h1, h2, h3, rfl, ha, rfl⟩
  · rintro H _ hc _ ⟨a, b, b', h1, h2, h3, rfl, ha, rfl⟩
    exact H a b b' h1 h2 h3 hc ha

end two

end OMA.S_mo_235108

open OMA.S_mo_235108 in
theorem OMA.solution : type_of% @OMA.S_mo_235108.main := by
  constructor
  · intro M _ S r p hr
    exact ⟨diff_exists S hr, fun d hd x hx => ker_d S hr d hd x hx,
      fun d hd z hz hz' => im_d S hr d hd z hz hz'⟩
  · intro A B C _ _ _ SA SB SC T r p hr
    refine ⟨bock_exists T hr, ?_, ?_⟩
    · intro dC dA δ δ' h1 h2 h3 h4 x
      obtain ⟨c, hc, rfl⟩ := cl_surj SC x
      obtain ⟨a, b, b', k1, k2, k3, rfl⟩ := snake T (by omega) c hc
      have ha := snake_Z T (by omega) k1 k2 k3
      have hq : T.q b' = SC.D (T.q b) := by
        have : T.q (T.i a) = 0 := (T.exact _).2 ⟨a, rfl⟩
        rw [k3, map_sub, T.q_D, sub_eq_zero] at this
        exact this.symm
      have hDc : SC.D (T.q b) ∈ Z SC r (p + r) := D_Z SC rfl (by omega) hc
      have hDa : SA.D a ∈ Z SA r (p + r + 1) := D_Z SA (by ring) (by omega) ha
      rw [h1 _ hc hDc, h3 a b b' k1 k2 k3 hc ha, h2 a ha hDa, ← cl_neg]
      have h5 : T.i (-SA.D a) = SB.D b' - 0 := by
        rw [map_neg, T.i_D, k3, map_sub, SB.D_sq]; abel
      have h6 := h4 (-SA.D a) b' 0 k2 (zero_mem _) h5 (by rw [hq]; exact hDc) (neg_mem hDa)
      rw [← h6]
      congr 1
      unfold cl
      congr 1
      exact Subtype.ext hq.symm
    · intro δ δ₁ h1 h2 c hc hc'
      obtain ⟨a, b, b', k1, k2, k3, rfl⟩ := snake T (r := r + 1) (by omega) c hc
      have ha := snake_Z T (r := r + 1) (by omega) k1 k2 k3
      have k2' : b' ∈ SB.F (p + r) := F_mono SB (by omega) k2
      have ha' := snake_Z T (r := r) (by omega) k1 k2' k3
      exact ⟨a, ha, ha', h2 a b b' k1 k2 k3 hc ha, h1 a b b' k1 k2' k3 hc' ha'⟩
