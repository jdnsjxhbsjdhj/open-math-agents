import OMAStatements.S_mo_461585

/-!
Source: https://mathoverflow.net/questions/461585
Credit: @Kay0k1

Combinatory completeness, a diagonal argument against omniscience, and Kleene's first algebra.
-/

namespace OMA.S_mo_461585

section
variable {A : Type} (P : PCA A)

/-- terms with parameters and variables -/
inductive Tm (A : Type) : Type
  | var (i : ℕ)
  | con (a : A)
  | app (s t : Tm A)

def Tm.eval (ρ : ℕ → A) : Tm A → Part A
  | .var i => Part.some (ρ i)
  | .con a => Part.some a
  | .app s t => (s.eval ρ).bind fun u => (t.eval ρ).bind fun v => P.app u v

lemma exists_id : ∃ i : A, ∀ x, P.app i x = Part.some x := by
  obtain ⟨sk, _, h1⟩ := P.s_spec P.k
  obtain ⟨i, _, h2⟩ := h1 P.k
  refine ⟨i, fun x => ?_⟩
  obtain ⟨kx, hk, hk'⟩ := P.k_spec x
  rw [h2, hk]
  simp [hk']

lemma lam (n : ℕ) (t : Tm A) : ∃ t' : Tm A, ∀ ρ : ℕ → A, ∃ g, t'.eval P ρ = Part.some g ∧
    ∀ z, P.app g z = t.eval P (Function.update ρ n z) := by
  obtain ⟨i, hi⟩ := exists_id P
  induction t with
  | var j =>
    by_cases hj : j = n
    · subst hj
      exact ⟨.con i, fun ρ => ⟨i, rfl, fun z => by simp [Tm.eval, hi]⟩⟩
    · refine ⟨.app (.con P.k) (.var j), fun ρ => ?_⟩
      obtain ⟨kx, h1, h2⟩ := P.k_spec (ρ j)
      exact ⟨kx, by simp [Tm.eval, h1], fun z => by simp [Tm.eval, h2, hj]⟩
  | con a =>
    refine ⟨.app (.con P.k) (.con a), fun ρ => ?_⟩
    obtain ⟨kx, h1, h2⟩ := P.k_spec a
    exact ⟨kx, by simp [Tm.eval, h1], fun z => by simp [Tm.eval, h2]⟩
  | app s t ihs iht =>
    obtain ⟨s', hs⟩ := ihs
    obtain ⟨t', ht⟩ := iht
    refine ⟨.app (.app (.con P.s) s') t', fun ρ => ?_⟩
    obtain ⟨g, hg, hg'⟩ := hs ρ
    obtain ⟨h, hh, hh'⟩ := ht ρ
    obtain ⟨sx, h1, h2⟩ := P.s_spec g
    obtain ⟨sxy, h3, h4⟩ := h2 h
    refine ⟨sxy, by simp [Tm.eval, hg, hh, h1, h3], fun z => ?_⟩
    rw [h4, hg', hh']; rfl

lemma exists_bools : ∃ tt ff, IsBools P tt ff := by
  obtain ⟨i, hi⟩ := exists_id P
  obtain ⟨ki, h1, h2⟩ := P.k_spec i
  refine ⟨P.k, ki, fun x y => ⟨?_, ?_⟩⟩
  · obtain ⟨kx, h3, h4⟩ := P.k_spec x
    simp [PCA.app2, h3, h4]
  · simp [PCA.app2, h2, hi]

variable {P}

lemma exists_pair {tt ff : A} (a b : A) (hB : IsBools P tt ff) : ∃ w, Codes P tt ff w a b := by
  obtain ⟨t, ht⟩ := lam P 0 (.app (.app (.var 0) (.con a)) (.con b))
  obtain ⟨g, _, hg⟩ := ht (fun _ => a)
  have h1 := (hB a b).1
  have h2 := (hB a b).2
  simp only [PCA.app2] at h1 h2
  exact ⟨g, by rw [hg]; simpa [Tm.eval] using h1, by rw [hg]; simpa [Tm.eval] using h2⟩

lemma no_omni {tt ff : A} (hB : IsBools P tt ff) (hT : HasT P tt ff)
    (hU : ∃ a b, ¬ (P.app a b).Dom) : ¬ ∃ r, Omni P tt ff r := by
  rintro ⟨r, hr⟩
  obtain ⟨t, ht, ht'⟩ := hT
  obtain ⟨a, b, hab⟩ := hU
  -- the code of z ↦ t e e z
  obtain ⟨c1, hc1⟩ := lam P 1 (.app (.app (.app (.con t) (.var 0)) (.var 0)) (.var 1))
  obtain ⟨d1, hd1⟩ := lam P 0 (.app (.app (.app (.app (.app (.con r) c1) (.con tt)) (.con a))
    (.con P.k)) (.con b))
  obtain ⟨d, _, hd⟩ := hd1 (fun _ => a)
  obtain ⟨c, hc, hc'⟩ := hc1 (Function.update (fun _ => a) 0 d)
  have hcz : ∀ z, P.app c z = P.app3 t d d z := by
    intro z
    rw [hc']
    simp [Tm.eval, PCA.app3, PCA.app2, Part.bind_assoc]
  classical
  have hdd := hd d
  by_cases htf : tt = ff
  · -- a trivial pca has no undefined application
    exfalso
    have hall : ∀ x y : A, x = y := by
      intro x y
      have h1 := (hB x y).1
      have h2 := (hB x y).2
      rw [htf, h2] at h1
      exact (Part.some_inj.1 h1).symm
    obtain ⟨kx, h1, h2⟩ := P.k_spec a
    apply hab
    rw [hall a kx, h2]; trivial
  obtain ⟨w, tag, u, hw, hwc, hcase⟩ := hr (fun z => decide (P.app3 t d d z = Part.some tt)) c (by
    intro z
    rw [hcz]
    rcases ht d d z with h | h
    · simp [h]
    · rw [h]
      have : ¬ (Part.some ff = Part.some tt) := fun h' => htf (Part.some_inj.1 h').symm
      simp [this])
  have hval : P.app d d = (P.app2 tag a P.k).bind fun v => P.app v b := by
    rw [hdd]
    simp [Tm.eval, hc, hw, hwc.1, PCA.app2]
  rcases hcase with ⟨rfl, x, v, _, hx⟩ | ⟨rfl, hx⟩
  · have hdom : (P.app d d).Dom := by
      rw [ht']
      refine ⟨x, (ht d d x).resolve_left ?_⟩
      simpa using hx
    rw [hval, (hB a P.k).1] at hdom
    exact hab (by simpa using hdom)
  · have hdom : ¬ (P.app d d).Dom := by
      rw [ht']
      rintro ⟨z, hz⟩
      have h := (hx z).2
      simp only [decide_eq_true_eq] at h
      rw [h] at hz
      exact htf (Part.some_inj.1 hz)
    apply hdom
    rw [hval, (hB a P.k).2]
    obtain ⟨kx, h1, _⟩ := P.k_spec b
    simp [h1]

lemma no_wlem {tt ff : A} (hne : tt ≠ ff) :
    ¬ Realized P tt ff (.or (.not (.atom 0)) (.not (.not (.atom 0)))) := by
  rintro ⟨r, hr⟩
  obtain ⟨c, u, hc, h⟩ := hr (fun _ => Set.univ)
  obtain ⟨c', u', hc', h'⟩ := hr (fun _ => ∅)
  have hcc : c = c' := Part.some_inj.1 (hc.1.symm.trans hc'.1)
  rcases h with ⟨rfl, h⟩ | ⟨h1, h⟩
  · obtain ⟨b, _, hb⟩ := h r (by simp [PForm.den])
    exact hb
  · rcases h' with ⟨h2, h'⟩ | ⟨_, h'⟩
    · exact hne (by rw [← h2, ← hcc, h1])
    · obtain ⟨b, _, hb⟩ := h' r (by intro a ha; exact ha.elim)
      exact hb

lemma den_empty {tt ff : A} (φ : PForm) (hφ : φ.DisjFree) (hB : IsBools P tt ff) :
    ∃ r, ∀ V : ℕ → Set A, (φ.holds (fun i => (V i).Nonempty) → r ∈ φ.dn.den P tt ff V) ∧
      (¬ φ.holds (fun i => (V i).Nonempty) → φ.dn.den P tt ff V = ∅) := by
  classical
  induction φ with
  | atom i =>
    refine ⟨P.k, fun V => ⟨?_, ?_⟩⟩
    · rintro ⟨x, hx⟩ a ha
      obtain ⟨b, _, hb⟩ := ha x hx
      exact hb.elim
    · intro h
      ext r
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hr
      obtain ⟨b, _, hb⟩ := hr P.k (fun a ha => (h ⟨a, ha⟩).elim)
      exact hb
  | bot => exact ⟨P.k, fun V => ⟨fun h => h.elim, fun _ => rfl⟩⟩
  | or φ ψ _ _ => exact hφ.elim
  | and φ ψ ih1 ih2 =>
    obtain ⟨a, ha⟩ := ih1 hφ.1
    obtain ⟨b, hb⟩ := ih2 hφ.2
    obtain ⟨w, hw⟩ := exists_pair a b hB
    refine ⟨w, fun V => ⟨?_, ?_⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨a, b, hw, (ha V).1 h1, (hb V).1 h2⟩
    · intro h
      ext r
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨a', b', _, h1, h2⟩
      apply h
      constructor
      · by_contra hc
        rw [(ha V).2 hc] at h1; exact h1
      · by_contra hc
        rw [(hb V).2 hc] at h2; exact h2
  | imp φ ψ ih1 ih2 =>
    obtain ⟨a, ha⟩ := ih1 hφ.1
    obtain ⟨b, hb⟩ := ih2 hφ.2
    obtain ⟨kb, _, hkb⟩ := P.k_spec b
    refine ⟨kb, fun V => ⟨?_, ?_⟩⟩
    · intro h x hx
      refine ⟨b, hkb x, (hb V).1 (h ?_)⟩
      by_contra hc
      rw [(ha V).2 hc] at hx; exact hx
    · intro h
      simp only [PForm.holds, Classical.not_imp] at h
      ext r
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hr
      obtain ⟨y, _, hy⟩ := hr a ((ha V).1 h.1)
      rw [(hb V).2 h.2] at hy; exact hy

lemma neg_taut {tt ff : A} (hB : IsBools P tt ff) (φ : PForm) (hφ : φ.DisjFree) :
    Realized P tt ff φ.dn ↔ ∀ v, φ.holds v := by
  classical
  obtain ⟨r, hr⟩ := den_empty φ hφ hB
  constructor
  · rintro ⟨r', hr'⟩ v
    have hv : (fun i => ((fun i => if v i then Set.univ else ∅ : ℕ → Set A) i).Nonempty) = v := by
      funext i
      by_cases h : v i
      · simp only [h, if_true, eq_iff_iff, iff_true]; exact ⟨P.k, trivial⟩
      · simp [h]
    by_contra hc
    have h1 := (hr (fun i => if v i then Set.univ else ∅)).2 (by rw [hv]; exact hc)
    have h2 := hr' (fun i => if v i then Set.univ else ∅)
    rw [h1] at h2; exact h2
  · intro h
    exact ⟨r, fun V => (hr V).1 (h _)⟩

end

/-! ### Kleene's first algebra -/

open Nat.Partrec (Code)

/-- application of codes -/
def kapp (e x : ℕ) : Part ℕ := (Denumerable.ofNat Code e).eval x

lemma kapp_encode (c : Code) (x : ℕ) : kapp (Encodable.encode c) x = c.eval x := by
  simp [kapp]

lemma curry2 (F : ℕ →. ℕ) (hF : Nat.Partrec F) :
    ∃ a, ∀ x, ∃ a1, kapp a x = Part.some a1 ∧ ∀ y, kapp a1 y = F (Nat.pair x y) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hF
  obtain ⟨f, hf, hf'⟩ := Code.smn
  have h1 : Computable fun x : ℕ => Encodable.encode (f c x) :=
    Computable.encode.comp (hf.comp (Computable.const c) Computable.id)
  obtain ⟨d, hd⟩ := Code.exists_code.1 (Partrec.nat_iff.1 h1.partrec)
  refine ⟨Encodable.encode d, fun x => ⟨Encodable.encode (f c x), ?_, fun y => ?_⟩⟩
  · rw [kapp_encode, hd]; rfl
  · rw [kapp_encode, hf', hc]

lemma curry3 (F : ℕ →. ℕ) (hF : Nat.Partrec F) :
    ∃ a, ∀ x, ∃ a1, kapp a x = Part.some a1 ∧ ∀ y, ∃ a2, kapp a1 y = Part.some a2 ∧
      ∀ z, kapp a2 z = F (Nat.pair (Nat.pair x y) z) := by
  obtain ⟨b, hb⟩ := curry2 F hF
  choose g hg hg' using hb
  have hbp : Nat.Partrec (fun x => kapp b x) := Code.exists_code.2 ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := curry2 _ hbp
  refine ⟨a, fun x => ?_⟩
  obtain ⟨a1, h1, h2⟩ := ha x
  exact ⟨a1, h1, fun y => ⟨g (Nat.pair x y), by rw [h2, hg], fun z => hg' _ z⟩⟩

lemma kapp_partrec : Partrec₂ kapp :=
  Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd

def sF : ℕ →. ℕ := fun n => (kapp n.unpair.1.unpair.1 n.unpair.2).bind fun u =>
  (kapp n.unpair.1.unpair.2 n.unpair.2).bind fun v => kapp u v

lemma sF_partrec : Nat.Partrec sF := by
  apply Partrec.nat_iff.1
  have u1 : Computable fun n : ℕ => n.unpair.1 := Computable.fst.comp Computable.unpair
  have u2 : Computable fun n : ℕ => n.unpair.2 := Computable.snd.comp Computable.unpair
  refine Partrec.bind (kapp_partrec.comp (u1.comp u1) u2) ?_
  refine Partrec.bind (kapp_partrec.comp ((u2.comp u1).comp Computable.fst)
    (u2.comp Computable.fst)) ?_
  exact kapp_partrec.comp (Computable.snd.comp Computable.fst) Computable.snd

lemma kleene : ∃ P : PCA ℕ, (∀ e x, P.app e x = (Denumerable.ofNat Code e).eval x) ∧
    (∀ tt ff, IsBools P tt ff → HasT P tt ff) ∧ ∃ a b, ¬ (P.app a b).Dom := by
  obtain ⟨k, hk⟩ := curry2 (fun n => Part.some n.unpair.1)
    (Partrec.nat_iff.1 (Computable.fst.comp Computable.unpair).partrec)
  obtain ⟨s, hs⟩ := curry3 sF sF_partrec
  let P : PCA ℕ :=
    { app := kapp
      k := k
      s := s
      k_spec := fun x => by
        obtain ⟨a, h1, h2⟩ := hk x
        exact ⟨a, h1, fun y => by rw [h2]; simp⟩
      s_spec := fun x => by
        obtain ⟨a, h1, h2⟩ := hs x
        refine ⟨a, h1, fun y => ?_⟩
        obtain ⟨b, h3, h4⟩ := h2 y
        exact ⟨b, h3, fun z => by rw [h4]; simp [sF]⟩ }
  refine ⟨P, fun _ _ => rfl, ?_, ?_⟩
  · intro tt ff _
    have u1 : Computable fun n : ℕ => n.unpair.1 := Computable.fst.comp Computable.unpair
    have u2 : Computable fun n : ℕ => n.unpair.2 := Computable.snd.comp Computable.unpair
    have hev : Computable fun n : ℕ =>
        (Code.evaln n.unpair.2 (Denumerable.ofNat Code n.unpair.1.unpair.1)
          n.unpair.1.unpair.2).isSome :=
      Primrec.option_isSome.to_comp.comp (Code.primrec_evaln.to_comp.comp
        ((u2.pair ((Computable.ofNat Code).comp (u1.comp u1))).pair (u2.comp u1)))
    have hF : Computable fun n : ℕ => bif (Code.evaln n.unpair.2
        (Denumerable.ofNat Code n.unpair.1.unpair.1) n.unpair.1.unpair.2).isSome then ff else tt :=
      Computable.cond hev (Computable.const ff) (Computable.const tt)
    obtain ⟨t, ht⟩ := curry3 _ (Partrec.nat_iff.1 hF.partrec)
    have hval : ∀ e x z, P.app3 t e x z = Part.some
        (bif (Code.evaln z (Denumerable.ofNat Code e) x).isSome then ff else tt) := by
      intro e x z
      obtain ⟨a1, h1, h2⟩ := ht e
      obtain ⟨a2, h3, h4⟩ := h2 x
      have h1' : P.app t e = Part.some a1 := h1
      have h3' : P.app a1 x = Part.some a2 := h3
      have h4' : P.app a2 z = _ := h4 z
      simp only [PCA.app3, PCA.app2, h1', h3', h4', Part.bind_some]
      simp
    by_cases htf : tt = ff
    · refine ⟨t, fun e x z => ?_, fun e x => ?_⟩
      · rw [hval]; left; simp [htf]
      · exfalso
        have hall : ∀ x y : ℕ, x = y := by
          intro x y
          have h1 := (‹IsBools P tt ff› x y).1
          have h2 := (‹IsBools P tt ff› x y).2
          rw [htf, h2] at h1
          exact (Part.some_inj.1 h1).symm
        exact absurd (hall 0 1) (by norm_num)
    · refine ⟨t, fun e x z => ?_, fun e x => ?_⟩
      · rw [hval]
        cases (Code.evaln z (Denumerable.ofNat Code e) x).isSome <;> simp
      · have : (P.app e x).Dom ↔ ∃ y, y ∈ (Denumerable.ofNat Code e).eval x := Part.dom_iff_mem
        rw [this]
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨z, hz⟩ := Code.evaln_complete.1 hy
          refine ⟨z, ?_⟩
          rw [hval, Option.mem_def.1 hz]; rfl
        · rintro ⟨z, hz⟩
          rw [hval, Part.some_inj] at hz
          cases h : Code.evaln z (Denumerable.ofNat Code e) x with
          | none => rw [h] at hz; exact (htf hz).elim
          | some y => exact ⟨y, Code.evaln_sound h⟩
  · obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (Partrec.none (α := ℕ) (σ := ℕ)))
    refine ⟨Encodable.encode c, 0, ?_⟩
    change ¬ (kapp _ _).Dom
    rw [kapp_encode, hc]
    exact fun h => h

end OMA.S_mo_461585

open OMA.S_mo_461585 in
theorem OMA.solution : type_of% @OMA.S_mo_461585.main := by
  refine ⟨fun A P => ⟨exists_bools P, fun tt ff hB => ⟨no_omni hB, no_wlem, neg_taut hB⟩⟩, kleene⟩
