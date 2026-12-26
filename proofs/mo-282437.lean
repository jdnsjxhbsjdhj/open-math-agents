import OMAStatements.S_mo_282437

open OMA.S_mo_282437
open Nat.Partrec (Code)
open Nat.Partrec.Code

def OMA.hb (m s : ℕ) : Bool := (evaln s (Denumerable.ofNat Code m) 0).isSome

def OMA.cm (n : ℕ) : ℕ := (n / 2).unpair.1

def OMA.st (n : ℕ) : ℕ := (n / 2).unpair.2

def OMA.ex (n : ℕ) : Bool :=
  decide (n % 2 = 1) && (OMA.hb (OMA.cm n) (OMA.st n + 1) && !(OMA.hb (OMA.cm n) (OMA.st n)))

def OMA.key (n : ℕ) : ℕ := bif OMA.ex n then 4 * OMA.cm n + 1 else 2 * n

theorem OMA.hb_prim : Primrec₂ OMA.hb :=
  Primrec.option_isSome.comp
    (primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.const 0)))

theorem OMA.cm_prim : Primrec OMA.cm :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))

theorem OMA.st_prim : Primrec OMA.st :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))

theorem OMA.ex_prim : Primrec OMA.ex :=
  Primrec.and.comp
    (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))
    (Primrec.and.comp (OMA.hb_prim.comp OMA.cm_prim (Primrec.succ.comp OMA.st_prim))
      (Primrec.not.comp (OMA.hb_prim.comp OMA.cm_prim OMA.st_prim)))

theorem OMA.key_prim : Primrec OMA.key :=
  Primrec.cond OMA.ex_prim
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) OMA.cm_prim) (Primrec.const 1))
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

theorem OMA.hb_mono {m s t : ℕ} (h : s ≤ t) (hs : OMA.hb m s = true) : OMA.hb m t = true := by
  have hs2 : (evaln s (Denumerable.ofNat Code m) 0).isSome = true := hs
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs2
  have hx2 : x ∈ evaln t (Denumerable.ofNat Code m) 0 := evaln_mono h hx
  exact Option.isSome_iff_exists.mpr ⟨x, hx2⟩

theorem OMA.hb_zero (m : ℕ) : OMA.hb m 0 = false := by
  rw [Bool.eq_false_iff]
  intro h
  have h2 : (evaln 0 (Denumerable.ofNat Code m) 0).isSome = true := h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h2
  have h3 : x ∈ evaln 0 (Denumerable.ofNat Code m) 0 := hx
  exact absurd (evaln_bound h3) (lt_irrefl 0)

theorem OMA.halt_iff (m : ℕ) :
    (eval (Denumerable.ofNat Code m) 0).Dom ↔ ∃ k, OMA.hb m k = true := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := evaln_complete.mp hy
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨y, hk⟩⟩
  · rintro ⟨k, hk⟩
    have hk2 : (evaln k (Denumerable.ofNat Code m) 0).isSome = true := hk
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk2
    have hy2 : y ∈ evaln k (Denumerable.ofNat Code m) 0 := hy
    exact ⟨y, evaln_sound hy2⟩

theorem OMA.exists_stage (m : ℕ) (h : ∃ k, OMA.hb m k = true) :
    ∃ s, OMA.hb m (s + 1) = true ∧ OMA.hb m s = false := by
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, OMA.hb m k = true ∧ ∀ j < k, ¬ OMA.hb m j = true :=
    ⟨Nat.find h, Nat.find_spec h, fun j hj => Nat.find_min h hj⟩
  cases k with
  | zero =>
    rw [OMA.hb_zero] at hk
    exact absurd hk Bool.false_ne_true
  | succ s => exact ⟨s, hk, Bool.eq_false_iff.mpr (hmin s (Nat.lt_succ_self s))⟩

theorem OMA.stage_unique {m s t : ℕ} (hs1 : OMA.hb m (s + 1) = true) (hs0 : OMA.hb m s = false)
    (ht1 : OMA.hb m (t + 1) = true) (ht0 : OMA.hb m t = false) : s = t := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h2 := OMA.hb_mono (show s + 1 ≤ t by omega) hs1
    rw [ht0] at h2
    exact Bool.false_ne_true h2
  · have h2 := OMA.hb_mono (show t + 1 ≤ s by omega) ht1
    rw [hs0] at h2
    exact Bool.false_ne_true h2

theorem OMA.ex_iff (n : ℕ) : OMA.ex n = true ↔
    n % 2 = 1 ∧ OMA.hb (OMA.cm n) (OMA.st n + 1) = true ∧ OMA.hb (OMA.cm n) (OMA.st n) = false := by
  simp [OMA.ex]

theorem OMA.key_of_ex {n : ℕ} (h : OMA.ex n = true) : OMA.key n = 4 * OMA.cm n + 1 := by
  simp [OMA.key, h]

theorem OMA.key_of_not {n : ℕ} (h : OMA.ex n = false) : OMA.key n = 2 * n := by
  simp [OMA.key, h]

theorem OMA.key_inj : Function.Injective OMA.key := by
  intro a b hab
  cases ha : OMA.ex a <;> cases hbx : OMA.ex b
  · rw [OMA.key_of_not ha, OMA.key_of_not hbx] at hab
    omega
  · rw [OMA.key_of_not ha, OMA.key_of_ex hbx] at hab
    omega
  · rw [OMA.key_of_ex ha, OMA.key_of_not hbx] at hab
    omega
  · rw [OMA.key_of_ex ha, OMA.key_of_ex hbx] at hab
    have hc : OMA.cm a = OMA.cm b := by omega
    obtain ⟨ha1, ha2, ha3⟩ := (OMA.ex_iff a).mp ha
    obtain ⟨hb1, hb2, hb3⟩ := (OMA.ex_iff b).mp hbx
    rw [hc] at ha2 ha3
    have hs : OMA.st a = OMA.st b := OMA.stage_unique ha2 ha3 hb2 hb3
    have h2 : a / 2 = b / 2 := by
      have e1 := Nat.pair_unpair (a / 2)
      have e2 := Nat.pair_unpair (b / 2)
      have hc2 : (a / 2).unpair.1 = (b / 2).unpair.1 := hc
      have hs2 : (a / 2).unpair.2 = (b / 2).unpair.2 := hs
      rw [hc2, hs2] at e1
      exact e1.symm.trans e2
    omega

theorem OMA.key_even (m : ℕ) : OMA.key (2 * m) = 4 * m := by
  have h : OMA.ex (2 * m) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have h2 := ((OMA.ex_iff _).mp h).1
    omega
  rw [OMA.key_of_not h]
  omega

theorem OMA.key_hit (m : ℕ) : (∃ n, OMA.key n = 4 * m + 1) ↔ ∃ k, OMA.hb m k = true := by
  constructor
  · rintro ⟨n, hn⟩
    cases he : OMA.ex n
    · rw [OMA.key_of_not he] at hn
      omega
    · rw [OMA.key_of_ex he] at hn
      have hc : OMA.cm n = m := by omega
      obtain ⟨_, h2, _⟩ := (OMA.ex_iff n).mp he
      rw [hc] at h2
      exact ⟨_, h2⟩
  · intro h
    obtain ⟨s, hs1, hs0⟩ := OMA.exists_stage m h
    refine ⟨2 * Nat.pair m s + 1, ?_⟩
    have hd : (2 * Nat.pair m s + 1) / 2 = Nat.pair m s := by omega
    have hcm : OMA.cm (2 * Nat.pair m s + 1) = m := by
      unfold OMA.cm
      rw [hd, Nat.unpair_pair]
    have hst : OMA.st (2 * Nat.pair m s + 1) = s := by
      unfold OMA.st
      rw [hd, Nat.unpair_pair]
    have he : OMA.ex (2 * Nat.pair m s + 1) = true := by
      rw [OMA.ex_iff, hcm, hst]
      exact ⟨by omega, hs1, hs0⟩
    rw [OMA.key_of_ex he, hcm]

def OMA.srch (A : ℕ → ℕ) (K : ℕ) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun y IH => IH || decide (OMA.key (A y) = K)) n

theorem OMA.srch_iff (A : ℕ → ℕ) (K n : ℕ) :
    OMA.srch A K n = true ↔ ∃ p, p < n ∧ OMA.key (A p) = K := by
  induction n with
  | zero =>
    have h0 : OMA.srch A K 0 = false := rfl
    rw [h0]
    constructor
    · intro h
      exact absurd h Bool.false_ne_true
    · rintro ⟨p, hp, _⟩
      omega
  | succ n ih =>
    have hstep : OMA.srch A K (n + 1) = (OMA.srch A K n || decide (OMA.key (A n) = K)) := rfl
    rw [hstep, Bool.or_eq_true, ih, decide_eq_true_eq]
    constructor
    · rintro (⟨p, hp, h⟩ | h)
      · exact ⟨p, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨p, hp, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h1 | h1
      · exact Or.inl ⟨p, h1, h⟩
      · rw [h1] at h
        exact Or.inr h

theorem OMA.addr_not_comp (A : ℕ ≃ ℕ)
    (hA : ∀ x y : ℕ, x < y ↔ OMA.key (A x) < OMA.key (A y)) : ¬ Computable (⇑A) := by
  intro hc
  apply ComputablePred.halting_problem 0
  have hK : Computable fun c : Code => 4 * Encodable.encode c + 1 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
      (Primrec.const 1)).to_comp
  have hN : Computable fun c : Code => 4 * Encodable.encode c + 2 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
      (Primrec.const 2)).to_comp
  have hh : Computable₂ fun (c : Code) (p : ℕ × Bool) =>
      (p.2 || decide (OMA.key (A p.1) = 4 * Encodable.encode c + 1)) :=
    Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.eq.decide.to_comp.comp
        (OMA.key_prim.to_comp.comp (hc.comp (Computable.fst.comp Computable.snd)))
        (hK.comp Computable.fst))
  have hdec : Computable fun c : Code =>
      OMA.srch A (4 * Encodable.encode c + 1) (4 * Encodable.encode c + 2) :=
    Computable.nat_rec hN (Computable.const false) hh
  have hpred : ComputablePred fun c : Code =>
      OMA.srch A (4 * Encodable.encode c + 1) (4 * Encodable.encode c + 2) = true :=
    ⟨fun _ => inferInstance, hdec.of_eq (fun c => by simp)⟩
  refine hpred.of_eq (fun c => ?_)
  rw [OMA.srch_iff]
  have h1 := OMA.halt_iff (Encodable.encode c)
  rw [Denumerable.ofNat_encode] at h1
  rw [h1, ← OMA.key_hit]
  constructor
  · rintro ⟨p, _, h⟩
    exact ⟨A p, h⟩
  · rintro ⟨n, hn⟩
    have hsm : StrictMono (fun x => OMA.key (A x)) := fun x y h => (hA x y).mp h
    have h2 : A.symm n ≤ OMA.key (A (A.symm n)) := hsm.le_apply (x := A.symm n)
    rw [Equiv.apply_symm_apply] at h2
    refine ⟨A.symm n, by omega, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hn

theorem OMA.succ_rep_not_comp (A : ℕ ≃ ℕ)
    (hA : ∀ x y : ℕ, x < y ↔ OMA.key (A x) < OMA.key (A y))
    (f : ℕ → ℕ) (hf : ∀ x : ℕ, f (A x) = A (x + 1)) : ¬ Computable f := by
  intro hc
  apply ComputablePred.halting_problem 0
  have hdec : Computable fun c : Code =>
      decide (OMA.key (f (2 * Encodable.encode c)) = 4 * Encodable.encode c + 1) :=
    Primrec.eq.decide.to_comp.comp
      (OMA.key_prim.to_comp.comp
        (hc.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.encode).to_comp))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
        (Primrec.const 1)).to_comp
  have hpred : ComputablePred fun c : Code =>
      OMA.key (f (2 * Encodable.encode c)) = 4 * Encodable.encode c + 1 :=
    ⟨fun _ => inferInstance, hdec⟩
  refine hpred.of_eq (fun c => ?_)
  have h1 := OMA.halt_iff (Encodable.encode c)
  rw [Denumerable.ofNat_encode] at h1
  rw [h1, ← OMA.key_hit]
  generalize Encodable.encode c = m
  have hf2 : f (2 * m) = A (A.symm (2 * m) + 1) := by
    have h3 := hf (A.symm (2 * m))
    rwa [Equiv.apply_symm_apply] at h3
  constructor
  · intro h
    exact ⟨_, h⟩
  · rintro ⟨n, hn⟩
    rw [hf2]
    have hlt : OMA.key (A (A.symm (2 * m))) < OMA.key (A (A.symm (2 * m) + 1)) :=
      (hA _ _).mp (Nat.lt_succ_self _)
    rw [Equiv.apply_symm_apply, OMA.key_even] at hlt
    have hq : A.symm (2 * m) < A.symm n := by
      apply (hA _ _).mpr
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, OMA.key_even, hn]
      omega
    have hle : OMA.key (A (A.symm (2 * m) + 1)) ≤ OMA.key n := by
      rcases Nat.lt_or_ge (A.symm (2 * m) + 1) (A.symm n) with h | h
      · have h4 := (hA _ _).mp h
        rw [Equiv.apply_symm_apply] at h4
        exact h4.le
      · have h5 : A.symm (2 * m) + 1 = A.symm n := by omega
        rw [h5, Equiv.apply_symm_apply]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_282437.main := by
  refine ⟨fun a b => decide (OMA.key a < OMA.key b), ?_, ?_, ?_, ?_⟩
  · exact (Primrec.nat_lt.decide.comp (OMA.key_prim.comp Primrec.fst)
      (OMA.key_prim.comp Primrec.snd)).to_comp
  · have e : (fun a b : ℕ => decide (OMA.key a < OMA.key b) = true) ↪r
        ((· < ·) : ℕ → ℕ → Prop) := ⟨⟨OMA.key, OMA.key_inj⟩, by simp⟩
    exact e.isWellOrder
  · classical
    have hinf : (Set.range OMA.key).Infinite := Set.infinite_range_of_injective OMA.key_inj
    have hinst : Infinite (Set.range OMA.key) := hinf.to_subtype
    let φ : ℕ ≃o Set.range OMA.key := Nat.Subtype.orderIsoOfNat (Set.range OMA.key)
    let e : ℕ ≃ Set.range OMA.key := Equiv.ofInjective OMA.key OMA.key_inj
    refine ⟨φ.toEquiv.trans e.symm, fun x y => ?_⟩
    have hk : ∀ z, OMA.key ((φ.toEquiv.trans e.symm) z) = (φ z : ℕ) := fun z =>
      Equiv.apply_ofInjective_symm OMA.key_inj (φ z)
    beta_reduce
    rw [hk, hk, decide_eq_true_eq]
    exact φ.lt_iff_lt.symm
  · intro A hA
    have hA2 : ∀ x y : ℕ, x < y ↔ OMA.key (A x) < OMA.key (A y) := fun x y => by
      rw [hA x y, decide_eq_true_eq]
    exact ⟨OMA.addr_not_comp A hA2, fun f hf => OMA.succ_rep_not_comp A hA2 f hf⟩
