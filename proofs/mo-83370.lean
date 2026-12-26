import OMAStatements.S_mo_83370
import Mathlib

open OMA.S_mo_83370

namespace OMA83370

lemma orthoSum_apply_cast {m n m' n' : ℕ} (f : H m ≃ₗᵢ[ℂ] H m') (g : H n ≃ₗᵢ[ℂ] H n')
    (x : H (m + n)) (j : Fin m') :
    orthoSum f g x (Fin.castAdd n' j) = f (WithLp.toLp 2 (x ∘ Fin.castAdd n)) j := by
  simp [orthoSum, Function.comp_def]

lemma orthoSum_apply_nat {m n m' n' : ℕ} (f : H m ≃ₗᵢ[ℂ] H m') (g : H n ≃ₗᵢ[ℂ] H n')
    (x : H (m + n)) (j : Fin n') :
    orthoSum f g x (Fin.natAdd m' j) = g (WithLp.toLp 2 (x ∘ Fin.natAdd m)) j := by
  simp [orthoSum, Function.comp_def]

lemma assocH_apply {a b c : ℕ} (x : H (a + (b + c))) (i : Fin ((a + b) + c)) :
    assocH a b c x i = x (finCongr (Nat.add_assoc a b c) i) := rfl

lemma assocH_symm_apply {a b c : ℕ} (x : H ((a + b) + c)) (i : Fin (a + (b + c))) :
    (assocH a b c).symm x i = x (finCongr (Nat.add_assoc a b c).symm i) := rfl

lemma orthoSum_trans {m n m' n' m'' n'' : ℕ}
    (f : H m ≃ₗᵢ[ℂ] H m') (g : H n ≃ₗᵢ[ℂ] H n')
    (f' : H m' ≃ₗᵢ[ℂ] H m'') (g' : H n' ≃ₗᵢ[ℂ] H n'') :
    (orthoSum f g).trans (orthoSum f' g') = orthoSum (f.trans f') (g.trans g') := by
  ext x i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [LinearIsometryEquiv.trans_apply, orthoSum_apply_cast]
    exact congrArg (fun y : H m'' => y j) (congrArg f' (by
      ext k; change ((orthoSum f g) x) (Fin.castAdd n' k) = _
      rw [orthoSum_apply_cast]))
  · intro j
    simp only [LinearIsometryEquiv.trans_apply, orthoSum_apply_nat]
    exact congrArg (fun y : H n'' => y j) (congrArg g' (by
      ext k; change ((orthoSum f g) x) (Fin.natAdd m' k) = _
      rw [orthoSum_apply_nat]))

lemma orthoSum_id {m n : ℕ} : orthoSum (idH m) (idH n) = idH (m + n) := by
  ext x i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp [orthoSum_apply_cast, idH, Function.comp_def]
  · intro j; simp [orthoSum_apply_nat, idH, Function.comp_def]

lemma orthoSum_assoc {a b c a' b' c' : ℕ}
    (f : H a ≃ₗᵢ[ℂ] H a') (g : H b ≃ₗᵢ[ℂ] H b') (h : H c ≃ₗᵢ[ℂ] H c') (x : H (a + (b + c))) :
    orthoSum (orthoSum f g) h (assocH a b c x) =
      assocH a' b' c' (orthoSum f (orthoSum g h) x) := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k
      simp only [orthoSum_apply_cast, assocH_apply]
      have hidx : finCongr (Nat.add_assoc a' b' c') (Fin.castAdd c' (Fin.castAdd b' k)) =
          Fin.castAdd (b' + c') k := by ext; simp
      rw [hidx, orthoSum_apply_cast]
      exact congrArg (fun y : H a' => y k) (congrArg f (by
        ext t
        change assocH a b c x (Fin.castAdd c (Fin.castAdd b t)) = x (Fin.castAdd (b + c) t)
        rw [assocH_apply]; exact congrArg (fun s => x s) (by ext; simp)))
    · intro k
      simp only [orthoSum_apply_cast, orthoSum_apply_nat, assocH_apply]
      have hidx : finCongr (Nat.add_assoc a' b' c') (Fin.castAdd c' (Fin.natAdd a' k)) =
          Fin.natAdd a' (Fin.castAdd c' k) := by ext; simp
      rw [hidx, orthoSum_apply_nat, orthoSum_apply_cast]
      exact congrArg (fun y : H b' => y k) (congrArg g (by
        ext t
        change assocH a b c x (Fin.castAdd c (Fin.natAdd a t)) = x (Fin.natAdd a (Fin.castAdd c t))
        rw [assocH_apply]; exact congrArg (fun s => x s) (by ext; simp)))
  · intro k
    simp only [orthoSum_apply_nat, assocH_apply]
    have hidx : finCongr (Nat.add_assoc a' b' c') (Fin.natAdd (a' + b') k) =
        Fin.natAdd a' (Fin.natAdd b' k) := by ext; simp [Nat.add_assoc]
    rw [hidx, orthoSum_apply_nat, orthoSum_apply_nat]
    exact congrArg (fun y : H c' => y k) (congrArg h (by
      ext t
      change assocH a b c x (Fin.natAdd (a + b) t) = x (Fin.natAdd a (Fin.natAdd b t))
      rw [assocH_apply]; exact congrArg (fun s => x s) (by ext; simp [Nat.add_assoc])))

lemma rawComp_respects {u v w : GraysonObj} {p p' : RawHom u v} {q q' : RawHom v w}
    (hp : rawRel p p') (hq : rawRel q q') :
    rawRel (rawComp p q) (rawComp p' q') := by
  obtain ⟨α, hp1, hp2⟩ := hp
  obtain ⟨β, hq1, hq2⟩ := hq
  refine ⟨orthoSum α β, ?_, ?_⟩
  · ext x i
    have hstep : q'.fpos (orthoSum p'.fpos (idH q'.aux) (assocH u.pos p'.aux q'.aux
        (orthoSum (idH u.pos) (orthoSum α β) x))) =
        q.fpos (orthoSum p.fpos (idH q.aux) (assocH u.pos p.aux q.aux x)) := by
      rw [← orthoSum_assoc (idH u.pos) α β x]
      have h1 : orthoSum p'.fpos (idH q'.aux)
          (orthoSum (orthoSum (idH u.pos) α) β (assocH u.pos p.aux q.aux x)) =
          orthoSum ((orthoSum (idH u.pos) α).trans p'.fpos) (β.trans (idH q'.aux))
            (assocH u.pos p.aux q.aux x) :=
        DFunLike.congr_fun (orthoSum_trans _ _ _ _) _
      rw [h1, hp1]
      have h2 : orthoSum p.fpos (β.trans (idH q'.aux)) (assocH u.pos p.aux q.aux x) =
          orthoSum (idH v.pos) β (orthoSum p.fpos (idH q.aux) (assocH u.pos p.aux q.aux x)) := by
        have hL := DFunLike.congr_fun (orthoSum_trans p.fpos (idH q.aux) (idH v.pos) β)
          (assocH u.pos p.aux q.aux x)
        simpa [idH, LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.refl_trans] using hL.symm
      rw [h2]
      exact DFunLike.congr_fun hq1 _
    exact congrArg (fun z : H w.pos => z i) hstep
  · ext x i
    have hstep : q'.fneg (orthoSum p'.fneg (idH q'.aux) (assocH u.neg p'.aux q'.aux
        (orthoSum (idH u.neg) (orthoSum α β) x))) =
        q.fneg (orthoSum p.fneg (idH q.aux) (assocH u.neg p.aux q.aux x)) := by
      rw [← orthoSum_assoc (idH u.neg) α β x]
      have h1 : orthoSum p'.fneg (idH q'.aux)
          (orthoSum (orthoSum (idH u.neg) α) β (assocH u.neg p.aux q.aux x)) =
          orthoSum ((orthoSum (idH u.neg) α).trans p'.fneg) (β.trans (idH q'.aux))
            (assocH u.neg p.aux q.aux x) :=
        DFunLike.congr_fun (orthoSum_trans _ _ _ _) _
      rw [h1, hp2]
      have h2 : orthoSum p.fneg (β.trans (idH q'.aux)) (assocH u.neg p.aux q.aux x) =
          orthoSum (idH v.neg) β (orthoSum p.fneg (idH q.aux) (assocH u.neg p.aux q.aux x)) := by
        have hL := DFunLike.congr_fun (orthoSum_trans p.fneg (idH q.aux) (idH v.neg) β)
          (assocH u.neg p.aux q.aux x)
        simpa [idH, LinearIsometryEquiv.trans_refl, LinearIsometryEquiv.refl_trans] using hL.symm
      rw [h2]
      exact DFunLike.congr_fun hq2 _
    exact congrArg (fun z : H w.neg => z i) hstep

/-- Isometry `H (0 + a) ≃ₗᵢ[ℂ] H a`. -/
noncomputable def zeroAddH (a : ℕ) : H (0 + a) ≃ₗᵢ[ℂ] H a :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (Nat.zero_add a))

lemma zeroAddH_apply (a : ℕ) (x : H (0 + a)) (j : Fin a) :
    zeroAddH a x j = x (Fin.natAdd 0 j) := by
  change x _ = x _
  exact congrArg (fun s => x s) (by ext; simp)

/-- Dimension invariance of linear isometric equivalences between `H m` and `H n`. -/
lemma dim_eq_of_isom {m n : ℕ} (f : H m ≃ₗᵢ[ℂ] H n) : m = n := by
  have := f.toLinearEquiv.finrank_eq
  simpa [finrank_euclideanSpace_fin] using this

lemma cast_eq_zero_add {m n : ℕ} (h : m = n) : Nonempty (H m ≃ₗᵢ[ℂ] H n) :=
  ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr h)⟩

lemma grayson_cat_and_stab :
    ∃ (homComp : ∀ {u v w : GraysonObj}, GraysonHom u v → GraysonHom v w → GraysonHom u w),
      (∀ {u v w : GraysonObj} (p : RawHom u v) (q : RawHom v w),
        homComp (Quotient.mk _ p) (Quotient.mk _ q) = Quotient.mk _ (rawComp p q)) ∧
      (∀ {u v : GraysonObj} (f : GraysonHom u v), homComp (Quotient.mk _ (rawId u)) f = f) ∧
      (∀ {u v : GraysonObj} (f : GraysonHom u v), homComp f (Quotient.mk _ (rawId v)) = f) ∧
      (∀ {u v w z : GraysonObj} (f : GraysonHom u v) (g : GraysonHom v w) (h : GraysonHom w z),
        homComp (homComp f g) h = homComp f (homComp g h)) ∧
      (∀ (m n : ℕ), ∃ e : (H m ≃ₗᵢ[ℂ] H m) × (H n ≃ₗᵢ[ℂ] H n) ≃ GraysonHom ⟨m, n⟩ ⟨m, n⟩,
        (∀ fg, e fg = Quotient.mk _ ⟨0, fg.1, fg.2⟩) ∧
        (∀ fg₁ fg₂, homComp (e fg₁) (e fg₂) = e (fg₁.1.trans fg₂.1, fg₁.2.trans fg₂.2))) := by
  let homComp : ∀ {u v w : GraysonObj}, GraysonHom u v → GraysonHom v w → GraysonHom u w :=
    fun {u v w} f g =>
      Quotient.map₂ (fun p q => rawComp p q) (fun _ _ hp _ _ hq => rawComp_respects hp hq) f g
  have hcomp_def : ∀ {u v w : GraysonObj} (p : RawHom u v) (q : RawHom v w),
      homComp (Quotient.mk _ p) (Quotient.mk _ q) = Quotient.mk _ (rawComp p q) := fun _ _ => rfl
  refine ⟨homComp, hcomp_def, ?_, ?_, ?_, ?_⟩
  · -- left identity
    intro u v f
    induction f using Quotient.inductionOn with | h p =>
    apply Quotient.sound
    refine ⟨zeroAddH p.aux, ?_, ?_⟩
    · ext x i
      dsimp only [rawComp, rawId] at x ⊢
      change p.fpos (orthoSum (idH u.pos) (zeroAddH p.aux) x) i =
        p.fpos (orthoSum (idH u.pos) (idH p.aux) (assocH u.pos 0 p.aux x)) i
      exact congrArg (fun y : H v.pos => y i) (congrArg p.fpos (by
        ext k
        refine Fin.addCases ?_ ?_ k
        · intro j
          rw [orthoSum_apply_cast, orthoSum_apply_cast]
          simp only [idH, Function.comp_def, assocH_apply]
          change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)
        · intro j
          rw [orthoSum_apply_nat, orthoSum_apply_nat]
          simp only [idH, zeroAddH_apply, Function.comp_def, assocH_apply]
          change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)))
    · ext x i
      dsimp only [rawComp, rawId] at x ⊢
      change p.fneg (orthoSum (idH u.neg) (zeroAddH p.aux) x) i =
        p.fneg (orthoSum (idH u.neg) (idH p.aux) (assocH u.neg 0 p.aux x)) i
      exact congrArg (fun y : H v.neg => y i) (congrArg p.fneg (by
        ext k
        refine Fin.addCases ?_ ?_ k
        · intro j
          rw [orthoSum_apply_cast, orthoSum_apply_cast]
          simp only [idH, Function.comp_def, assocH_apply]
          change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)
        · intro j
          rw [orthoSum_apply_nat, orthoSum_apply_nat]
          simp only [idH, zeroAddH_apply, Function.comp_def, assocH_apply]
          change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)))
  · -- right identity
    intro u v f
    induction f using Quotient.inductionOn with | h p =>
    apply Quotient.sound
    refine ⟨idH (p.aux + 0), ?_, ?_⟩
    · ext x i
      dsimp only [rawComp, rawId] at x ⊢
      change p.fpos (orthoSum (idH u.pos) (idH (p.aux + 0)) x) i =
        idH v.pos (orthoSum p.fpos (idH 0) (assocH u.pos p.aux 0 x)) i
      rw [orthoSum_id]
      change p.fpos x i = orthoSum p.fpos (idH 0) (assocH u.pos p.aux 0 x) (Fin.castAdd 0 i)
      rw [orthoSum_apply_cast]
      exact congrArg (fun y : H v.pos => y i) (congrArg p.fpos (by
        ext k; change x k = assocH u.pos p.aux 0 x (Fin.castAdd 0 k)
        rw [assocH_apply]; exact congrArg (fun s => x s) (by ext; simp)))
    · ext x i
      dsimp only [rawComp, rawId] at x ⊢
      change p.fneg (orthoSum (idH u.neg) (idH (p.aux + 0)) x) i =
        idH v.neg (orthoSum p.fneg (idH 0) (assocH u.neg p.aux 0 x)) i
      rw [orthoSum_id]
      change p.fneg x i = orthoSum p.fneg (idH 0) (assocH u.neg p.aux 0 x) (Fin.castAdd 0 i)
      rw [orthoSum_apply_cast]
      exact congrArg (fun y : H v.neg => y i) (congrArg p.fneg (by
        ext k; change x k = assocH u.neg p.aux 0 x (Fin.castAdd 0 k)
        rw [assocH_apply]; exact congrArg (fun s => x s) (by ext; simp)))
  · -- associativity: clean coordinate lemma!
    intro u v w z f g h
    induction f using Quotient.inductionOn with | h p =>
    induction g using Quotient.inductionOn with | h q =>
    induction h using Quotient.inductionOn with | h r =>
    apply Quotient.sound
    refine ⟨(assocH p.aux q.aux r.aux).symm, ?_, ?_⟩
    · ext x i
      dsimp only [rawComp, rawId] at x ⊢
      exact congrArg (fun y : H z.pos => y i) (by
        change r.fpos (orthoSum q.fpos (idH r.aux) (assocH v.pos q.aux r.aux
            (orthoSum p.fpos (idH (q.aux + r.aux)) (assocH u.pos p.aux (q.aux + r.aux)
              (orthoSum (idH u.pos) (assocH p.aux q.aux r.aux).symm x))))) =
          r.fpos (orthoSum ((assocH u.pos p.aux q.aux).trans ((orthoSum p.fpos (idH q.aux)).trans q.fpos))
            (idH r.aux) (assocH u.pos (p.aux + q.aux) r.aux x))
        congr 1
        have hEq1 : orthoSum p.fpos (idH (q.aux + r.aux)) (assocH u.pos p.aux (q.aux + r.aux)
            (orthoSum (idH u.pos) (assocH p.aux q.aux r.aux).symm x)) =
            orthoSum p.fpos (orthoSum (idH q.aux) (idH r.aux))
              (assocH u.pos p.aux (q.aux + r.aux)
                (orthoSum (idH u.pos) (assocH p.aux q.aux r.aux).symm x)) := by
          rw [orthoSum_id]
        rw [hEq1, ← orthoSum_assoc p.fpos (idH q.aux) (idH r.aux)]
        have hcomp_eq : orthoSum q.fpos (idH r.aux) (orthoSum (orthoSum p.fpos (idH q.aux)) (idH r.aux)
            (assocH (u.pos + p.aux) q.aux r.aux (assocH u.pos p.aux (q.aux + r.aux)
              (orthoSum (idH u.pos) (assocH p.aux q.aux r.aux).symm x)))) =
            orthoSum ((orthoSum p.fpos (idH q.aux)).trans q.fpos) (idH r.aux)
              (assocH (u.pos + p.aux) q.aux r.aux (assocH u.pos p.aux (q.aux + r.aux)
                (orthoSum (idH u.pos) (assocH p.aux q.aux r.aux).symm x))) := by
          have := DFunLike.congr_fun (orthoSum_trans (orthoSum p.fpos (idH q.aux)) (idH r.aux) q.fpos (idH r.aux))
            (assocH (u.pos + p.aux) q.aux r.aux (assocH u.pos p.aux (q.aux + r.aux)
              (orthoSum (idH u.pos) (assocH p.aux q.aux r.aux).symm x)))
          simpa [idH, LinearIsometryEquiv.refl_trans] using this
        rw [hcomp_eq]
        have hinner : assocH (u.pos + p.aux) q.aux r.aux (assocH u.pos p.aux (q.aux + r.aux)
            (orthoSum (idH u.pos) (assocH p.aux q.aux r.aux).symm x)) =
            orthoSum (assocH u.pos p.aux q.aux) (idH r.aux) (assocH u.pos (p.aux + q.aux) r.aux x) := by
          ext k
          refine Fin.addCases ?_ ?_ k
          · intro j
            rw [orthoSum_apply_cast]
            refine Fin.addCases ?_ ?_ j
            · intro i₁₂
              refine Fin.addCases ?_ ?_ i₁₂
              · intro i₁
                simp only [assocH_apply, Function.comp_def]
                change (orthoSum (idH u.pos) (assocH p.aux q.aux r.aux).symm x)
                    (finCongr _ (finCongr _ (Fin.castAdd r.aux (Fin.castAdd q.aux (Fin.castAdd p.aux i₁))))) = _
                have hidx : finCongr (Nat.add_assoc u.pos p.aux (q.aux + r.aux))
                    (finCongr (Nat.add_assoc (u.pos + p.aux) q.aux r.aux)
                      (Fin.castAdd r.aux (Fin.castAdd q.aux (Fin.castAdd p.aux i₁)))) =
                    Fin.castAdd (p.aux + (q.aux + r.aux)) i₁ := by ext; simp
                rw [hidx, orthoSum_apply_cast]
                change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)
              · intro i₂
                simp only [assocH_apply, Function.comp_def]
                change (orthoSum (idH u.pos) (assocH p.aux q.aux r.aux).symm x)
                    (finCongr _ (finCongr _ (Fin.castAdd r.aux (Fin.castAdd q.aux (Fin.natAdd u.pos i₂))))) = _
                have hidx : finCongr (Nat.add_assoc u.pos p.aux (q.aux + r.aux))
                    (finCongr (Nat.add_assoc (u.pos + p.aux) q.aux r.aux)
                      (Fin.castAdd r.aux (Fin.castAdd q.aux (Fin.natAdd u.pos i₂)))) =
                    Fin.natAdd u.pos (Fin.castAdd (q.aux + r.aux) i₂) := by ext; simp
                rw [hidx, orthoSum_apply_nat, assocH_symm_apply]
                change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)
            · intro i₃
              simp only [assocH_apply, Function.comp_def]
              change (orthoSum (idH u.pos) (assocH p.aux q.aux r.aux).symm x)
                  (finCongr _ (finCongr _ (Fin.castAdd r.aux (Fin.natAdd (u.pos + p.aux) i₃)))) = _
              have hidx : finCongr (Nat.add_assoc u.pos p.aux (q.aux + r.aux))
                  (finCongr (Nat.add_assoc (u.pos + p.aux) q.aux r.aux)
                    (Fin.castAdd r.aux (Fin.natAdd (u.pos + p.aux) i₃))) =
                  Fin.natAdd u.pos (Fin.natAdd p.aux (Fin.castAdd r.aux i₃)) := by ext; simp [Nat.add_assoc]
              rw [hidx, orthoSum_apply_nat, assocH_symm_apply]
              change x _ = x _; exact congrArg (fun s => x s) (by ext; simp [Nat.add_assoc])
          · intro j
            rw [orthoSum_apply_nat]
            simp only [assocH_apply, Function.comp_def]
            change (orthoSum (idH u.pos) (assocH p.aux q.aux r.aux).symm x)
                (finCongr _ (finCongr _ (Fin.natAdd (u.pos + p.aux + q.aux) j))) = _
            have hidx : finCongr (Nat.add_assoc u.pos p.aux (q.aux + r.aux))
                (finCongr (Nat.add_assoc (u.pos + p.aux) q.aux r.aux) (Fin.natAdd (u.pos + p.aux + q.aux) j)) =
                Fin.natAdd u.pos (Fin.natAdd p.aux (Fin.natAdd q.aux j)) := by ext; simp [Nat.add_assoc]
            rw [hidx, orthoSum_apply_nat, assocH_symm_apply]
            change x _ = x _; exact congrArg (fun s => x s) (by ext; simp [Nat.add_assoc])
        rw [hinner]
        have hcomp2 := DFunLike.congr_fun
          (orthoSum_trans (assocH u.pos p.aux q.aux) (idH r.aux) ((orthoSum p.fpos (idH q.aux)).trans q.fpos) (idH r.aux))
          (assocH u.pos (p.aux + q.aux) r.aux x)
        simpa [idH, LinearIsometryEquiv.refl_trans] using hcomp2)
    · ext x i
      dsimp only [rawComp, rawId] at x ⊢
      exact congrArg (fun y : H z.neg => y i) (by
        change r.fneg (orthoSum q.fneg (idH r.aux) (assocH v.neg q.aux r.aux
            (orthoSum p.fneg (idH (q.aux + r.aux)) (assocH u.neg p.aux (q.aux + r.aux)
              (orthoSum (idH u.neg) (assocH p.aux q.aux r.aux).symm x))))) =
          r.fneg (orthoSum ((assocH u.neg p.aux q.aux).trans ((orthoSum p.fneg (idH q.aux)).trans q.fneg))
            (idH r.aux) (assocH u.neg (p.aux + q.aux) r.aux x))
        congr 1
        have hEq1 : orthoSum p.fneg (idH (q.aux + r.aux)) (assocH u.neg p.aux (q.aux + r.aux)
            (orthoSum (idH u.neg) (assocH p.aux q.aux r.aux).symm x)) =
            orthoSum p.fneg (orthoSum (idH q.aux) (idH r.aux))
              (assocH u.neg p.aux (q.aux + r.aux)
                (orthoSum (idH u.neg) (assocH p.aux q.aux r.aux).symm x)) := by
          rw [orthoSum_id]
        rw [hEq1, ← orthoSum_assoc p.fneg (idH q.aux) (idH r.aux)]
        have hcomp_eq : orthoSum q.fneg (idH r.aux) (orthoSum (orthoSum p.fneg (idH q.aux)) (idH r.aux)
            (assocH (u.neg + p.aux) q.aux r.aux (assocH u.neg p.aux (q.aux + r.aux)
              (orthoSum (idH u.neg) (assocH p.aux q.aux r.aux).symm x)))) =
            orthoSum ((orthoSum p.fneg (idH q.aux)).trans q.fneg) (idH r.aux)
              (assocH (u.neg + p.aux) q.aux r.aux (assocH u.neg p.aux (q.aux + r.aux)
                (orthoSum (idH u.neg) (assocH p.aux q.aux r.aux).symm x))) := by
          have := DFunLike.congr_fun (orthoSum_trans (orthoSum p.fneg (idH q.aux)) (idH r.aux) q.fneg (idH r.aux))
            (assocH (u.neg + p.aux) q.aux r.aux (assocH u.neg p.aux (q.aux + r.aux)
              (orthoSum (idH u.neg) (assocH p.aux q.aux r.aux).symm x)))
          simpa [idH, LinearIsometryEquiv.refl_trans] using this
        rw [hcomp_eq]
        have hinner : assocH (u.neg + p.aux) q.aux r.aux (assocH u.neg p.aux (q.aux + r.aux)
            (orthoSum (idH u.neg) (assocH p.aux q.aux r.aux).symm x)) =
            orthoSum (assocH u.neg p.aux q.aux) (idH r.aux) (assocH u.neg (p.aux + q.aux) r.aux x) := by
          ext k
          refine Fin.addCases ?_ ?_ k
          · intro j
            rw [orthoSum_apply_cast]
            refine Fin.addCases ?_ ?_ j
            · intro i₁₂
              refine Fin.addCases ?_ ?_ i₁₂
              · intro i₁
                simp only [assocH_apply, Function.comp_def]
                change (orthoSum (idH u.neg) (assocH p.aux q.aux r.aux).symm x)
                    (finCongr _ (finCongr _ (Fin.castAdd r.aux (Fin.castAdd q.aux (Fin.castAdd p.aux i₁))))) = _
                have hidx : finCongr (Nat.add_assoc u.neg p.aux (q.aux + r.aux))
                    (finCongr (Nat.add_assoc (u.neg + p.aux) q.aux r.aux)
                      (Fin.castAdd r.aux (Fin.castAdd q.aux (Fin.castAdd p.aux i₁)))) =
                    Fin.castAdd (p.aux + (q.aux + r.aux)) i₁ := by ext; simp
                rw [hidx, orthoSum_apply_cast]
                change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)
              · intro i₂
                simp only [assocH_apply, Function.comp_def]
                change (orthoSum (idH u.neg) (assocH p.aux q.aux r.aux).symm x)
                    (finCongr _ (finCongr _ (Fin.castAdd r.aux (Fin.castAdd q.aux (Fin.natAdd u.neg i₂))))) = _
                have hidx : finCongr (Nat.add_assoc u.neg p.aux (q.aux + r.aux))
                    (finCongr (Nat.add_assoc (u.neg + p.aux) q.aux r.aux)
                      (Fin.castAdd r.aux (Fin.castAdd q.aux (Fin.natAdd u.neg i₂)))) =
                    Fin.natAdd u.neg (Fin.castAdd (q.aux + r.aux) i₂) := by ext; simp
                rw [hidx, orthoSum_apply_nat, assocH_symm_apply]
                change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)
            · intro i₃
              simp only [assocH_apply, Function.comp_def]
              change (orthoSum (idH u.neg) (assocH p.aux q.aux r.aux).symm x)
                  (finCongr _ (finCongr _ (Fin.castAdd r.aux (Fin.natAdd (u.neg + p.aux) i₃)))) = _
              have hidx : finCongr (Nat.add_assoc u.neg p.aux (q.aux + r.aux))
                  (finCongr (Nat.add_assoc (u.neg + p.aux) q.aux r.aux)
                    (Fin.castAdd r.aux (Fin.natAdd (u.neg + p.aux) i₃))) =
                  Fin.natAdd u.neg (Fin.natAdd p.aux (Fin.castAdd r.aux i₃)) := by ext; simp [Nat.add_assoc]
              rw [hidx, orthoSum_apply_nat, assocH_symm_apply]
              change x _ = x _; exact congrArg (fun s => x s) (by ext; simp [Nat.add_assoc])
          · intro j
            rw [orthoSum_apply_nat]
            simp only [assocH_apply, Function.comp_def]
            change (orthoSum (idH u.neg) (assocH p.aux q.aux r.aux).symm x)
                (finCongr _ (finCongr _ (Fin.natAdd (u.neg + p.aux + q.aux) j))) = _
            have hidx : finCongr (Nat.add_assoc u.neg p.aux (q.aux + r.aux))
                (finCongr (Nat.add_assoc (u.neg + p.aux) q.aux r.aux) (Fin.natAdd (u.neg + p.aux + q.aux) j)) =
                Fin.natAdd u.neg (Fin.natAdd p.aux (Fin.natAdd q.aux j)) := by ext; simp [Nat.add_assoc]
            rw [hidx, orthoSum_apply_nat, assocH_symm_apply]
            change x _ = x _; exact congrArg (fun s => x s) (by ext; simp [Nat.add_assoc])
        rw [hinner]
        have hcomp2 := DFunLike.congr_fun
          (orthoSum_trans (assocH u.neg p.aux q.aux) (idH r.aux) ((orthoSum p.fneg (idH q.aux)).trans q.fneg) (idH r.aux))
          (assocH u.neg (p.aux + q.aux) r.aux x)
        simpa [idH, LinearIsometryEquiv.refl_trans] using hcomp2)
  · -- stabilizer bijection End(m, n) ≃ U(m) × U(n)
    intro m n
    let fwd : (H m ≃ₗᵢ[ℂ] H m) × (H n ≃ₗᵢ[ℂ] H n) → GraysonHom ⟨m, n⟩ ⟨m, n⟩ :=
      fun fg => Quotient.mk _ ⟨0, fg.1, fg.2⟩
    let invFun : GraysonHom ⟨m, n⟩ ⟨m, n⟩ → (H m ≃ₗᵢ[ℂ] H m) × (H n ≃ₗᵢ[ℂ] H n) :=
      Quotient.lift (fun p : RawHom ⟨m, n⟩ ⟨m, n⟩ =>
        have ha : p.aux = 0 := by have := dim_eq_of_isom p.fpos; omega
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : m = m + p.aux))).trans p.fpos,
         (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : n = n + p.aux))).trans p.fneg))
      (fun p q ⟨α, h1, h2⟩ => by
        have hp0 : p.aux = 0 := by have := dim_eq_of_isom p.fpos; omega
        have hq0 : q.aux = 0 := by have := dim_eq_of_isom q.fpos; omega
        apply Prod.ext
        · ext x i
          have h1x := DFunLike.congr_fun h1
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : m = m + p.aux)) x)
          have hmid : orthoSum (idH m) α
              (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : m = m + p.aux)) x) =
              LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : m = m + q.aux)) x := by
            ext k
            refine Fin.addCases ?_ ?_ k
            · intro j
              rw [orthoSum_apply_cast]
              simp only [idH, Function.comp_def]
              change x _ = x _
              exact congrArg (fun s => x s) (by ext; simp)
            · intro j; exact absurd j.isLt (by omega)
          change p.fpos ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : m = m + p.aux))) x) i =
            q.fpos ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : m = m + q.aux))) x) i
          rw [← hmid]
          exact congrArg (fun y : H m => y i) h1x.symm
        · ext x i
          have h2x := DFunLike.congr_fun h2
            (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : n = n + p.aux)) x)
          have hmid : orthoSum (idH n) α
              (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : n = n + p.aux)) x) =
              LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : n = n + q.aux)) x := by
            ext k
            refine Fin.addCases ?_ ?_ k
            · intro j
              rw [orthoSum_apply_cast]
              simp only [idH, Function.comp_def]
              change x _ = x _
              exact congrArg (fun s => x s) (by ext; simp)
            · intro j; exact absurd j.isLt (by omega)
          change p.fneg ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : n = n + p.aux))) x) i =
            q.fneg ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : n = n + q.aux))) x) i
          rw [← hmid]
          exact congrArg (fun y : H n => y i) h2x.symm)
    refine ⟨⟨fwd, invFun, ?_, ?_⟩, fun _ => rfl, ?_⟩
    · intro ⟨f, g⟩
      apply Prod.ext <;> ext x i
      · change f (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr rfl) x) i = f x i
        exact congrArg (fun y : H m => y i) (congrArg f (by ext k; change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)))
      · change g (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr rfl) x) i = g x i
        exact congrArg (fun y : H n => y i) (congrArg g (by ext k; change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)))
    · intro q
      induction q using Quotient.inductionOn with | h p =>
      have hp0 : p.aux = 0 := by have := dim_eq_of_isom p.fpos; omega
      apply Quotient.sound
      refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr hp0.symm), ?_, ?_⟩
      · ext x i
        dsimp only [fwd, invFun] at x ⊢
        change p.fpos (orthoSum (idH m) (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr hp0.symm)) x) i =
          p.fpos (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : m = m + p.aux)) x) i
        exact congrArg (fun y : H m => y i) (congrArg p.fpos (by
          ext k
          refine Fin.addCases ?_ ?_ k
          · intro j
            rw [orthoSum_apply_cast]
            simp only [idH, Function.comp_def]
            change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)
          · intro j; exact absurd j.isLt (by omega)))
      · ext x i
        dsimp only [fwd, invFun] at x ⊢
        change p.fneg (orthoSum (idH n) (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr hp0.symm)) x) i =
          p.fneg (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : n = n + p.aux)) x) i
        exact congrArg (fun y : H n => y i) (congrArg p.fneg (by
          ext k
          refine Fin.addCases ?_ ?_ k
          · intro j
            rw [orthoSum_apply_cast]
            simp only [idH, Function.comp_def]
            change x _ = x _; exact congrArg (fun s => x s) (by ext; simp)
          · intro j; exact absurd j.isLt (by omega)))
    · intro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩
      apply Quotient.sound
      refine ⟨idH 0, ?_, ?_⟩
      · ext x i
        dsimp only [rawComp, fwd] at x ⊢
        have hpos : f₂ (f₁ (orthoSum (idH m) (idH 0) x)) =
            f₂ (orthoSum f₁ (idH 0) (assocH m 0 0 x)) := by
          congr 1; ext k
          change f₁ (orthoSum (idH m) (idH 0) x) k =
            orthoSum f₁ (idH 0) (assocH m 0 0 x) (Fin.castAdd 0 k)
          rw [orthoSum_apply_cast]; exact congrArg (fun y : H m => y k) (congrArg f₁ (by
            ext t; rw [orthoSum_id]; change x t = assocH m 0 0 x (Fin.castAdd 0 t)
            rw [assocH_apply]; exact congrArg (fun s => x s) (by ext; simp)))
        exact congrArg (fun y : H m => y i) hpos
      · ext x i
        dsimp only [rawComp, fwd] at x ⊢
        have hneg : g₂ (g₁ (orthoSum (idH n) (idH 0) x)) =
            g₂ (orthoSum g₁ (idH 0) (assocH n 0 0 x)) := by
          congr 1; ext k
          change g₁ _ k = orthoSum g₁ (idH 0) (assocH n 0 0 x) (Fin.castAdd 0 k)
          rw [orthoSum_apply_cast]; exact congrArg (fun y : H n => y k) (congrArg g₁ (by
            ext t; rw [orthoSum_id]; change x t = assocH n 0 0 x (Fin.castAdd 0 t)
            rw [assocH_apply]; exact congrArg (fun s => x s) (by ext; simp)))
        exact congrArg (fun y : H n => y i) hneg

lemma nonempty_hom_iff (u v : GraysonObj) :
    Nonempty (GraysonHom u v) ↔ (u.pos : ℤ) - u.neg = (v.pos : ℤ) - v.neg ∧ u.pos ≤ v.pos := by
  constructor
  · rintro ⟨f⟩
    induction f using Quotient.inductionOn with | h p =>
    have h1 := dim_eq_of_isom p.fpos
    have h2 := dim_eq_of_isom p.fneg
    omega
  · rintro ⟨hd, hle⟩
    refine ⟨Quotient.mk _ ⟨v.pos - u.pos,
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : u.pos + (v.pos - u.pos) = v.pos)),
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (by omega : u.neg + (v.pos - u.pos) = v.neg))⟩⟩

lemma pi0_iff (u v : GraysonObj) :
    Relation.EqvGen (fun x y => Nonempty (GraysonHom x y)) u v ↔
      (u.pos : ℤ) - u.neg = (v.pos : ℤ) - v.neg := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact ((nonempty_hom_iff x y).mp hxy).1
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hd
    let w : GraysonObj := ⟨max u.pos v.pos, max u.neg v.neg⟩
    have huw : Nonempty (GraysonHom u w) := (nonempty_hom_iff u w).mpr ⟨by dsimp only [w]; omega, by dsimp only [w]; omega⟩
    have hvw : Nonempty (GraysonHom v w) := (nonempty_hom_iff v w).mpr ⟨by dsimp only [w]; omega, by dsimp only [w]; omega⟩
    exact Relation.EqvGen.trans u w v (Relation.EqvGen.rel u w huw)
      (Relation.EqvGen.symm v w (Relation.EqvGen.rel v w hvw))

end OMA83370

theorem OMA.solution : type_of% @OMA.S_mo_83370.main :=
  ⟨OMA83370.rawComp_respects, OMA83370.grayson_cat_and_stab, OMA83370.nonempty_hom_iff, OMA83370.pi0_iff⟩
