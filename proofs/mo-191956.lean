import OMAStatements.S_mo_191956
import Mathlib

open OMA.S_mo_191956

private lemma lift_fin_eq {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (D : DirRingColim I) (n : ℕ) (i j : I)
    (g₁ : Fin n → D.A i) (g₂ : Fin n → D.A j)
    (heq : ∀ t : Fin n, D.ι i (g₁ t) = D.ι j (g₂ t)) :
    ∃ (k : I) (h1 : i ≤ k) (h2 : j ≤ k),
      ∀ t : Fin n, D.tr h1 (g₁ t) = D.tr h2 (g₂ t) := by
  letI := D.instCR
  letI := D.instCRL
  obtain ⟨k0, hk0i, hk0j⟩ := directed_of (· ≤ ·) i j
  have hstep : ∀ (s : Finset (Fin n)),
      ∃ (k : I) (hk : k0 ≤ k), ∀ t ∈ s,
        D.tr (hk0i.trans hk) (g₁ t) = D.tr (hk0j.trans hk) (g₂ t) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨k0, le_refl _, by simp⟩
    | @insert t s _ ih =>
      obtain ⟨k1, hk1, hks⟩ := ih
      have hzero : D.ι k1 (D.tr (hk0i.trans hk1) (g₁ t) - D.tr (hk0j.trans hk1) (g₂ t)) = 0 := by
        rw [map_sub]
        have h1 : D.ι k1 (D.tr (hk0i.trans hk1) (g₁ t)) = D.ι i (g₁ t) :=
          RingHom.congr_fun (D.ι_comm (hk0i.trans hk1)) (g₁ t)
        have h2 : D.ι k1 (D.tr (hk0j.trans hk1) (g₂ t)) = D.ι j (g₂ t) :=
          RingHom.congr_fun (D.ι_comm (hk0j.trans hk1)) (g₂ t)
        rw [h1, h2, heq t, sub_self]
      obtain ⟨k2, hk12, hk2_zero⟩ := D.ker_eq k1 _ hzero
      refine ⟨k2, hk1.trans hk12, ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hus
      · rw [map_sub, sub_eq_zero] at hk2_zero
        have h1 : D.tr hk12 (D.tr (hk0i.trans hk1) (g₁ u)) = D.tr (hk0i.trans (hk1.trans hk12)) (g₁ u) :=
          RingHom.congr_fun (D.tr_comp (hk0i.trans hk1) hk12) (g₁ u)
        have h2 : D.tr hk12 (D.tr (hk0j.trans hk1) (g₂ u)) = D.tr (hk0j.trans (hk1.trans hk12)) (g₂ u) :=
          RingHom.congr_fun (D.tr_comp (hk0j.trans hk1) hk12) (g₂ u)
        rwa [h1, h2] at hk2_zero
      · have h1 : D.tr (hk0i.trans (hk1.trans hk12)) (g₁ u) =
            D.tr hk12 (D.tr (hk0i.trans hk1) (g₁ u)) :=
          (RingHom.congr_fun (D.tr_comp (hk0i.trans hk1) hk12) (g₁ u)).symm
        have h2 : D.tr (hk0j.trans (hk1.trans hk12)) (g₂ u) =
            D.tr hk12 (D.tr (hk0j.trans hk1) (g₂ u)) :=
          (RingHom.congr_fun (D.tr_comp (hk0j.trans hk1) hk12) (g₂ u)).symm
        rw [h1, h2, hks u hus]
  obtain ⟨k, hk, hkall⟩ := hstep Finset.univ
  exact ⟨k, hk0i.trans hk, hk0j.trans hk, fun t => hkall t (Finset.mem_univ t)⟩

private lemma lift_fin {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (D : DirRingColim I) (n : ℕ) (f : Fin n → D.L) :
    ∃ (i : I) (g : Fin n → D.A i), ∀ t : Fin n, D.ι i (g t) = f t := by
  letI := D.instCR
  letI := D.instCRL
  have hstep : ∀ (s : Finset (Fin n)),
      ∃ (i : I) (g : Fin n → D.A i), ∀ t ∈ s, D.ι i (g t) = f t := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨i0⟩ := ‹Nonempty I›
      exact ⟨i0, fun _ => 0, by simp⟩
    | @insert t s _ ih =>
      obtain ⟨i1, g1, hg1⟩ := ih
      obtain ⟨i2, x2, hx2⟩ := D.surj (f t)
      obtain ⟨k, h1, h2⟩ := directed_of (· ≤ ·) i1 i2
      refine ⟨k, fun u => if u = t then D.tr h2 x2 else D.tr h1 (g1 u), ?_⟩
      intro u hu
      by_cases hut : u = t
      · subst hut; simp only [↓reduceIte]
        exact (RingHom.congr_fun (D.ι_comm h2) x2).trans hx2
      · simp only [if_neg hut]
        have hus : u ∈ s := (Finset.mem_insert.mp hu).resolve_left hut
        exact (RingHom.congr_fun (D.ι_comm h1) (g1 u)).trans (hg1 u hus)
  obtain ⟨i, g, hgall⟩ := hstep Finset.univ
  exact ⟨i, g, fun t => hgall t (Finset.mem_univ t)⟩

theorem OMA.solution : type_of% @OMA.S_mo_191956.main := by
  intro I _ _ _ D
  letI := D.instCR
  letI := D.instCRL
  have hunit_surj : ∀ u : D.Lˣ, ∃ (i : I) (v : (D.A i)ˣ),
      Units.map (D.ι i).toMonoidHom v = u := by
    intro u
    obtain ⟨i, g, hg⟩ := lift_fin D 2 ![u.val, u.inv]
    have hg0 : D.ι i (g 0) = u.val := hg 0
    have hg1 : D.ι i (g 1) = u.inv := hg 1
    have hzero : D.ι i (g 0 * g 1 - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hg0, hg1, u.val_inv, sub_self]
    obtain ⟨j, hij, hj⟩ := D.ker_eq i _ hzero
    rw [map_sub, map_mul, map_one, sub_eq_zero] at hj
    let v : (D.A j)ˣ :=
      { val := D.tr hij (g 0)
        inv := D.tr hij (g 1)
        val_inv := hj
        inv_val := by rw [mul_comm]; exact hj }
    refine ⟨j, v, Units.ext ?_⟩
    change D.ι j (D.tr hij (g 0)) = u.val
    exact (RingHom.congr_fun (D.ι_comm hij) (g 0)).trans hg0
  refine ⟨fun n => ⟨lift_fin D n, lift_fin_eq D n⟩, ⟨hunit_surj, ?_⟩, ?_, ?_⟩
  · intro i j v₁ v₂ heq
    have hval : D.ι i v₁.val = D.ι j v₂.val := congrArg Units.val heq
    obtain ⟨k, h1, h2, hk⟩ := lift_fin_eq D 1 i j (fun _ => v₁.val) (fun _ => v₂.val) (fun _ => hval)
    exact ⟨k, h1, h2, Units.ext (hk 0)⟩
  · intro n
    refine ⟨?_, ?_⟩
    · intro M
      let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
      let f : Fin (n * n + n * n) → D.L := fun idx =>
        if h : idx.1 < n * n then
          M.val (e.symm ⟨idx.1, h⟩).1 (e.symm ⟨idx.1, h⟩).2
        else
          M.inv (e.symm ⟨idx.1 - n * n, by omega⟩).1 (e.symm ⟨idx.1 - n * n, by omega⟩).2
      obtain ⟨i, g, hg⟩ := lift_fin D (n * n + n * n) f
      let A1 : Matrix (Fin n) (Fin n) (D.A i) :=
        Matrix.of fun r c => g ⟨(e (r, c)).1, by have := (e (r, c)).2; omega⟩
      let A2 : Matrix (Fin n) (Fin n) (D.A i) :=
        Matrix.of fun r c => g ⟨(e (r, c)).1 + n * n, by have := (e (r, c)).2; omega⟩
      have hA1 : A1.map (D.ι i) = M.val := by
        ext r c
        change D.ι i (g ⟨(e (r, c)).1, _⟩) = M.val r c
        rw [hg]; simp only [f, (e (r, c)).2, ↓reduceDIte]
        rw [show (⟨(e (r, c)).1, (e (r, c)).2⟩ : Fin (n * n)) = e (r, c) from rfl, e.symm_apply_apply]
      have hA2 : A2.map (D.ι i) = M.inv := by
        ext r c
        change D.ι i (g ⟨(e (r, c)).1 + n * n, _⟩) = M.inv r c
        rw [hg]; simp only [f]
        rw [dif_neg (by omega)]
        have hidx : (⟨(e (r, c)).1 + n * n - n * n, by omega⟩ : Fin (n * n)) = e (r, c) := by
          apply Fin.ext; simp
        rw [hidx, e.symm_apply_apply]
      let gEq1 : Fin (n * n + n * n) → D.A i := fun idx =>
        if h : idx.1 < n * n then
          (A1 * A2) (e.symm ⟨idx.1, h⟩).1 (e.symm ⟨idx.1, h⟩).2
        else
          (A2 * A1) (e.symm ⟨idx.1 - n * n, by omega⟩).1 (e.symm ⟨idx.1 - n * n, by omega⟩).2
      let gEq2 : Fin (n * n + n * n) → D.A i := fun idx =>
        if h : idx.1 < n * n then
          (1 : Matrix (Fin n) (Fin n) (D.A i)) (e.symm ⟨idx.1, h⟩).1 (e.symm ⟨idx.1, h⟩).2
        else
          (1 : Matrix (Fin n) (Fin n) (D.A i)) (e.symm ⟨idx.1 - n * n, by omega⟩).1 (e.symm ⟨idx.1 - n * n, by omega⟩).2
      have hι_eq : ∀ idx, D.ι i (gEq1 idx) = D.ι i (gEq2 idx) := by
        intro idx
        by_cases hlt : idx.1 < n * n
        · simp only [gEq1, gEq2, dif_pos hlt]
          have hm : (A1 * A2).map (D.ι i) = (1 : Matrix (Fin n) (Fin n) D.L) := by
            rw [Matrix.map_mul, hA1, hA2, M.val_inv]
          have h1 := congrFun (congrFun hm (e.symm ⟨idx.1, hlt⟩).1) (e.symm ⟨idx.1, hlt⟩).2
          have h1_rhs : (1 : Matrix (Fin n) (Fin n) (D.A i)).map (D.ι i) = 1 :=
            Matrix.map_one (D.ι i) (map_zero _) (map_one _)
          rw [← h1_rhs] at h1
          exact h1
        · simp only [gEq1, gEq2, dif_neg hlt]
          have hm : (A2 * A1).map (D.ι i) = (1 : Matrix (Fin n) (Fin n) D.L) := by
            rw [Matrix.map_mul, hA1, hA2, M.inv_val]
          have h1 := congrFun (congrFun hm (e.symm ⟨idx.1 - n * n, by omega⟩).1)
            (e.symm ⟨idx.1 - n * n, by omega⟩).2
          have h1_rhs : (1 : Matrix (Fin n) (Fin n) (D.A i)).map (D.ι i) = 1 :=
            Matrix.map_one (D.ι i) (map_zero _) (map_one _)
          rw [← h1_rhs] at h1
          exact h1
      obtain ⟨k, h1, _, hkeq⟩ := lift_fin_eq D (n * n + n * n) i i gEq1 gEq2 hι_eq
      have hmul1 : A1.map (D.tr h1) * A2.map (D.tr h1) = 1 := by
        ext r c
        have h := hkeq ⟨(e (r, c)).1, by have := (e (r, c)).2; omega⟩
        simp only [gEq1, gEq2, dif_pos (e (r, c)).2] at h
        rw [show (⟨(e (r, c)).1, (e (r, c)).2⟩ : Fin (n * n)) = e (r, c) from rfl,
          e.symm_apply_apply] at h
        have hmap1 : (A1 * A2).map (D.tr h1) = A1.map (D.tr h1) * A2.map (D.tr h1) :=
          Matrix.map_mul
        have hmapI : (1 : Matrix (Fin n) (Fin n) (D.A i)).map (D.tr h1) = 1 :=
          Matrix.map_one (D.tr h1) (map_zero _) (map_one _)
        rw [← hmap1, ← hmapI]; exact h
      have hmul2 : A2.map (D.tr h1) * A1.map (D.tr h1) = 1 := by
        ext r c
        have h := hkeq ⟨(e (r, c)).1 + n * n, by have := (e (r, c)).2; omega⟩
        simp only [gEq1, gEq2] at h
        rw [dif_neg (by omega), dif_neg (by omega)] at h
        have hidx : (⟨(e (r, c)).1 + n * n - n * n, by omega⟩ : Fin (n * n)) = e (r, c) := by
          apply Fin.ext; simp
        rw [hidx, e.symm_apply_apply] at h
        have hmap1 : (A2 * A1).map (D.tr h1) = A2.map (D.tr h1) * A1.map (D.tr h1) :=
          Matrix.map_mul
        have hmapI : (1 : Matrix (Fin n) (Fin n) (D.A i)).map (D.tr h1) = 1 :=
          Matrix.map_one (D.tr h1) (map_zero _) (map_one _)
        rw [← hmap1, ← hmapI]; exact h
      let N : Matrix.GeneralLinearGroup (Fin n) (D.A k) :=
        { val := A1.map (D.tr h1), inv := A2.map (D.tr h1), val_inv := hmul1, inv_val := hmul2 }
      refine ⟨k, N, ?_⟩
      ext r c
      change D.ι k (D.tr h1 (A1 r c)) = M.val r c
      exact (RingHom.congr_fun (D.ι_comm h1) (A1 r c)).trans (congrFun (congrFun hA1 r) c)
    · intro i j N₁ N₂ heq
      let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
      let g1 : Fin (n * n) → D.A i := fun t => N₁.val (e.symm t).1 (e.symm t).2
      let g2 : Fin (n * n) → D.A j := fun t => N₂.val (e.symm t).1 (e.symm t).2
      have hg : ∀ t, D.ι i (g1 t) = D.ι j (g2 t) := fun t =>
        congrFun (congrFun heq (e.symm t).1) (e.symm t).2
      obtain ⟨k, h1, h2, hk⟩ := lift_fin_eq D (n * n) i j g1 g2 hg
      refine ⟨k, h1, h2, ?_⟩
      ext r c
      have h := hk (e (r, c))
      simpa [g1, g2, e.symm_apply_apply] using h
  · intro m
    refine ⟨?_, ?_⟩
    · intro u
      obtain ⟨i, v, hv⟩ := hunit_surj u
      exact ⟨i, v, 1, by simp; exact hv⟩
    · rintro i j v₁ v₂ ⟨w, hw⟩
      obtain ⟨l, w0, hw0⟩ := hunit_surj w
      obtain ⟨k0, hki, hkj⟩ := directed_of (· ≤ ·) i j
      obtain ⟨k1, hk01, hkl⟩ := directed_of (· ≤ ·) k0 l
      have hval : D.ι k1 ((Units.map (D.tr (hki.trans hk01)).toMonoidHom v₁).val) =
          D.ι k1 ((Units.map (D.tr (hkj.trans hk01)).toMonoidHom v₂ *
            (Units.map (D.tr hkl).toMonoidHom w0) ^ m).val) := by
        have h1 : D.ι k1 (D.tr (hki.trans hk01) v₁.val) = D.ι i v₁.val :=
          RingHom.congr_fun (D.ι_comm (hki.trans hk01)) v₁.val
        have h2 : D.ι k1 (D.tr (hkj.trans hk01) v₂.val) = D.ι j v₂.val :=
          RingHom.congr_fun (D.ι_comm (hkj.trans hk01)) v₂.val
        have h3 : D.ι k1 (D.tr hkl w0.val) = w.val :=
          (RingHom.congr_fun (D.ι_comm hkl) w0.val).trans (congrArg Units.val hw0)
        change D.ι k1 (D.tr (hki.trans hk01) v₁.val) =
          D.ι k1 (D.tr (hkj.trans hk01) v₂.val * (D.tr hkl w0.val) ^ m)
        rw [h1, map_mul, map_pow, h2, h3]
        exact congrArg Units.val hw
      have hzero : D.ι k1 ((Units.map (D.tr (hki.trans hk01)).toMonoidHom v₁).val -
          (Units.map (D.tr (hkj.trans hk01)).toMonoidHom v₂ *
            (Units.map (D.tr hkl).toMonoidHom w0) ^ m).val) = 0 := by
        rw [map_sub, hval, sub_self]
      obtain ⟨k, h1k, hk⟩ := D.ker_eq k1 _ hzero
      rw [map_sub, sub_eq_zero] at hk
      refine ⟨k, (hki.trans hk01).trans h1k, (hkj.trans hk01).trans h1k,
        Units.map (D.tr (hkl.trans h1k)).toMonoidHom w0, Units.ext ?_⟩
      have hL : D.tr h1k (D.tr (hki.trans hk01) v₁.val) = D.tr ((hki.trans hk01).trans h1k) v₁.val :=
        RingHom.congr_fun (D.tr_comp _ _) v₁.val
      have hR1 : D.tr h1k (D.tr (hkj.trans hk01) v₂.val) = D.tr ((hkj.trans hk01).trans h1k) v₂.val :=
        RingHom.congr_fun (D.tr_comp _ _) v₂.val
      have hR2 : D.tr h1k (D.tr hkl w0.val) = D.tr (hkl.trans h1k) w0.val :=
        RingHom.congr_fun (D.tr_comp _ _) w0.val
      change D.tr ((hki.trans hk01).trans h1k) v₁.val =
        D.tr ((hkj.trans hk01).trans h1k) v₂.val * (D.tr (hkl.trans h1k) w0.val) ^ m
      rw [← hL, ← hR1, ← hR2, ← map_pow, ← map_mul]
      exact hk
