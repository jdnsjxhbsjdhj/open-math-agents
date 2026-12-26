import OMAStatements.S_mo_419707
import Mathlib
-- ID: mo-419707
-- UTC: 2026-12-25T15:03:49Z
-- SHA: 740a566f2615d7808e0bfad673911d8b444c71df
-- Model: GPT-6

open OMA.S_mo_419707 FirstOrder FirstOrder.Language Filter Function

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_419707.main := by
  classical
  have build (M : Type) [memLang.Structure M] (hM : Basic M) (I : Type) [LinearOrder I] :
      ∃ (N : Type) (_ : memLang.Structure N), Nonempty N ∧ memLang.ElementarilyEquivalent M N ∧
        ∃ c : I → N, Indiscernibles c := by
    obtain ⟨⟨z, hz⟩, hs⟩ := hM
    let : Nonempty M := ⟨z⟩
    choose succ hsucc using hs
    let f : ℕ → M := Nat.rec z (fun _ x => succ x)
    have step (n : ℕ) (x : M) : Mem x (f (n+1)) ↔ Mem x (f n) ∨ x = f n :=
      hsucc (f n) x
    have ord (n : ℕ) : OMA.S_mo_419707.Ord (f n) := by
      induction n with
      | zero => exact ⟨fun b _ h => (hz b h).elim, fun b h => (hz b h).elim⟩
      | succ n ih =>
        constructor
        · intro b c hb hc
          apply (step n c).mpr
          rcases (step n b).mp hb with h | rfl
          · exact Or.inl (ih.1 b c h hc)
          · exact Or.inl hc
        · intro b hb
          rcases (step n b).mp hb with h | rfl
          · exact ih.2 b h
          · exact ih.1
    have irr (n : ℕ) : ¬ Mem (f n) (f n) := by
      induction n with
      | zero => exact hz z
      | succ n ih =>
        intro h
        have h' := (step n (f n)).mpr (Or.inr rfl)
        rcases (step n _).mp h with h | h
        · exact ih ((ord n).1 _ _ h h')
        · rw [h] at h'; exact ih h'
    have inc (i j : ℕ) (h : i < j) : Mem (f i) (f j) := by
      induction j with
      | zero => omega
      | succ j ih =>
        apply (step j _).mpr
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hl
        · exact Or.inr rfl
        · exact Or.inl (ih hl)
    -- Iterated ultrafilter quantification in the order of the tuple.
    let U := Ultrafilter.of (atTop : Filter ℕ)
    let D : (n : ℕ) → ((Fin n → ℕ) → Prop) → Prop :=
      Nat.rec (motive := fun n => ((Fin n → ℕ) → Prop) → Prop)
        (fun P => P (fun i => Fin.elim0 i))
        (fun n d P => ∀ᶠ k in (U : Filter ℕ), d (fun x => P (Fin.cons k x)))
    have finiteLaw (s : Finset I) : ∃ W : Ultrafilter (I → ℕ),
        ∀ (n : ℕ) (t : Fin n → I), StrictMono t → (∀ j, t j ∈ s) →
        ∀ P : (Fin n → ℕ) → Prop,
          (∀ᶠ g in (W : Filter (I → ℕ)), P (g ∘ t)) ↔ D n P := by
      induction s using Finset.induction_on_min with
      | empty =>
        refine ⟨pure (fun _ => 0), ?_⟩
        rintro (_ | n) t ht hm P
        · change P ((fun _ => 0) ∘ t) ↔ P _
          rw [Subsingleton.elim ((fun _ : I => (0 : ℕ)) ∘ t) (fun i => Fin.elim0 i)]
        · simpa using hm 0
      | insert i s hi ih =>
        obtain ⟨W, hw⟩ := ih
        refine ⟨U.bind (fun k => W.map (fun g => update g i k)), ?_⟩
        intro n t ht hm P
        change (∀ᶠ k in (U : Filter ℕ), ∀ᶠ g in (W : Filter (I → ℕ)),
          P (update g i k ∘ t)) ↔ D n P
        by_cases hit : ∃ j, t j = i
        · cases n with
          | zero => obtain ⟨j, _⟩ := hit; exact Fin.elim0 j
          | succ n =>
            obtain ⟨j, hj⟩ := hit
            have he : t 0 = i := by
              rcases Finset.mem_insert.mp (hm 0) with h | h
              · exact h
              · exact absurd (ht.monotone (Fin.zero_le j)) (not_le.mpr (hj.symm ▸ hi _ h : t j < t 0))
            have ne (l : Fin n) : t l.succ ≠ i := ne_of_gt (he ▸ ht (Fin.succ_pos l) : i < t l.succ)
            have mem (l : Fin n) : t l.succ ∈ s := (Finset.mem_insert.mp (hm _)).resolve_left (ne l)
            change _ ↔ ∀ᶠ k in (U : Filter ℕ), D n (fun x => P (Fin.cons k x))
            apply eventually_congr
            exact Eventually.of_forall fun k => by
              rw [← hw n (t ∘ Fin.succ) (ht.comp Fin.strictMono_succ) mem]
              apply eventually_congr
              exact Eventually.of_forall fun g => by
                have eq : update g i k ∘ t = Fin.cons k (g ∘ (t ∘ Fin.succ)) := by
                  funext l
                  cases l using Fin.cases with
                  | zero => simp [he]
                  | succ l => simp [ne l]
                rw [eq]
        · push Not at hit
          have mem (j : Fin n) : t j ∈ s := (Finset.mem_insert.mp (hm j)).resolve_left (hit j)
          have eq (k : ℕ) (g : I → ℕ) : update g i k ∘ t = g ∘ t := by
            funext j
            exact update_of_ne (hit j) _ _
          simp only [eq, eventually_const, hw n t ht mem]
    choose W hw using finiteLaw
    let V := Ultrafilter.of (atTop : Filter (Finset I))
    let F := V.bind W
    have law (n : ℕ) (t : Fin n → I) (ht : StrictMono t) (P : (Fin n → ℕ) → Prop) :
        (∀ᶠ g in (F : Filter (I → ℕ)), P (g ∘ t)) ↔ D n P := by
      change (∀ᶠ s in (V : Filter (Finset I)), ∀ᶠ g in (W s : Filter (I → ℕ)),
        P (g ∘ t)) ↔ D n P
      apply Iff.trans _ (eventually_const (f := (V : Filter (Finset I))))
      apply eventually_congr
      filter_upwards [(eventually_ge_atTop (Finset.univ.image t)).filter_mono
        (Ultrafilter.of_le (atTop : Filter (Finset I)))] with s hs'
      exact hw s n t ht (fun j => hs' (Finset.mem_image_of_mem t (Finset.mem_univ j))) P
    have lt (i j : I) (h : i < j) : ∀ᶠ g in (F : Filter (I → ℕ)), g i < g j := by
      have ht : StrictMono ![i,j] := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> first | exact h | exact absurd hab (by decide)
      apply (law 2 ![i,j] ht (fun x => x 0 < x 1)).mpr
      change ∀ᶠ k in (U : Filter ℕ), ∀ᶠ l in (U : Filter ℕ), k < l
      exact Eventually.of_forall fun k => (eventually_gt_atTop k).filter_mono (Ultrafilter.of_le _)
    let A := I → ℕ
    let B : A → Type := fun _ => M
    let N := (F : Filter A).Product B
    let mk : (A → M) → N := fun x => Quotient.mk _ x
    let v : I → A → M := fun i g => f (g i)
    let c : I → N := mk ∘ v
    have rep (a : N) : ∃ x, mk x = a := Quotient.exists_rep a
    have mem (x y : A → M) : Mem (mk x) (mk y) ↔ ∀ᶠ g in (F : Filter A), Mem (x g) (y g) := by
      unfold Mem
      have ex : ![mk x, mk y] = fun i => mk (![x,y] i) := by
        funext i; fin_cases i <;> rfl
      rw [ex]
      refine Iff.trans (relMap_quotient_mk' (L := memLang)
        (s := (F : Filter A).productSetoid B) MemRel.mem ![x,y]) ?_
      change (∀ᶠ g in (F : Filter A), Structure.RelMap (L := memLang) MemRel.mem
        (fun i => ![x,y] i g)) ↔ _
      apply eventually_congr
      exact Eventually.of_forall fun g => by
        have eq : (fun i => ![x,y] i g) = ![x g,y g] := by
          funext i; fin_cases i <;> rfl
        rw [eq]
    have tr (x : A → M) (hx : ∀ᶠ g in (F : Filter A), OMA.S_mo_419707.Trans (x g)) :
        OMA.S_mo_419707.Trans (mk x) := by
      intro b d
      obtain ⟨y, rfl⟩ := rep b
      obtain ⟨w, rfl⟩ := rep d
      rw [mem, mem, mem]
      intro h1 h2
      filter_upwards [hx, h1, h2] with g hg h1 h2
      exact hg _ _ h1 h2
    refine ⟨N, inferInstance, ⟨mk (fun _ => z)⟩, ?_, c, ?_, ?_, ?_⟩
    · apply elementarilyEquivalent_iff.mpr
      intro φ
      exact ((Ultraproduct.sentence_realize (M := B) (u := F) φ).trans (eventually_const (f := (F : Filter A)) (p := M ⊨ φ))).symm
    · intro i
      refine ⟨tr (v i) (Eventually.of_forall fun g => (ord (g i)).1), ?_⟩
      intro b hb
      obtain ⟨x, rfl⟩ := rep b
      exact tr x (((mem x (v i)).mp hb).mono fun g hg => (ord (g i)).2 _ hg)
    · intro i j hij
      refine ⟨(mem (v i) (v j)).mpr ((lt i j hij).mono fun g hg => inc _ _ hg), ?_⟩
      intro he
      have eq : ∀ᶠ g in (F : Filter A), v i g = v j g :=
        Quotient.exact (s := (F : Filter A).productSetoid B) he
      obtain ⟨g, hg, heq⟩ := ((lt i j hij).and eq).exists
      change f (g i) = f (g j) at heq
      have hmem := inc _ _ hg
      rw [heq] at hmem
      exact irr (g j) hmem
    · intro n φ s t hs ht
      have same (r : Fin n → I) (hr : StrictMono r) :
          φ.Realize (c ∘ r) ↔ D n (fun x => φ.Realize (f ∘ x)) :=
        (Ultraproduct.realize_formula_cast (M := B) (u := F) φ (v ∘ r)).trans
          (law n r hr (fun x => φ.Realize (f ∘ x)))
      exact (same s hs).trans (same t ht).symm
  refine ⟨?_, ?_, ?_⟩
  · intro M _ hM I _
    obtain ⟨N, inst, _, he, hc⟩ := build M hM I
    exact ⟨N, inst, he, hc⟩
  · intro T hT I _
    constructor
    · rintro ⟨M⟩
      obtain ⟨N, inst, hn, he, hc⟩ := build M (hT M inferInstance) I
      exact ⟨N, inst, hn, he.theory_model_iff.mp inferInstance, hc⟩
    · rintro ⟨N, inst, hn, ht, _⟩
      exact ⟨Theory.ModelType.of T N⟩
  · intro N _ I _ _ c hc i hd
    obtain ⟨φ, hφ⟩ := hd
    obtain ⟨j, hj⟩ := exists_ne i
    have e (k : I) : c ∘ (fun _ : Fin 1 => k) = ![c k] := by
      funext a; fin_cases a; rfl
    have h := hc.2.2 1 φ (fun _ => i) (fun _ => j)
      (fun a b hab => (hab.ne (Subsingleton.elim a b)).elim)
      (fun a b hab => (hab.ne (Subsingleton.elim a b)).elim)
    rw [e, e, hφ, hφ] at h
    have eq := h.mp rfl
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact (hc.2.1 j i hlt).2 eq
    · exact (hc.2.1 i j hgt).2 eq.symm

