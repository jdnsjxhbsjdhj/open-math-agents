import OMAStatements.S_mo_375186

open OMA.S_mo_375186

namespace OMA.S_mo_375186.Proof

private theorem elemEmb_mem {M : Type} {mem : M → M → Prop} {j : M → M}
    (hj : IsElemEmb mem j) (x y : M) :
    mem (j x) (j y) ↔ mem x y := by
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  let ρ : Fin 2 → M := fun i => if i.val = 0 then x else y
  simpa [Sat, ρ, i0, i1] using hj 2 (SetFormula.mem i0 i1) ρ

private theorem elemEmb_comp {M : Type} {mem : M → M → Prop} {j k : M → M}
    (hj : IsElemEmb mem j) (hk : IsElemEmb mem k) :
    IsElemEmb mem (fun x => k (j x)) := by
  intro n φ ρ
  exact (hk n φ (fun i => j (ρ i))).trans (hj n φ ρ)

private theorem elemEmb_id {M : Type} (mem : M → M → Prop) :
    IsElemEmb mem (fun x => x) := by
  intro n φ ρ
  rfl

private theorem ord_nondecreasing {M : Type} {mem : M → M → Prop} (O : OrdModel M mem)
    {j : M → M} (hOrd : ∀ x, O.Ord x → O.Ord (j x))
    (hMem : ∀ x y, mem (j x) (j y) ↔ mem x y) :
    ∀ x : {a : M // O.Ord a}, x.1 = j x.1 ∨ mem x.1 (j x.1) := by
  intro x
  refine WellFounded.induction (C := fun a : {b : M // O.Ord b} => a.1 = j a.1 ∨ mem a.1 (j a.1)) O.wf x ?_
  intro a ih
  rcases O.trich a.1 (j a.1) a.2 (hOrd a.1 a.2) with hlt | heq | hgt
  · exact Or.inr hlt
  · exact Or.inl heq
  · exfalso
    let ja : {b : M // O.Ord b} := ⟨j a.1, hOrd a.1 a.2⟩
    have hja : mem ja.1 a.1 := hgt
    have hjja : mem (j ja.1) ja.1 := (hMem ja.1 a.1).2 hgt
    rcases ih ja hja with heq' | hlt'
    · rw [← heq'] at hjja
      exact O.irrefl ja.1 ja.2 hjja
    · have hself : mem ja.1 ja.1 :=
        O.trans ja.1 (j ja.1) ja.1 ja.2 (hOrd ja.1 ja.2) ja.2 hlt' hjja
      exact O.irrefl ja.1 ja.2 hself

private theorem critPt_comp {M : Type} {mem : M → M → Prop} {O : OrdModel M mem}
    {κ : M} {j k : M → M}
    (hk : IsElemEmb mem k) (hcj : IsCritPt O j κ) (hck : IsCritPt O k κ) :
    IsCritPt O (fun x => k (j x)) κ := by
  rcases hcj with ⟨hOκ, hOrdJ, hFixJ, hMoveJ⟩
  rcases hck with ⟨_, hOrdK, hFixK, hMoveK⟩
  refine ⟨hOκ, ?_, ?_, ?_⟩
  · intro x hx
    exact hOrdK (j x) (hOrdJ x hx)
  · intro β hOβ hβκ
    dsimp only
    rw [hFixJ β hOβ hβκ, hFixK β hOβ hβκ]
  · have h1 : mem (k κ) (k (j κ)) := (elemEmb_mem hk κ (j κ)).2 hMoveJ
    exact O.trans κ (k κ) (k (j κ)) hOκ (hOrdK κ hOκ) (hOrdK (j κ) (hOrdJ κ hOκ)) hMoveK h1

private theorem iter_ord {M : Type} {mem : M → M → Prop} {O : OrdModel M mem}
    {j : M → M} (hOrd : ∀ x, O.Ord x → O.Ord (j x)) :
    ∀ (n : Nat) (x : M), O.Ord x → O.Ord (iter j n x)
  | 0, _, hx => hx
  | n + 1, x, hx => hOrd (iter j n x) (iter_ord hOrd n x hx)

private theorem iter_elemEmb {M : Type} {mem : M → M → Prop} {j : M → M}
    (hj : IsElemEmb mem j) :
    ∀ n : Nat, IsElemEmb mem (iter j n)
  | 0 => elemEmb_id mem
  | n + 1 => by
    have hfun : iter j (n + 1) = fun x => j (iter j n x) := rfl
    rw [hfun]
    exact elemEmb_comp (iter_elemEmb hj n) hj

private theorem iter_critPt {M : Type} {mem : M → M → Prop} {O : OrdModel M mem}
    {κ : M} {j : M → M} (hj : IsElemEmb mem j) (hcj : IsCritPt O j κ) :
    ∀ n : Nat, 0 < n → IsCritPt O (iter j n) κ
  | 0, h => nomatch h
  | 1, _ => hcj
  | n + 2, _ => by
    have hfun : iter j (n + 2) = fun x => j (iter j (n + 1) x) := rfl
    rw [hfun]
    exact critPt_comp hj (iter_critPt hj hcj (n + 1) (Nat.succ_pos n)) hcj

private theorem iter_step_lt {M : Type} {mem : M → M → Prop} {O : OrdModel M mem}
    {κ : M} {j : M → M} (hj : IsElemEmb mem j) (hcj : IsCritPt O j κ) :
    ∀ m : Nat, mem (iter j m κ) (iter j (m + 1) κ)
  | 0 => hcj.2.2.2
  | m + 1 => (elemEmb_mem hj (iter j m κ) (iter j (m + 1) κ)).2 (iter_step_lt hj hcj m)

private theorem iter_strict_mono {M : Type} {mem : M → M → Prop} {O : OrdModel M mem}
    {κ : M} {j : M → M} (hj : IsElemEmb mem j) (hcj : IsCritPt O j κ) :
    ∀ {m n : Nat}, m < n → mem (iter j m κ) (iter j n κ) := by
  intro m n hmn
  induction hmn with
  | refl => exact iter_step_lt hj hcj m
  | @step k hmk ih =>
    have hOκ := hcj.1
    have hOrd := hcj.2.1
    exact O.trans (iter j m κ) (iter j k κ) (iter j (k + 1) κ)
      (iter_ord hOrd m κ hOκ) (iter_ord hOrd k κ hOκ) (iter_ord hOrd (k + 1) κ hOκ)
      ih (iter_step_lt hj hcj k)

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ m, m < n ∧ P m
    · rcases hlt with ⟨m, hmn, hm⟩
      exact ih m hmn hm
    · refine ⟨n, hn, ?_⟩
      intro m hmn hm
      exact hlt ⟨m, hmn, hm⟩

end OMA.S_mo_375186.Proof

theorem OMA.solution : type_of% @OMA.S_mo_375186.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M mem O κ j k hj hk hcj hck
    refine ⟨Proof.elemEmb_comp hj hk, Proof.critPt_comp hk hcj hck, ?_, ?_⟩
    · exact (Proof.elemEmb_mem hk κ (j κ)).2 hcj.2.2.2
    · have hOjκ : O.Ord (j κ) := hcj.2.1 κ hcj.1
      exact Proof.ord_nondecreasing O hck.2.1 (Proof.elemEmb_mem hk) ⟨j κ, hOjκ⟩
  · intro M mem O κ j hj hcj
    refine ⟨?_, ?_⟩
    · intro n hn
      exact ⟨Proof.iter_elemEmb hj n, Proof.iter_critPt hj hcj n hn⟩
    · intro m n hmn
      exact Proof.iter_strict_mono hj hcj hmn
  · intro M mem O κ j hj hcj hcof
    have hmin : ∀ α : {a : M // O.Ord a},
        ∃ n : Nat, (0 < n ∧ mem α.1 (iter j n κ)) ∧
          ∀ m : Nat, m < n → ¬ (0 < m ∧ mem α.1 (iter j m κ)) := by
      intro α
      exact Proof.exists_min_nat (fun n => 0 < n ∧ mem α.1 (iter j n κ)) (hcof α.1 α.2)
    let idx : {a : M // O.Ord a} → Nat := fun α => Classical.choose (hmin α)
    let A : {a : M // O.Ord a} → (M → M) := fun α => iter j (idx α)
    have hspec : ∀ α, (0 < idx α ∧ mem α.1 (iter j (idx α) κ)) ∧
        ∀ m : Nat, m < idx α → ¬ (0 < m ∧ mem α.1 (iter j m κ)) :=
      fun α => Classical.choose_spec (hmin α)
    refine ⟨A, idx, ?_, ?_⟩
    · intro α
      have hα := hspec α
      refine ⟨hα.1.1, rfl, Proof.iter_elemEmb hj (idx α),
        Proof.iter_critPt hj hcj (idx α) hα.1.1, hα.1.2, ?_⟩
      intro m hm hlt hmem
      exact hα.2 m hlt ⟨hm, hmem⟩
    · intro α β hαβ
      have hα := hspec α
      have hβ := hspec β
      have hOκ := hcj.1
      have hOrd := hcj.2.1
      have hα_lt_βj : mem α.1 (iter j (idx β) κ) :=
        O.trans α.1 β.1 (iter j (idx β) κ) α.2 β.2 (Proof.iter_ord hOrd (idx β) κ hOκ) hαβ hβ.1.2
      have hle : idx α ≤ idx β := by
        cases Nat.lt_or_ge (idx β) (idx α) with
        | inl hgt =>
          exfalso
          exact hα.2 (idx β) hgt ⟨hβ.1.1, hα_lt_βj⟩
        | inr h => exact h
      cases Nat.eq_or_lt_of_le hle with
      | inl heq =>
        left
        simp only [A, heq]
      | inr hlt =>
        right
        exact Proof.iter_strict_mono hj hcj hlt
