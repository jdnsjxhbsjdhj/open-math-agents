import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

private theorem extend_labels {A B : Type} [Finite B] (f : A ↪ B)
    {m n : ℕ} (h : m ≤ n) (hn : Nat.card B = n) (e : Fin m ≃ A) :
    ∃ E : Fin n ≃ B, ∀ i, E (Fin.castLE h i) = f (e i) := by
  classical
  let R := Set.range f
  let C := {b : B // b ∉ R}
  let head : Fin m ≃ R := e.trans (Equiv.ofInjective f f.injective)
  let union : R ⊕ C ≃ B := Equiv.sumCompl (· ∈ R)
  have hcard : m + Nat.card C = n := by
    have hsum := Nat.card_congr union
    rwa [Nat.card_sum, ← Nat.card_congr head, Nat.card_fin, hn] at hsum
  let tail : Fin (Nat.card C) ≃ C := (Finite.equivFinOfCardEq rfl).symm
  let pack : Fin m ⊕ Fin (Nat.card C) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hcard)
  let result : Fin n ≃ B := pack.symm.trans ((Equiv.sumCongr head tail).trans union)
  refine ⟨result, fun i => ?_⟩
  have hi : Fin.castLE h i = pack (Sum.inl i) := Fin.ext rfl
  rw [hi]
  change union (Equiv.sumCongr head tail (pack.symm (pack (Sum.inl i)))) = _
  rw [pack.symm_apply_apply]
  rfl

private theorem chain_labels {G : Type} [Group G] [Finite G] (b : ℕ → ℕ)
    (hb : Monotone b) (N : ℕ) (K : Fin (N + 1) → Subgroup G) (hmono : Monotone K)
    (hcard : ∀ i, Nat.card (K i) = b i) :
    ∃ e : (i : Fin (N + 1)) → Fin (b i) ≃ K i,
      ∀ (i j : Fin (N + 1)) (h : i ≤ j) (x : Fin (b i)),
        (e j (Fin.castLE (hb h) x)).val = (e i x).val := by
  induction N with
  | zero =>
    refine ⟨fun i => (Finite.equivFinOfCardEq (hcard i)).symm, ?_⟩
    intro i j h x
    obtain rfl : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    rfl
  | succ N ih =>
    let K' (i : Fin (N + 1)) := K i.castSucc
    have hmono' : Monotone K' := fun i j h => hmono (show i.castSucc ≤ j.castSucc from h)
    obtain ⟨e, he⟩ := ih K' hmono' (fun i => hcard i.castSucc)
    let p := Fin.last N
    let q := Fin.last (N + 1)
    have hpq : p.castSucc ≤ q := Fin.le_last _
    let inc : K' p ↪ K q :=
      ⟨Subgroup.inclusion (hmono hpq), Subgroup.inclusion_injective (hmono hpq)⟩
    obtain ⟨E, hE⟩ := extend_labels inc (hb hpq) (hcard q) (e p)
    let e' : (i : Fin (N + 2)) → Fin (b i) ≃ K i := Fin.lastCases E e
    have old (i : Fin (N + 1)) : e' i.castSucc = e i := Fin.lastCases_castSucc i
    have last : e' q = E := Fin.lastCases_last
    refine ⟨e', ?_⟩
    intro i j hij x
    revert hij x
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro h x
        rfl
      · intro h x
        have hip : i ≤ p := Fin.le_last _
        have hx : Fin.castLE (hb h) x =
            Fin.castLE (hb hpq) (Fin.castLE (hb hip) x) := Fin.ext rfl
        change (e' q _).val = (e' i.castSucc x).val
        rw [last, old, hx, hE]
        exact he i p hip x
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · intro h _
        exfalso
        have := j.isLt
        change N + 1 ≤ j.val at h
        omega
      · intro h x
        rw [old, old]
        exact he i j (show i ≤ j from h) x

end OMA.P_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

open OMA.P_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro N b hb G _ _ K hmono hcard
  obtain ⟨e, he⟩ := chain_labels b hb N K hmono hcard
  refine ⟨fun i => (Equiv.sumEmpty (Fin (b i)) Empty).trans (e i), ?_⟩
  intro i j h x
  cases x with
  | inl x => exact he i j h x
  | inr x => exact x.elim

