import OMAStatements.S_mo_495314
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic

open OMA.S_mo_495314 Set Function
open scoped Classical

namespace OMA.P_mo_495314

theorem coding {J : Type} {a : J → Set ℕ} {T : Set J} (ha : AD a) :
    codeForcing a T := by
  constructor
  · intro s F hF
    refine ⟨⟨s, F.biUnion Code.side⟩, ?_, ?_⟩
    · intro j hj
      obtain ⟨p, hp, hj⟩ := Finset.mem_biUnion.mp hj
      exact (hF p hp).1 j hj
    · intro p hp
      have hs := (hF p hp).2
      exact ⟨hs ▸ Finset.Subset.rfl, fun j hj => Finset.mem_biUnion.mpr ⟨p, hp, hj⟩,
        fun _ _ _ hk _ => hs.symm ▸ hk⟩
  · intro p hp i n
    by_cases hi : i ∈ T
    · refine ⟨⟨p.stem, insert i p.side⟩, ?_, ⟨Finset.Subset.rfl, ?_, fun _ _ _ h _ => h⟩, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hp j hj
      · exact Finset.subset_insert _ _
      · simp [req, hi]
    · let S := ⋃ j ∈ (p.side : Set J), a i ∩ a j
      have hf : S.Finite := p.side.finite_toSet.biUnion fun j hj =>
        ha.2 i j (fun e => hi (e ▸ hp j hj))
      have hinf := (ha.1 i).diff hf
      obtain ⟨k, hk, hnk⟩ := hinf.exists_gt n
      refine ⟨⟨insert k p.stem, p.side⟩, hp, ⟨Finset.subset_insert _ _, Finset.Subset.rfl, ?_⟩, ?_⟩
      · intro j hj l hl hla
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact (hk.2 (mem_iUnion₂.mpr ⟨j, hj, hk.1, hla⟩)).elim
        · exact hl
      · simpa only [req, if_neg hi] using (show ∃ l ∈ insert k p.stem, l ∈ a i ∧ n < l from
          ⟨k, Finset.mem_insert_self _ _, hk.1, hnk⟩)

theorem recover {J : Type} {a : J → Set ℕ} {T : Set J} {G : Set (Code J)}
    (h : meets a T G) (i : J) : i ∈ T ↔ (bitsOf G ∩ a i).Finite := by
  constructor
  · intro hi
    obtain ⟨p, hp, hr⟩ := h.2.2 i 0
    have hs : i ∈ p.side := by simpa [req, hi] using hr
    refine p.stem.finite_toSet.subset ?_
    rintro k ⟨⟨q, hq, hk⟩, ha⟩
    obtain ⟨t, _, htp, htq⟩ := h.2.1 p hp q hq
    exact htp.2.2 i hs k (htq.1 hk) ha
  · intro hf
    by_contra hi
    obtain ⟨n, hn⟩ := hf.bddAbove
    obtain ⟨p, hp, hr⟩ := h.2.2 i n
    simp only [req, if_neg hi] at hr
    obtain ⟨k, hk, ha, hnk⟩ := hr
    exact (not_lt_of_ge (hn (show k ∈ bitsOf G ∩ a i from ⟨⟨p, hp, hk⟩, ha⟩))) hnk

def completion (p : Square) : Matrix := fun i j =>
  if hi : i < p.1 then if hj : j < p.1 then p.2 ⟨i, hi⟩ ⟨j, hj⟩ else false else false

theorem matches_completion (p : Square) : matchesSq p (completion p) := by
  intro i j
  simp [completion, i.isLt, j.isLt]

theorem tag_tail (i j : ℕ) (b : Bool) (r : Bits) : tag i b r (j + (i+2)) = r j := by
  simp [tag, show ¬ j + (i+2) < i by omega, show j + (i+2) ≠ i by omega,
    show j + (i+2) ≠ i+1 by omega]

theorem liftDense {n : ℕ} {b : Fin n → Bool} {D : Set (Fin n → Bits)}
    (h : finiteDense D) : fullDense (pull b D) := by
  intro p
  let u : Fin n → Bits := fun i => tag i.val (b i) (completion p i.val)
  obtain ⟨v, m, hkm, hv, hm⟩ := h u (p.1 + n + 2)
  let q : Square := ⟨m, fun i j =>
    if hi : i.val < n then v ⟨i.val, hi⟩ (j.val + (i.val+2))
    else completion p i.val j.val⟩
  refine ⟨q, ?_, ?_⟩
  · intro c hc i j
    have e := hc ⟨i.val, show i.val < m by omega⟩ ⟨j.val, show j.val < m by omega⟩
    change c i.val j.val = _ at e
    rw [e, ← matches_completion p i j]
    change (if hi : i.val < n then v ⟨i.val, hi⟩ (j.val + (i.val+2))
      else completion p i.val j.val) = _
    split
    · rw [hv _ _ (by omega)]
      exact tag_tail _ _ _ _
    · rfl
  · intro c hc
    apply hm
    intro i j hj
    change tag i.val (b i) (c i.val) j = v i j
    by_cases hhead : j < i.val + 2
    · rw [hv _ _ (by omega)]
      change tag i.val (b i) (c i.val) j = tag i.val (b i) (completion p i.val) j
      unfold tag
      split_ifs <;> first | rfl | omega
    · have hj' : j - (i.val+2) < m := by omega
      have e := hc ⟨i.val, show i.val < m by omega⟩ ⟨j - (i.val+2), hj'⟩
      simp only [matchesSq, q] at e
      have hsum : j - (i.val+2) + (i.val+2) = j := by omega
      simpa [tag, show ¬ j < i.val by omega, show j ≠ i.val by omega,
        show j ≠ i.val+1 by omega, i.isLt, hsum] using e

theorem row_index {i j : ℕ} {b d : Bool} {r s : Bits}
    (e : tag i b r = tag j d s) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · simpa [tag, h, Nat.lt_irrefl] using congrFun e i
  · exact h
  · simpa [tag, h, Nat.lt_irrefl] using congrFun e j

theorem diagonal {I : Type} {p : Square} {R : I → ℕ → Set Matrix}
    (h : Covers p R) : ∃ f, ∀ q, below q p → ¬ Factors q R f := by
  let Q := {q : Square // below q p}
  letI : Nonempty Q := ⟨⟨p, fun _ h => h⟩⟩
  obtain ⟨enum, he⟩ := exists_surjective_nat Q
  choose t ht a ha using fun i : ℕ => h (enum i).val (enum i).property i
  let f := fun i => (t i).1
  refine ⟨f, fun q hq ⟨S, hS⟩ => ?_⟩
  obtain ⟨i, hi⟩ := he ⟨q, hq⟩
  have hsub : below (t i) q := by simpa [hi] using ht i
  let z := fun b : Bool => fun r j =>
    if r = i ∧ j = f i then b else completion (t i) r j
  have hz (b) : matchesSq (t i) (z b) := by
    intro r j
    have hj := j.isLt
    simpa [z, f, show j.val ≠ (t i).1 by omega] using matches_completion (t i) r j
  have ez : erase f (z true) = erase f (z false) := by
    funext r j
    by_cases hj : j = f r
    · simp [erase, hj]
    · have hne : ¬ (r = i ∧ j = f i) := by rintro ⟨rfl, e⟩; exact hj e
      simp [erase, z, hj, hne]
  have hp₁ : z true ∈ R (a i) (f i) := (ha i _ (hz true) _).mpr (by simp [z])
  have hp₀ := (hS _ (hsub _ (hz false)) (a i) (f i)).mpr
    (ez ▸ (hS _ (hsub _ (hz true)) (a i) (f i)).mp hp₁)
  simpa [z] using (ha i _ (hz false) _).mp hp₀

end OMA.P_mo_495314

open OMA.P_mo_495314

theorem OMA.solution : type_of% @OMA.S_mo_495314.main := by
  refine ⟨fun _ _ _ => coding, ?_, fun _ _ _ => liftDense, ?_, ?_, ?_, fun _ _ _ => diagonal⟩
  · intro K I E a b G hE h n y
    simp only [← recover h]
    exact ⟨fun e => e ▸ fun _ => Iff.rfl,
      fun H => hE (Set.ext fun i => H i)⟩
  · intro x y c d h
    have e (i : ℕ) : rows x c i = rows y d i := by
      have hmem : rows x c i ∈ range (rows y d) := h ▸ mem_range_self i
      obtain ⟨j, hj⟩ := hmem
      rw [row_index hj] at hj
      exact hj.symm
    refine ⟨Set.ext fun i => ?_, funext fun i => funext fun j => ?_⟩
    · have hi := congrFun (e i) (i+1)
      simpa [rows, tag, show ¬ i+1 < i by omega, show i+1 ≠ i by omega, decide_eq_decide] using hi
    · simpa only [rows, tag_tail] using congrFun (e i) (j + (i+2))
  · intro P K _ _ hb R q hc hq
    obtain ⟨A, hA, hM⟩ := hq
    letI : Countable A := hA.to_subtype
    let B : Set K := ⋃ a : A, ⋃ n, {x | R a.val n x}
    have hB : B.Countable := countable_iUnion fun a => countable_iUnion fun n =>
      Set.Subsingleton.countable fun x hx y hy => hc a.val a.val n x y hx hy ⟨a.val, le_rfl, le_rfl⟩
    obtain ⟨u, hu⟩ := hb B hB
    refine ⟨u, ?_⟩
    intro r hr n x hx
    obtain ⟨a, ha, hcompat, y, hy⟩ := hM n r hr
    have e := hc a r n y x hy hx hcompat
    exact e ▸ hu (show y ∈ B from mem_iUnion.mpr ⟨⟨a, ha⟩, mem_iUnion.mpr ⟨n, hy⟩⟩)
  · intro h c i
    refine ⟨c i (h i), funext fun j => ?_⟩
    by_cases hj : j = h i
    · simp [restore, hj]
    · simp [restore, erase, hj]
