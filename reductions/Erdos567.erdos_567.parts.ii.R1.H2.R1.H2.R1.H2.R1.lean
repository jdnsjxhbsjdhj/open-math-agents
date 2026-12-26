import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1

-- Credit: @kumagi

/-! Refine the fixed high-degree vertex set to an actual induced minimum-degree core.
The separate host lemma must work inside the supplied arbitrary half-set, not a
chosen half-set. The core-to-original extension uses successive low-degree
deletions and the registered parent greedy-extension idea. Cube ceiling and
edge counting are adapted from the merged sibling H1 (blob d2739b7babce5f7969fb8c42ad7cc1dbba3ce8ec). -/

open Finset
open scoped Classical BigOperators
namespace E567Draft

-- Adapt the prior registered cube ceiling (proof of sibling H1), with
-- an explicit d ≤ m as used in the uniform room estimate.
theorem cubeCeil (m : ℕ) (hm : 0  <  m) :
    ∃ d : ℕ, m  ≤  d^3  ∧  d^3  ≤  8*m  ∧  d ≤ m := by
  have ex : ∃ d : ℕ, m  ≤  d^3 := ⟨m, Nat.le_self_pow (by decide) _⟩
  let d := Nat.find ex
  have hd : m  ≤  d^3 := Nat.find_spec ex
  have hdm : d ≤ m := Nat.find_min' ex (Nat.le_self_pow (by decide) _)
  refine ⟨d,hd,?_,hdm⟩
  have hpos : 0 < d := by by_contra! h; simp [show d=0 by omega] at hd; omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have ha' : a^3  <  m := lt_of_not_ge (Nat.find_min ex (show a  <  d by omega))
  by_cases haz:a=0
  · subst a; simp at ha; rw [ha]; omega
  · calc
      d^3  ≤  (2*a)^3 := Nat.pow_le_pow_left (by omega) _
      _  ≤  8*m := by rw [mul_pow]; omega

end E567Draft


open Finset
open scoped BigOperators Classical
namespace E567Draft

/-- Extend an embedding from any surviving d-core by undoing low-degree deletions.
Only images inside L are used; vertices of L have red degree at most R in the full host. -/
theorem peelExtendOn {n M d R : ℕ} (H : SimpleGraph (Fin n))
    (C : SimpleGraph (Fin M)) (L : Finset (Fin M))
    (hsize : n + d*R < L.card)
    (hdeg : ∀ w ∈ L, (univ.filter (C.Adj w)).card ≤ R)
    (A : Finset (Fin n))
    (hcore : ∀ S : Finset (Fin n), S⊆A →
      (∀ v ∈ S, d ≤ (S.filter (H.Adj v)).card) →
      ∃ f : Fin n → Fin M, Set.InjOn f (S : Set (Fin n)) ∧
        (∀ x ∈ S, f x ∈ L) ∧
        (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → ¬ C.Adj (f x) (f y)))
    (S : Finset (Fin n)) (hSA:S⊆A) :
    ∃ f : Fin n → Fin M, Set.InjOn f (S : Set (Fin n)) ∧
      (∀ x ∈ S, f x ∈ L) ∧
      (∀ x ∈ S, ∀ y ∈ S, H.Adj x y → ¬ C.Adj (f x) (f y)) := by
  classical
  revert hSA
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hSA
    by_cases hh : ∀ v ∈ S, d ≤ (S.filter (H.Adj v)).card
    · exact hcore S hSA hh
    push_neg at hh
    obtain ⟨v, hv, hvd⟩ := hh
    let T := S.erase v
    have hT : T ⊂ S := erase_ssubset hv
    obtain ⟨f,hfi,hfL,hfC⟩ := ih T hT ((erase_subset _ _).trans hSA)
    let bad := T.image f ∪ ((T.filter (H.Adj v)).biUnion fun x => univ.filter (C.Adj (f x)))
    have hi : (T.image f).card ≤ n := card_image_le.trans (by simpa using card_le_univ T)
    have ht : (T.filter (H.Adj v)).card ≤ d := by
      refine (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans ?_
      exact hvd.le
    have hb : bad.card ≤ n+d*R := by
      refine (card_union_le _ _).trans (Nat.add_le_add hi ?_)
      refine card_biUnion_le.trans ?_
      calc
        (∑ x ∈ T.filter (H.Adj v), (univ.filter (C.Adj (f x))).card) ≤
            ∑ _x ∈ T.filter (H.Adj v), R := by
          exact sum_le_sum fun x hx => hdeg _ (hfL x (mem_filter.mp hx).1)
        _ = (T.filter (H.Adj v)).card*R := by simp
        _ ≤ d*R := Nat.mul_le_mul_right _ ht
    obtain ⟨w,hwL,hw⟩ := exists_mem_notMem_of_card_lt_card (hb.trans_lt hsize)
    have hwf : ∀ x ∈ T, w ≠ f x := by
      intro x hx he
      apply hw
      exact mem_union_left _ (mem_image.mpr ⟨x,hx,he.symm⟩)
    have hwa : ∀ x ∈ T, H.Adj v x → ¬ C.Adj w (f x) := by
      intro x hx ha hc
      apply hw
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,ha⟩,mem_filter.mpr ⟨mem_univ _,hc.symm⟩⟩)
    let g := Function.update f v w
    have hg0 : g v = w := by simp [g]
    have hg1 : ∀ x, x ≠ v → g x = f x := by intro x hx; simp [g,hx]
    have hm : ∀ x ∈ S, x ≠ v → x ∈ T := fun x hx h => mem_erase.mpr ⟨h,hx⟩
    refine ⟨g,?_,?_,?_⟩
    · intro x hx y hy he
      by_cases h1 : x=v
      · subst x
        by_contra h2
        have : y ≠ v := Ne.symm h2
        rw [hg0,hg1 y this] at he
        exact (hwf y (hm y hy this)) he
      · by_cases h2 : y=v
        · subst y
          rw [hg1 x h1,hg0] at he
          exact False.elim ((hwf x (hm x hx h1)) he.symm)
        · rw [hg1 x h1,hg1 y h2] at he
          exact hfi (hm x hx h1) (hm y hy h2) he
    · intro x hx
      by_cases h : x=v
      · subst x; simpa only [hg0] using hwL
      · rw [hg1 x h]; exact hfL x (hm x hx h)
    · intro x hx y hy ha hc
      by_cases h1 : x=v
      · subst x
        have h2 : y ≠ v := ha.ne'
        rw [hg0,hg1 y h2] at hc
        exact hwa y (hm y hy h2) ha hc
      · by_cases h2 : y=v
        · subst y
          rw [hg1 x h1,hg0] at hc
          exact hwa x (hm x hx h1) ha.symm hc.symm
        · rw [hg1 x h1,hg1 y h2] at hc
          exact hfC x (hm x hx h1) y (hm y hy h2) ha hc

end E567Draft

open Finset E567Draft
open scoped Classical
namespace OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1_H2_R1

-- A finite host lemma: the supplied S is arbitrary, not chosen by the pruning.
def H1 : Prop :=
  ∀ (N n m d : ℕ), 0 < m → n ≤ 2*m → 8192*m ≤ N →
    m ≤ d^3 → d^3 ≤ 8*m → d ≤ m →
    ∀ (C : SimpleGraph (Fin N)),
    (¬ ∃ a b : Fin 3 → Fin N, Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) →
    ∀ (S : Finset (Fin N)), N ≤ 2*S.card →
    ∃ R : ℕ, ∃ L : Finset (Fin N), L⊆S ∧ 3*N≤8*L.card ∧
      n+d*R<L.card ∧ ∀ x∈L, (univ.filter (C.Adj x)).card ≤ R

-- Exact residual: only nonempty induced minimum-degree cores inside the
-- already selected high-degree set A must be embedded, into a large L⊆S.
def H2 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, max k 8192 ≤ c ∧ ∀ (n : ℕ), 6 < n → ∀ (H : SimpleGraph (Fin n)),
      (∀ v : Fin n, ∃ w : Fin n, H.Adj v w) →
      let m := (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
      ∀ (N : ℕ), N = c * m → ∀ (C : SimpleGraph (Fin N)),
      ¬ (∃ a b : Fin 3 → Fin N, Function.Injective a ∧ Function.Injective b ∧
        (∀ i j, a i ≠ b j) ∧ ∀ i j, C.Adj (a i) (b j)) →
      ∀ d : ℕ, m ≤ d^3 → ∀ S : Finset (Fin N), N ≤ 2 * S.card →
      let A := univ.filter (fun v => d < (univ.filter (H.Adj v)).card)
      ∀ d₀ : ℕ, m ≤ d₀^3 → d₀^3 ≤ 8*m → d₀ ≤ m →
      ∀ L : Finset (Fin N), L⊆S → 3*N ≤ 8*L.card →
      ∀ B : Finset (Fin n), B⊆A → B.Nonempty →
      (∀ v∈B, d₀ ≤ (B.filter (H.Adj v)).card) →
      ∃ f : Fin n → Fin N, (∀ v ∈ B, f v ∈ L) ∧
        (∀ u ∈ B, ∀ v ∈ B, f u = f v → u = v) ∧
        ∀ u ∈ B, ∀ v ∈ B, H.Adj u v → ¬ C.Adj (f u) (f v)

-- This simple covering argument is adapted from the merged sibling H1 proof
-- (blob d2739b7babce5f7969fb8c42ad7cc1dbba3ce8ec).
theorem noIsolatesEdgeBound {n : ℕ} (H : SimpleGraph (Fin n))
    (hi : ∀ v : Fin n, ∃ w : Fin n, H.Adj v w) :
    n ≤ 2*(univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
  classical
  let E := univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  have sub : univ ⊆ E.image Prod.fst ∪ E.image Prod.snd := by
    intro v _
    obtain ⟨w, hw⟩ := hi v
    rcases hw.ne.lt_or_gt with l | l
    · exact mem_union_left _ (mem_image.mpr ⟨(v,w), mem_filter.mpr ⟨mem_univ _, l, hw⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(w,v), mem_filter.mpr ⟨mem_univ _, l, hw.symm⟩, rfl⟩)
  simpa [two_mul,E] using (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

theorem main : H1 → H2 → OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨c,hc,hcore⟩ := h2 k
  refine ⟨c,(le_max_left _ _).trans hc,?_⟩
  intro n hn H hIso m N hN C hNo d hd S hS A
  have hn2 : n ≤ 2*m := noIsolatesEdgeBound H hIso
  have hm : 0 < m := by omega
  have hbig : 8192*m ≤ N := by rw [hN]; exact Nat.mul_le_mul_right _ ((le_max_right _ _).trans hc)
  obtain ⟨d₀,hd₀,hd8,hdm⟩ := cubeCeil m hm
  obtain ⟨R,L,hLS,hL,hroom,hdeg⟩ := h1 N n m d₀ hm hn2 hbig hd₀ hd8 hdm C hNo S hS
  have hB : ∀ B : Finset (Fin n), B⊆A →
      (∀ v∈B, d₀ ≤ (B.filter (H.Adj v)).card) →
      ∃ f : Fin n → Fin N, Set.InjOn f (B : Set (Fin n)) ∧
        (∀ x ∈ B, f x ∈ L) ∧
        (∀ x ∈ B, ∀ y ∈ B, H.Adj x y → ¬ C.Adj (f x) (f y)) := by
    intro B hBA hmind
    by_cases hne : B.Nonempty
    · obtain ⟨f,hf,hi,hblue⟩ := hcore n hn H hIso N hN C hNo d hd S hS d₀ hd₀ hd8 hdm L hLS hL B hBA hne hmind
      exact ⟨f,fun _ hu _ hv h => hi _ hu _ hv h,hf,hblue⟩
    · have he : B=∅ := not_nonempty_iff_eq_empty.mp hne
      subst B
      obtain ⟨x,hx⟩ := card_pos.mp (show 0<L.card by omega)
      exact ⟨fun _ => x,by simp,by simp,by simp⟩
  obtain ⟨f,hi,hinto,hblue⟩ := peelExtendOn H C L hroom hdeg A hB A subset_rfl
  exact ⟨f,fun _ hv=>hLS (hinto _ hv),fun _ hu _ hv h=>hi hu hv h,hblue⟩

end OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1_H2_R1_H2_R1
