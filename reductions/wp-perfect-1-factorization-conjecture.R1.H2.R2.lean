import OMAReductions.R_wp_perfect_1_factorization_conjecture_R1
import Mathlib.Data.Finset.Pi

/-!
# Cancellation and two prime families for the rooted formula

Process cut events in any chosen total order. Cancel a pair of terms
whenever adding the next event leaves the current vertex partitions
and the status of the distinguished pairs unchanged. Future cuts
preserve the equality. Every retained event therefore pays for at
least one increase of the total number of classes. In a nonzero term
each residual class contains at least two vertices.

For N = 2n+2 vertices, construct rooted matchings for N-1 prime
and for N/2 an odd prime. These are classical existence results.
See https://users.monash.edu.au/~iwanless/papers/P1FfamiliesJCTA.pdf
The proof uses closure under reflections and translations on prime
cycles. It leaves the bounded sum only for simultaneous composites.

This uses @Pixelstorm44's rooted formula, the parity observation
formalized by @jjbaloo2023, and the idea of ordered cancellation of
redundant incidences from @ihor-sokoliuk (desk note 3102401).
-/

-- Credit: @GTXFerrari
namespace OMA.R_wp_perfect_1_factorization_conjecture_R1_H2_R2
open Finset
open scoped Classical

open SimpleGraph

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23e47b0f4b4235d357a582a776af502cbcd2053f/proofs/wp-perfect-1-factorization-conjecture.R1.H1.lean
-- Credit: @LiJiaHua1024. The helper definitions and lemmas are local here.
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 4000 in
lemma count_matchings : OMA.R_wp_perfect_1_factorization_conjecture_R1.H1 := by
  classical
  let IsFPFInvOn {V : Type} (U : Finset V) (f : V → V) : Prop :=
    (∀ x ∈ U, f x ∈ U ∧ f x ≠ x ∧ f (f x) = x) ∧ (∀ x, x ∉ U → f x = x)

  let fpfFinset {V : Type} [Fintype V] [DecidableEq V] (U : Finset V) :
      Finset (V → V) :=
    open Classical in Finset.univ.filter (IsFPFInvOn U)

  have mem_fpfFinset {V : Type} [Fintype V] [DecidableEq V] {U : Finset V} {f : V → V} :
      f ∈ fpfFinset U ↔ IsFPFInvOn U f := by
    classical
    simp [fpfFinset]

  let swapExtend {V : Type} [DecidableEq V] (a b : V) (g : V → V) (x : V) : V :=
    if x = a then b else if x = b then a else g x

  have swapExtend_mem_fpfFinset {V : Type} [Fintype V] [DecidableEq V]
      {U : Finset V} {a b : V} (ha : a ∈ U) (hb : b ∈ U.erase a)
      {g : V → V} (hg : g ∈ fpfFinset ((U.erase a).erase b)) :
      swapExtend a b g ∈ fpfFinset U := by
    rw [mem_fpfFinset] at hg ⊢
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbU : b ∈ U := (Finset.mem_erase.mp hb).2
    constructor
    · intro x hx
      by_cases hxa : x = a
      · subst hxa
        simp [swapExtend, hbU, hba]
      · by_cases hxb : x = b
        · subst hxb
          simp [swapExtend, ha, hba, hba.symm]
        · have hxrem : x ∈ (U.erase a).erase b :=
            Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
          obtain ⟨hmem, hne, hinv⟩ := hg.1 x hxrem
          have hgy_ne_b : g x ≠ b := (Finset.mem_erase.mp hmem).1
          have hgy_ne_a : g x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
          have hgy_U : g x ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
          simp [swapExtend, hxa, hxb, hgy_ne_a, hgy_ne_b, hgy_U, hne, hinv]
    · intro x hxU
      have hxa : x ≠ a := fun h => hxU (h ▸ ha)
      have hxb : x ≠ b := fun h => hxU (h ▸ hbU)
      have hxrem : x ∉ (U.erase a).erase b := fun h =>
        hxU (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
      simp [swapExtend, hxa, hxb, hg.2 x hxrem]

  have swapExtend_injOn {V : Type} [Fintype V] [DecidableEq V]
      (U : Finset V) (a b : V) :
      Set.InjOn (swapExtend a b) (fpfFinset ((U.erase a).erase b) : Set (V → V)) := by
    intro g₁ hg₁ g₂ hg₂ heq
    rw [Finset.mem_coe, mem_fpfFinset] at hg₁ hg₂
    funext x
    by_cases hxa : x = a
    · subst hxa
      have hn : x ∉ (U.erase x).erase b := by simp
      rw [hg₁.2 x hn, hg₂.2 x hn]
    · by_cases hxb : x = b
      · subst hxb
        have hn : x ∉ (U.erase a).erase x := by simp
        rw [hg₁.2 x hn, hg₂.2 x hn]
      · have h := congrFun heq x
        simpa [swapExtend, hxa, hxb] using h

  have card_fpfFinset {V : Type} [Fintype V] [DecidableEq V] (U : Finset V) :
      (fpfFinset U).card = if Even U.card then (U.card - 1).doubleFactorial else 0 := by
    generalize hk : U.card = k
    induction k using Nat.strong_induction_on generalizing U with
    | _ k ih =>
      rcases k with _ | _ | n
      · have hU : U = ∅ := Finset.card_eq_zero.mp hk
        subst hU
        have heq : fpfFinset (∅ : Finset V) = {id} := by
          ext f
          simp [mem_fpfFinset, IsFPFInvOn, funext_iff]
        rw [heq]
        simp
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hk
        have heq : fpfFinset ({a} : Finset V) = ∅ := by
          ext f
          simp only [mem_fpfFinset, Finset.notMem_empty, iff_false]
          intro hf
          obtain ⟨hmem, hne, -⟩ := hf.1 a (Finset.mem_singleton_self a)
          exact hne (Finset.mem_singleton.mp hmem)
        rw [heq]
        simp
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        let U' := U.erase a
        have hU'card : U'.card = n + 1 := by
          dsimp [U']
          rw [Finset.card_erase_of_mem ha, hk]
          rfl
        have hpart : fpfFinset U =
            U'.biUnion (fun b => (fpfFinset (U'.erase b)).image (swapExtend a b)) := by
          ext f
          simp only [Finset.mem_biUnion, Finset.mem_image]
          constructor
          · intro hf
            rw [mem_fpfFinset] at hf
            obtain ⟨hfa_U, hfa_ne, hffa⟩ := hf.1 a ha
            have hb : f a ∈ U' := Finset.mem_erase.mpr ⟨hfa_ne, hfa_U⟩
            let g : V → V := fun x => if x = a ∨ x = f a then x else f x
            refine ⟨f a, hb, g, ?_, ?_⟩
            · rw [mem_fpfFinset]
              constructor
              · intro x hx
                have hx_ne_fa : x ≠ f a := (Finset.mem_erase.mp hx).1
                have hx_ne_a : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                have hxU : x ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
                obtain ⟨hfxU, hfx_ne, hffx⟩ := hf.1 x hxU
                have hfx_ne_a : f x ≠ a := by
                  intro h
                  have := congrArg f h
                  rw [hffx] at this
                  exact hx_ne_fa this
                have hfx_ne_fa : f x ≠ f a := by
                  intro h
                  have := congrArg f h
                  rw [hffx, hffa] at this
                  exact hx_ne_a this
                have hgx : g x = f x := by simp [g, hx_ne_a, hx_ne_fa]
                have hgfx : g (f x) = f (f x) := by simp [g, hfx_ne_a, hfx_ne_fa]
                refine ⟨?_, ?_, ?_⟩
                · rw [hgx]
                  exact Finset.mem_erase.mpr ⟨hfx_ne_fa, Finset.mem_erase.mpr ⟨hfx_ne_a, hfxU⟩⟩
                · rw [hgx]; exact hfx_ne
                · rw [hgx, hgfx, hffx]
              · intro x hx
                by_cases hcond : x = a ∨ x = f a
                · simp [g, hcond]
                · push Not at hcond
                  have hxnotU : x ∉ U := fun hxU =>
                    hx (Finset.mem_erase.mpr ⟨hcond.2, Finset.mem_erase.mpr ⟨hcond.1, hxU⟩⟩)
                  simp [g, hcond.1, hcond.2, hf.2 x hxnotU]
            · funext x
              by_cases hxa : x = a
              · subst hxa; simp [swapExtend]
              · by_cases hxb : x = f a
                · subst hxb; simp [swapExtend, hfa_ne, hffa]
                · simp [swapExtend, g, hxa, hxb]
          · rintro ⟨b, hb, g, hg, rfl⟩
            exact swapExtend_mem_fpfFinset ha hb hg
        have hdisj : (U' : Set V).PairwiseDisjoint
            (fun b => (fpfFinset (U'.erase b)).image (swapExtend a b)) := by
          intro b₁ _ b₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro f hf₁ hf₂
          obtain ⟨g₁, -, rfl⟩ := Finset.mem_image.mp hf₁
          obtain ⟨g₂, -, heq⟩ := Finset.mem_image.mp hf₂
          have := congrFun heq a
          simp only [swapExtend, ↓reduceIte] at this
          exact hne this.symm
        rw [hpart, Finset.card_biUnion hdisj]
        have hterm : ∀ b ∈ U',
            ((fpfFinset (U'.erase b)).image (swapExtend a b)).card =
              if Even n then (n - 1).doubleFactorial else 0 := by
          intro b hb
          rw [Finset.card_image_of_injOn (swapExtend_injOn U a b)]
          have hc : (U'.erase b).card = n := by
            rw [Finset.card_erase_of_mem hb, hU'card]
            rfl
          exact ih n (by omega) (U'.erase b) hc
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hU'card, smul_eq_mul]
        have heven_iff : Even (n + 2) ↔ Even n := by
          rw [Nat.even_add]
          simp
        by_cases hn : Even n
        · rw [if_pos hn, if_pos (heven_iff.mpr hn)]
          change (n + 1) * (n - 1).doubleFactorial = (n + 1).doubleFactorial
          exact (Nat.doubleFactorial_add_one n).symm
        · rw [if_neg hn, if_neg (mt heven_iff.mp hn), mul_zero]

  have card_sig_fpfFinset {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α]
      (rem : Finset V) (sig : V → α) :
      ((fpfFinset rem).filter (fun g => ∀ x ∈ rem, sig (g x) = sig x)).card =
        ∏ s ∈ rem.image sig, (fpfFinset (rem.filter (fun v => sig v = s))).card := by
    rw [← Finset.card_pi]
    refine Finset.card_bij
      (fun g _ s _ => fun x => if sig x = s then g x else x)
      ?_ ?_ ?_
    · intro g hg
      obtain ⟨hg_fpf, hgsig⟩ := Finset.mem_filter.mp hg
      rw [mem_fpfFinset] at hg_fpf
      rw [Finset.mem_pi]
      intro s _
      rw [mem_fpfFinset]
      constructor
      · intro x hx
        obtain ⟨hx_rem, hxs⟩ := Finset.mem_filter.mp hx
        obtain ⟨hgx_rem, hgx_ne, hggx⟩ := hg_fpf.1 x hx_rem
        have hgxs : sig (g x) = s := (hgsig x hx_rem).trans hxs
        refine ⟨?_, ?_, ?_⟩
        · simp [hxs, hgx_rem, hgxs]
        · simp [hxs, hgx_ne]
        · simp [hxs, hgxs, hggx]
      · intro x hx
        by_cases hxs : sig x = s
        · have hx_not_rem : x ∉ rem := fun h => hx (Finset.mem_filter.mpr ⟨h, hxs⟩)
          simp [hxs, hg_fpf.2 x hx_not_rem]
        · simp [hxs]
    · intro g₁ hg₁ g₂ hg₂ heq
      obtain ⟨hg₁_fpf, -⟩ := Finset.mem_filter.mp hg₁
      obtain ⟨hg₂_fpf, -⟩ := Finset.mem_filter.mp hg₂
      rw [mem_fpfFinset] at hg₁_fpf hg₂_fpf
      funext x
      by_cases hx : x ∈ rem
      · have hs : sig x ∈ rem.image sig := Finset.mem_image_of_mem sig hx
        have h := congrFun (congrFun (congrFun heq (sig x)) hs) x
        simpa using h
      · rw [hg₁_fpf.2 x hx, hg₂_fpf.2 x hx]
    · intro h hh
      rw [Finset.mem_pi] at hh
      let g : V → V := fun x =>
        if hx : x ∈ rem then h (sig x) (Finset.mem_image_of_mem sig hx) x else x
      refine ⟨g, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [mem_fpfFinset]
          constructor
          · intro x hx
            have hs : sig x ∈ rem.image sig := Finset.mem_image_of_mem sig hx
            have h_fpf := mem_fpfFinset.mp (hh (sig x) hs)
            have hxf : x ∈ rem.filter (fun v => sig v = sig x) :=
              Finset.mem_filter.mpr ⟨hx, rfl⟩
            obtain ⟨hy_mem, hy_ne, hy_inv⟩ := h_fpf.1 x hxf
            obtain ⟨hy_rem, hy_sig⟩ := Finset.mem_filter.mp hy_mem
            have hgx : g x = h (sig x) hs x := dif_pos hx
            refine ⟨?_, ?_, ?_⟩
            · rw [hgx]; exact hy_rem
            · rw [hgx]; exact hy_ne
            · have hgy : g (h (sig x) hs x) =
                  h (sig (h (sig x) hs x)) (Finset.mem_image_of_mem sig hy_rem) (h (sig x) hs x) :=
                dif_pos hy_rem
              rw [hgx, hgy]
              have hcongr : ∀ (s' : α) (hs' : s' ∈ rem.image sig), s' = sig x →
                  h s' hs' (h (sig x) hs x) = h (sig x) hs (h (sig x) hs x) := by
                rintro _ _ rfl
                rfl
              rw [hcongr _ (Finset.mem_image_of_mem sig hy_rem) hy_sig, hy_inv]
          · intro x hx
            exact dif_neg hx
        · intro x hx
          have hs : sig x ∈ rem.image sig := Finset.mem_image_of_mem sig hx
          have h_fpf := mem_fpfFinset.mp (hh (sig x) hs)
          have hxf : x ∈ rem.filter (fun v => sig v = sig x) :=
            Finset.mem_filter.mpr ⟨hx, rfl⟩
          have hy_mem := (h_fpf.1 x hxf).1
          simpa [g, hx] using (Finset.mem_filter.mp hy_mem).2
      · funext s hs x
        by_cases hxs : sig x = s
        · simp only [hxs, ↓reduceIte]
          by_cases hx : x ∈ rem
          · simp only [g, hx, ↓reduceDIte]
            subst hxs
            rfl
          · have h_fpf := mem_fpfFinset.mp (hh s hs)
            have hx_not : x ∉ rem.filter (fun v => sig v = s) := fun hm =>
              hx (Finset.mem_filter.mp hm).1
            simp [g, hx, h_fpf.2 x hx_not]
        · have h_fpf := mem_fpfFinset.mp (hh s hs)
          have hx_not : x ∉ rem.filter (fun v => sig v = s) := fun hm =>
            hxs (Finset.mem_filter.mp hm).2
          simp [hxs, h_fpf.2 x hx_not]

  let subgraphOfInv {V : Type} (f : V → V) (hf_ne : ∀ v, f v ≠ v)
      (hf_inv : ∀ v, f (f v) = v) : (completeGraph V).Subgraph := {
    verts := Set.univ
    Adj u v := f u = v
    adj_sub := by
      intro u v h
      subst h
      exact (hf_ne u).symm
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun u _ h => by rw [← h, hf_inv u]⟩
  }
  intro m c D
  let V := Fin (m + 1)
  let r : V := Fin.last m
  let c' : V := c.castSucc
  have hrc : r ≠ c' := by
    intro h
    have hv := congrArg Fin.val h
    simp only [r, c', Fin.val_last, Fin.val_castSucc] at hv
    exact (Nat.ne_of_gt c.isLt) hv
  let rem : Finset V := (Finset.univ.erase r).erase c'
  let sig : V → Finset (Finset V) := fun v => D.filter (v ∈ ·)
  let P := {M : (completeGraph V).Subgraph // M.IsPerfectMatching ∧ M.Adj r c'}
  let validP : Finset P :=
    Finset.univ.filter (fun M : P => ∀ S ∈ D, ∀ x ∈ S, ∀ y, M.val.Adj x y → y ∈ S)
  change validP.card =
    if sig r ≠ sig c' then 0 else
      ∏ s ∈ rem.image sig,
        let k := (rem.filter (sig · = s)).card
        if Even k then Nat.doubleFactorial (k - 1) else 0
  by_cases hsig_rc : sig r ≠ sig c'
  · rw [if_pos hsig_rc]
    suffices hEmpty : validP = ∅ by rw [hEmpty, Finset.card_empty]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro M hM
    have hclosed := (Finset.mem_filter.mp hM).2
    apply hsig_rc
    ext S
    simp only [sig, Finset.mem_filter]
    constructor
    · intro ⟨hSD, hrS⟩
      exact ⟨hSD, hclosed S hSD r hrS c' M.2.2⟩
    · intro ⟨hSD, hcS⟩
      exact ⟨hSD, hclosed S hSD c' hcS r (M.1.adj_symm M.2.2)⟩
  · rw [if_neg hsig_rc]
    push Not at hsig_rc
    let S_inv := (fpfFinset rem).filter
      (fun g => ∀ x ∈ rem, sig (g x) = sig x)
    have hbij : validP.card = S_inv.card := by
      refine Finset.card_bij
        (fun M _ => fun x =>
          if x ∈ rem then Classical.choose (Subgraph.isPerfectMatching_iff.mp M.2.1 x).exists else x)
        ?_ ?_ ?_
      · intro M hM
        have hclosed := (Finset.mem_filter.mp hM).2
        have oneM := Subgraph.isPerfectMatching_iff.mp M.2.1
        let mate (v : V) : V := Classical.choose (oneM v).exists
        have hmate_adj (v : V) : M.1.Adj v (mate v) := Classical.choose_spec (oneM v).exists
        have hmate_eq {u v : V} (h : M.1.Adj u v) : mate u = v :=
          (oneM u).unique (hmate_adj u) h
        have hmate_inv (v : V) : mate (mate v) = v :=
          hmate_eq (M.1.adj_symm (hmate_adj v))
        have hmate_ne (v : V) : mate v ≠ v :=
          (M.1.adj_sub (hmate_adj v)).symm
        have hmate_r : mate r = c' := hmate_eq M.2.2
        have hmate_c : mate c' = r := hmate_eq (M.1.adj_symm M.2.2)
        have hmate_rem {x : V} (hx : x ∈ rem) : mate x ∈ rem := by
          have hxc : x ≠ c' := (Finset.mem_erase.mp hx).1
          have hxr : x ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hyc : mate x ≠ c' := by
            intro h
            have := congrArg mate h
            rw [hmate_inv, hmate_c] at this
            exact hxr this
          have hyr : mate x ≠ r := by
            intro h
            have := congrArg mate h
            rw [hmate_inv, hmate_r] at this
            exact hxc this
          exact Finset.mem_erase.mpr ⟨hyc, Finset.mem_erase.mpr ⟨hyr, Finset.mem_univ _⟩⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · rw [mem_fpfFinset]
          constructor
          · intro x hx
            have hy : mate x ∈ rem := hmate_rem hx
            change (if x ∈ rem then mate x else x) ∈ rem ∧
              (if x ∈ rem then mate x else x) ≠ x ∧
              (if (if x ∈ rem then mate x else x) ∈ rem then
                mate (if x ∈ rem then mate x else x)
              else (if x ∈ rem then mate x else x)) = x
            simp only [hx, hy, ↓reduceIte]
            exact ⟨trivial, hmate_ne x, hmate_inv x⟩
          · intro x hx
            simp [hx]
        · intro x hx
          simp only [hx, ↓reduceIte]
          ext S
          simp only [sig, Finset.mem_filter]
          constructor
          · intro ⟨hSD, hmS⟩
            exact ⟨hSD, hclosed S hSD (mate x) hmS x (M.1.adj_symm (hmate_adj x))⟩
          · intro ⟨hSD, hxS⟩
            exact ⟨hSD, hclosed S hSD x hxS (mate x) (hmate_adj x)⟩
      · intro M₁ _ M₂ _ heq
        apply Subtype.ext
        have one₁ := Subgraph.isPerfectMatching_iff.mp M₁.2.1
        have one₂ := Subgraph.isPerfectMatching_iff.mp M₂.2.1
        have hverts : ∀ (M : (completeGraph V).Subgraph), M.IsPerfectMatching → M.verts = Set.univ := by
          intro M hpm
          ext v
          simp only [Set.mem_univ, iff_true]
          obtain ⟨w, hw, -⟩ := Subgraph.isPerfectMatching_iff.mp hpm v
          exact M.edge_vert hw
        apply Subgraph.ext ((hverts M₁.1 M₁.2.1).trans (hverts M₂.1 M₂.2.1).symm)
        funext u v
        apply propext
        have hadj_iff : ∀ (M : P) (x y : V),
            M.1.Adj x y ↔
              Classical.choose (Subgraph.isPerfectMatching_iff.mp M.2.1 x).exists = y := by
          intro M x y
          have one := Subgraph.isPerfectMatching_iff.mp M.2.1 x
          constructor
          · intro hxy
            exact one.unique (Classical.choose_spec one.exists) hxy
          · rintro rfl
            exact Classical.choose_spec one.exists
        rw [hadj_iff M₁ u v, hadj_iff M₂ u v]
        suffices hmate_eq :
            Classical.choose (one₁ u).exists = Classical.choose (one₂ u).exists by
          rw [hmate_eq]
        by_cases hurem : u ∈ rem
        · have h := congrFun heq u
          simpa [hurem] using h
        · have hu_cases : u = r ∨ u = c' := by
            by_contra hnot
            push Not at hnot
            exact hurem (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ u⟩⟩)
          rcases hu_cases with rfl | rfl
          · have hr1 : Classical.choose (one₁ r).exists = c' :=
              (one₁ r).unique (Classical.choose_spec (one₁ r).exists) M₁.2.2
            have hr2 : Classical.choose (one₂ r).exists = c' :=
              (one₂ r).unique (Classical.choose_spec (one₂ r).exists) M₂.2.2
            rw [hr1, hr2]
          · have hc1 : Classical.choose (one₁ c').exists = r :=
              (one₁ c').unique (Classical.choose_spec (one₁ c').exists) (M₁.1.adj_symm M₁.2.2)
            have hc2 : Classical.choose (one₂ c').exists = r :=
              (one₂ c').unique (Classical.choose_spec (one₂ c').exists) (M₂.1.adj_symm M₂.2.2)
            rw [hc1, hc2]
      · intro g hg
        obtain ⟨hg_fpf, hgsig⟩ := Finset.mem_filter.mp hg
        rw [mem_fpfFinset] at hg_fpf
        let f : V → V := swapExtend r c' g
        have hf_ne : ∀ v : V, f v ≠ v := by
          intro v
          by_cases hvr : v = r
          · subst hvr; simp [f, swapExtend, hrc.symm]
          · by_cases hvc : v = c'
            · subst hvc; simp [f, swapExtend, hrc, hrc.symm]
            · have hvrem : v ∈ rem :=
                Finset.mem_erase.mpr ⟨hvc, Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩⟩
              simp [f, swapExtend, hvr, hvc, (hg_fpf.1 v hvrem).2.1]
        have hf_inv : ∀ v : V, f (f v) = v := by
          intro v
          by_cases hvr : v = r
          · subst hvr; simp [f, swapExtend, hrc.symm]
          · by_cases hvc : v = c'
            · subst hvc; simp [f, swapExtend, hrc.symm]
            · have hvrem : v ∈ rem :=
                Finset.mem_erase.mpr ⟨hvc, Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩⟩
              obtain ⟨hgv_rem, -, hggv⟩ := hg_fpf.1 v hvrem
              have hgvc : g v ≠ c' := (Finset.mem_erase.mp hgv_rem).1
              have hgvr : g v ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hgv_rem).2).1
              simp [f, swapExtend, hvr, hvc, hgvr, hgvc, hggv]
        let Msub := subgraphOfInv f hf_ne hf_inv
        have hM_pm : Msub.IsPerfectMatching := by
          rw [Subgraph.isPerfectMatching_iff]
          intro v
          exact ⟨f v, rfl, fun w (hw : f v = w) => hw.symm⟩
        have hM_rc : Msub.Adj r c' := by
          change f r = c'
          simp [f, swapExtend]
        let M : P := ⟨Msub, hM_pm, hM_rc⟩
        refine ⟨M, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ M, ?_⟩
          intro S hSD x hxS y hxy
          change f x = y at hxy
          subst hxy
          have hsig_eq : sig (f x) = sig x := by
            by_cases hxr : x = r
            · subst hxr
              simp [f, swapExtend, hsig_rc]
            · by_cases hxc : x = c'
              · subst hxc
                simp [f, swapExtend, hrc.symm, hsig_rc]
              · have hxrem : x ∈ rem :=
                  Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxr, Finset.mem_univ x⟩⟩
                simpa [f, swapExtend, hxr, hxc] using hgsig x hxrem
          have hmem : S ∈ sig x := Finset.mem_filter.mpr ⟨hSD, hxS⟩
          rw [← hsig_eq] at hmem
          exact (Finset.mem_filter.mp hmem).2
        · funext x
          by_cases hxrem : x ∈ rem
          · have hxc : x ≠ c' := (Finset.mem_erase.mp hxrem).1
            have hxr : x ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hxrem).2).1
            have one := Subgraph.isPerfectMatching_iff.mp hM_pm x
            have hchoose : Classical.choose one.exists = f x :=
              one.unique (Classical.choose_spec one.exists) (show Msub.Adj x (f x) from rfl)
            simp [hxrem, f, swapExtend, hxr, hxc]
          · simp [hxrem, hg_fpf.2 x hxrem]
    rw [hbij]
    trans (∏ s ∈ rem.image sig,
      (fpfFinset (rem.filter (fun v => sig v = s))).card)
    · convert card_sig_fpfFinset rem sig
    · refine Finset.prod_congr rfl fun s _ => ?_
      exact card_fpfFinset (rem.filter (fun v => sig v = s))

/-- Closure under any nonzero translation of a prime cycle suffices. -/
lemma one_step {p : ℕ} [Fact p.Prime] (d : ZMod p) (hd : d ≠ 0)
    (S : ZMod p → Prop) (step : ∀ u, S u → S (u+d))
    (x : ZMod p) (hx : S x) (y : ZMod p) : S y := by
  have all (k : ℕ) : S (x+(k : ZMod p)*d) := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      convert step _ ih using 1
      push_cast
      ring
  have a := all ((y-x)/d).val
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd, add_sub_cancel] at a
  exact a

/-- Two reflections of a prime cycle generate translations by every
element, so no nonempty proper subset is closed under both. -/
lemma two_centers {m : ℕ} [Fact m.Prime] (hm : 2 < m)
    (i j : ZMod m) (hne : i ≠ j) (S : ZMod m → Prop)
    (left : ∀ x, S x → S (2*i-x)) (right : ∀ x, S x → S (2*j-x))
    (x : ZMod m) (hx : S x) (y : ZMod m) : S y := by
  have h2 : (2 : ZMod m) ≠ 0 := by
    have h : ¬m ∣ 2 := fun d => (not_le_of_gt hm) (Nat.le_of_dvd (by decide) d)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 m).mp h
  let d := 2*(j-i)
  have hd : d ≠ 0 := mul_ne_zero h2 (sub_ne_zero.mpr hne.symm)
  apply one_step d hd S _ x hx y
  intro u hu
  convert right _ (left _ hu) using 1
  dsimp [d]
  ring

open SimpleGraph in
lemma cyclic_family {m : ℕ} (prime : m.Prime) (hm : 2 < m) :
    let V := Fin (m+1)
    let P := fun c : Fin m => {M : (completeGraph V).Subgraph //
      M.IsPerfectMatching ∧ M.Adj (Fin.last m) c.castSucc}
    let closed := fun (M : (completeGraph V).Subgraph) (S : Finset V) =>
      ∀ x ∈ S, ∀ y, M.Adj x y → y ∈ S
    ∃ f : (c : Fin m) → P c, ∀ i j : Fin m, i < j →
      ∀ S : Finset V, S.Nonempty → Fin.last m ∉ S →
        ¬ (closed (f i).val S ∧ closed (f j).val S) := by
  intro V P closed
  let fact : Fact m.Prime := ⟨prime⟩
  let e := ZMod.finEquiv m
  let R (c x : Fin m) := e.symm (2*e c - e x)
  have ref (c x : Fin m) : e (R c x) = 2*e c - e x :=
    e.apply_symm_apply _
  have twice (c x : Fin m) : R c (R c x) = x := by
    apply e.injective
    rw [ref, ref, sub_sub_cancel]
  have fixed (c x : Fin m) (h : R c x = x) : c = x := by
    apply e.injective
    have eq := ref c x
    rw [h] at eq
    have h2 : (2 : ZMod m) ≠ 0 := by
      have nd : ¬m ∣ 2 := fun d => (not_le_of_gt hm) (Nat.le_of_dvd (by decide) d)
      simpa using mt (ZMod.natCast_eq_zero_iff 2 m).mp nd
    apply mul_left_cancel₀ h2
    rw [two_mul (e x)]
    exact ((eq_sub_iff_add_eq).mp eq).symm
  let g (c : Fin m) (x : V) : V :=
    Fin.lastCases (motive := fun _ => V) c.castSucc
      (fun y => if y = c then Fin.last m else (R c y).castSucc) x
  have top (c : Fin m) : g c (Fin.last m) = c.castSucc := Fin.lastCases_last
  have center (c : Fin m) : g c c.castSucc = Fin.last m := by
    simp [g]
  have other (c x : Fin m) (h : x ≠ c) : g c x.castSucc = (R c x).castSucc := by
    simp [g, h]
  have ne (c : Fin m) (x : V) : g c x ≠ x := by
    induction x using Fin.lastCases with
    | last => rw [top]; exact Fin.castSucc_ne_last _
    | cast x =>
      by_cases h : x = c
      · subst x; rw [center]; exact (Fin.castSucc_ne_last _).symm
      rw [other c x h]
      exact fun eq => h (fixed _ _ (Fin.castSucc_injective m eq)).symm
  have inv (c : Fin m) (x : V) : g c (g c x) = x := by
    induction x using Fin.lastCases with
    | last => rw [top, center]
    | cast x =>
      by_cases h : x = c
      · subst x; rw [center, top]
      have n : R c x ≠ c := by
        intro eq
        have k := twice c x
        rw [eq] at k
        have u : R c c = c := by
          apply e.injective
          rw [ref]
          ring
        exact h (k.symm.trans u)
      rw [other c x h, other c _ n, twice]
  let M (c : Fin m) : (completeGraph V).Subgraph :=
    { verts := Set.univ
      Adj := fun u v => g c u = v
      adj_sub := by intro u v h; subst v; exact (ne c u).symm
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u _ h => by rw [← h, inv c u]⟩ }
  have perf (c : Fin m) : (M c).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    exact fun x => ⟨g c x, rfl, fun _ h => Eq.symm h⟩
  refine ⟨fun c => ⟨M c, perf c, top c⟩, ?_⟩
  intro i j hij S hs hr both
  let A := fun z : ZMod m => (e.symm z).castSucc ∈ S
  have avoid (c : Fin m) (hc : closed (M c) S) : c.castSucc ∉ S :=
    fun k => hr (hc _ k _ (center c))
  have lift (c : Fin m) (hc : closed (M c) S) (z : ZMod m) (hz : A z) : A (2*e c - z) := by
    have hn : e.symm z ≠ c := fun eq => avoid c hc (eq ▸ hz)
    have h := hc _ hz _ (other c (e.symm z) hn)
    simpa [R, A] using h
  obtain ⟨x,hx⟩ := hs
  obtain ⟨u,rfl⟩ := Fin.eq_castSucc_of_ne_last (show x ≠ Fin.last m from fun h => hr (h ▸ hx))
  have hu : A (e u) := by simpa [A] using hx
  have bad := two_centers hm (e i) (e j) (e.injective.ne hij.ne) A (lift i both.1)
    (lift j both.2) (e u) hu (e i)
  exact avoid i both.1 (by simpa [A] using bad)

open SimpleGraph in
/-- Root and relabel a family on a convenient model of the vertex set. -/
lemma root_family {m : ℕ} {Y I : Type} [Fintype Y]
    (size : m+1 = Fintype.card Y) (root : Y) (g : I → Y → Y)
    (ne : ∀ a x, g a x ≠ x) (inv : ∀ a x, g a (g a x) = x)
    (cover : ∀ y, y ≠ root → ∃ a, g a root = y)
    (pair : ∀ a b, a ≠ b → ∀ S : Y → Prop, (∀ x, S x → S (g a x)) →
      (∀ x, S x → S (g b x)) → ∀ x, S x → ∀ y, S y) :
    let V := Fin (m+1)
    let P := fun c : Fin m => {M : (completeGraph V).Subgraph //
      M.IsPerfectMatching ∧ M.Adj (Fin.last m) c.castSucc}
    let closed := fun (M : (completeGraph V).Subgraph) (S : Finset V) =>
      ∀ x ∈ S, ∀ y, M.Adj x y → y ∈ S
    ∃ f : (c : Fin m) → P c, ∀ i j : Fin m, i < j →
      ∀ S : Finset V, S.Nonempty → Fin.last m ∉ S →
        ¬ (closed (f i).val S ∧ closed (f j).val S) := by
  classical
  intro V P closed
  let e₀ : V ≃ Y := Fintype.equivOfCardEq (by rw [Fintype.card_fin, size])
  let e := e₀.trans (Equiv.swap (e₀ (Fin.last m)) root)
  have er : e (Fin.last m) = root := by simp [e]
  have ex (c : Fin m) := cover (e c.castSucc)
    (by rw [← er]; exact e.injective.ne (Fin.castSucc_ne_last c))
  choose idx hit using ex
  have distinct : Function.Injective idx := by
    intro i j h
    apply Fin.castSucc_injective m
    apply e.injective
    rw [← hit, ← hit, h]
  let f (c : Fin m) (x : V) := e.symm (g (idx c) (e x))
  have fne (c : Fin m) (x : V) : f c x ≠ x := by
    intro h
    exact ne (idx c) (e x) (by simpa [f] using congrArg e h)
  have finv (c : Fin m) (x : V) : f c (f c x) = x := by simp [f, inv]
  let M (c : Fin m) : (completeGraph V).Subgraph :=
    { verts := Set.univ
      Adj := fun u v => f c u = v
      adj_sub := by intro u v h; subst v; exact (fne c u).symm
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u _ h => by rw [← h, finv c u]⟩ }
  have perf (c : Fin m) : (M c).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    exact fun x => ⟨f c x, rfl, fun _ h => Eq.symm h⟩
  have top (c : Fin m) : f c (Fin.last m) = c.castSucc := by simp [f, er, hit]
  refine ⟨fun c => ⟨M c, perf c, top c⟩, ?_⟩
  intro i j hij S hs hr both
  let A (y : Y) := e.symm y ∈ S
  have lift (c : Fin m) (hc : closed (M c) S) (x : Y) (hx : A x) : A (g (idx c) x) := by
    have h := hc _ hx (f c (e.symm x)) rfl
    simpa [f, A] using h
  obtain ⟨x,hx⟩ := hs
  have a : A (e x) := by simpa [A] using hx
  have all := pair _ _ (distinct.ne hij.ne) A (lift i both.1) (lift j both.2) _ a (e (Fin.last m))
  exact hr (by simpa [A] using all)

open SimpleGraph in
set_option maxHeartbeats 1100000 in
/-- Two copies of a prime cycle. A reflects in both copies and switches
at the center. B switches copies with a nonzero offset. -/
lemma double_family {m p : ℕ} (prime : p.Prime) (hp : 2 < p) (size : m+1 = 2*p) :
    let V := Fin (m+1)
    let P := fun c : Fin m => {M : (completeGraph V).Subgraph //
      M.IsPerfectMatching ∧ M.Adj (Fin.last m) c.castSucc}
    let closed := fun (M : (completeGraph V).Subgraph) (S : Finset V) =>
      ∀ x ∈ S, ∀ y, M.Adj x y → y ∈ S
    ∃ f : (c : Fin m) → P c, ∀ i j : Fin m, i < j →
      ∀ S : Finset V, S.Nonempty → Fin.last m ∉ S →
        ¬ (closed (f i).val S ∧ closed (f j).val S) := by
  let fact : Fact p.Prime := ⟨prime⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ¬p ∣ 2 := fun d => (not_le_of_gt hp) (Nat.le_of_dvd (by decide) d)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  let A (c : ZMod p) (x : Bool × ZMod p) : Bool × ZMod p :=
    if x.2 = c then (!x.1, c) else (x.1, 2*c-x.2)
  let B (d : ZMod p) (x : Bool × ZMod p) : Bool × ZMod p :=
    if x.1 then (false, x.2-d) else (true, x.2+d)
  let g := Sum.elim A (fun d : {d : ZMod p // d ≠ 0} => B d.val)
  refine root_family (m := m) (Y := Bool × ZMod p)
    (by rw [Fintype.card_prod, Fintype.card_bool, ZMod.card, size])
    (false, 0) g ?_ ?_ ?_ ?_
  · rintro (c | d) ⟨b,x⟩
    · change A c (b,x) ≠ (b,x)
      by_cases h : x = c
      · cases b <;> simp [A,h]
      · have ne : 2*c-x ≠ x := by
          intro he
          apply h
          apply mul_left_cancel₀ h2
          rw [two_mul x, ← (sub_eq_iff_eq_add.mp he)]
        simp [A,h,ne]
    · cases b <;> simp [g,B]
  · rintro (c | d) ⟨b,x⟩
    · change A c (A c (b,x)) = (b,x)
      by_cases h : x = c
      · simp [A,h]
      · have ne : 2*c-x ≠ c := by
          intro he
          have q := sub_eq_iff_eq_add.mp he
          rw [two_mul] at q
          exact h (add_left_cancel q).symm
        simp [A,h,ne]
    · cases b <;> simp [g,B]
  · rintro ⟨b,x⟩ hx
    cases b
    · have h : x ≠ 0 := by simpa using hx
      refine ⟨Sum.inl (x/2), ?_⟩
      have ne := (div_ne_zero h h2).symm
      simp [g,A,ne,mul_div_cancel₀ _ h2]
    · by_cases h : x = 0
      · exact ⟨Sum.inl 0, by simp [g,A,h]⟩
      · exact ⟨Sum.inr ⟨x,h⟩, by simp [g,B]⟩
  · have reflect (S : Bool × ZMod p → Prop) (c : ZMod p)
        (hc : ∀ x, S x → S (A c x)) (b : Bool) (x : ZMod p) (hx : S (b,x)) :
        S (b,2*c-x) := by
      by_cases h : x = c
      · simpa [h,two_mul] using hx
      · simpa [A,h] using hc _ hx
    have finish (S : Bool × ZMod p → Prop) (d : ZMod p)
        (hb : ∀ x, S x → S (B d x))
        (fill : ∀ x, S (false,x) → ∀ y, S (false,y)) : ∀ x, S x → ∀ y, S y := by
      rintro ⟨b,x⟩ hx
      have ex : ∃ z, S (false,z) := by
        cases b
        · exact ⟨x,hx⟩
        · exact ⟨x-d, hb _ hx⟩
      obtain ⟨z,hz⟩ := ex
      rintro ⟨b,y⟩
      cases b
      · exact fill _ hz y
      · simpa [B] using hb _ (fill _ hz (y-d))
    have mixed (c d : ZMod p) (hd : d ≠ 0) (S : Bool × ZMod p → Prop)
        (ha : ∀ x, S x → S (A c x)) (hb : ∀ x, S x → S (B d x)) :
        ∀ x, S x → ∀ y, S y := by
      apply finish S d hb
      have ne : c ≠ c-d := by
        intro he
        exact hd (by linear_combination he)
      apply two_centers hp c (c-d) ne (fun x => S (false,x)) (reflect S c ha false)
      intro x hx
      have h : S (true,x+d) := hb _ hx
      have k : S (false,2*c-(x+d)-d) := hb _ (reflect S c ha true _ h)
      rwa [show 2*c-(x+d)-d = 2*(c-d)-x by ring] at k
    rintro (c | d) (k | r) ne S ha hb
    · have diff : c ≠ k := fun h => ne (congrArg Sum.inl h)
      have fill (b : Bool) := two_centers hp c k diff (fun x => S (b,x))
        (reflect S c ha b) (reflect S k hb b)
      rintro ⟨b,x⟩ hx ⟨a,y⟩
      have jump : S (!b,c) := by simpa [g,A] using ha _ (fill b x hx c)
      have there := fill (!b) c jump y
      have here := fill b x hx y
      cases b <;> cases a <;> first | exact here | exact there
    · exact mixed c r.val r.property S ha hb
    · exact mixed k d.val d.property S hb ha
    · apply finish S d.val ha
      have diff : d.val ≠ r.val := fun h => ne (congrArg Sum.inr (Subtype.ext h))
      apply one_step _ (sub_ne_zero.mpr diff) (fun x => S (false,x))
      intro x hx
      have h : S (false,x+d.val-r.val) := hb _ (ha _ hx)
      rwa [add_sub_assoc] at h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23e47b0f4b4235d357a582a776af502cbcd2053f/reductions/wp-perfect-1-factorization-conjecture.R1.lean
-- Credit: @Pixelstorm44. Apply the parent inclusion-exclusion argument
-- in reverse, with explicit matchings supplying a positive term.
open SimpleGraph OMA.R_wp_perfect_1_factorization_conjecture_R1 in
set_option maxHeartbeats 1200000 in
theorem prime_value (n : ℕ) (hn : 2 ≤ n) (prime : (2*n+1).Prime ∨ (n+1).Prime) :
    let m := 2*n+1
    let V := Fin (m+1)
    let weight (c : Fin m) (D : Finset (Finset V)) : ℕ :=
      let rem := (Finset.univ.erase (Fin.last m)).erase c.castSucc
      let sig := fun v : V => D.filter (v ∈ ·)
      if sig (Fin.last m) ≠ sig c.castSucc then 0 else
        ∏ s ∈ rem.image sig, let k := (rem.filter (sig · = s)).card
                             if Even k then Nat.doubleFactorial (k - 1) else 0
    let E := (Finset.univ : Finset (Fin m × Fin m × Finset V)).filter
      fun (i,j,S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
    let cuts := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    0 < ∑ T ∈ E.powerset, (-1 : ℤ)^T.card * ∏ c, (weight c (cuts T c) : ℤ) := by
  classical
  intro m V weight E cuts
  let P := fun c : Fin m => {M : (completeGraph V).Subgraph //
    M.IsPerfectMatching ∧ M.Adj (Fin.last m) c.castSucc}
  let F := (c : Fin m) → P c
  let closed := fun (M : (completeGraph V).Subgraph) (S : Finset V) =>
    ∀ x ∈ S, ∀ y, M.Adj x y → y ∈ S
  let bad := fun (e : Fin m × Fin m × Finset V) =>
    Finset.univ.filter fun f : F => closed (f e.1).val e.2.2 ∧ closed (f e.2.1).val e.2.2
  let options := fun (T : Finset (Fin m × Fin m × Finset V)) (c : Fin m) =>
    Finset.univ.filter fun p : P c => ∀ S ∈ cuts T c, closed p.val S
  have factor (T : Finset (Fin m × Fin m × Finset V)) :
      T.inf bad = Fintype.piFinset (options T) := by
    ext f
    rw [Fintype.mem_piFinset (t := options T) (f := f)]
    simp only [mem_fold, bad, options, Finset.mem_filter, Finset.mem_univ, true_and,
      cuts, Finset.mem_image]
    constructor
    · intro h c S ⟨e, ⟨he, hc⟩, hS⟩
      subst S
      rcases hc with hc | hc
      · subst c
        exact (h e he).1
      · subst c
        exact (h e he).2
    · intro h e he
      exact ⟨h e.1 _ ⟨e, ⟨he, Or.inl rfl⟩, rfl⟩, h e.2.1 _ ⟨e, ⟨he, Or.inr rfl⟩, rfl⟩⟩
  have optCard (T) (c) : (options T c).card = weight c (cuts T c) := count_matchings m c (cuts T c)
  have total := Finset.inclusion_exclusion_card_inf_compl E bad
  have term (T) : ((T.inf bad).card : ℤ) = ∏ c, (weight c (cuts T c) : ℤ) := by
    rw [factor T, Fintype.card_piFinset (options T), Nat.cast_prod]
    simp only [optCard]
  simp only [term] at total
  rw [← total]
  have hm : 2 < m := by dsimp [m]; omega
  have fam : ∃ f : F, ∀ i j : Fin m, i < j → ∀ S : Finset V,
      S.Nonempty → Fin.last m ∉ S → ¬ (closed (f i).val S ∧ closed (f j).val S) := by
    rcases prime with h | h
    · exact cyclic_family h hm
    · exact double_family (m := m) h (by omega) (by dsimp [m]; omega)
  obtain ⟨f, good⟩ := fam
  have pos : 0 < (E.inf (fun e => (bad e)ᶜ)).card := by
    refine card_pos.mpr ⟨f, (mem_fold E _ f).mpr ?_⟩
    rintro ⟨i,j,S⟩ he
    have h : i < j ∧ S.Nonempty ∧ Fin.last m ∉ S := (mem_filter.mp he).2
    exact mem_compl.mpr fun badmem => good i j h.1 S h.2.1 h.2.2 (mem_filter.mp badmem).2
  exact_mod_cast pos

section Ordering
variable {α : Type} [DecidableEq α] (r : α → ℕ) (R : Finset α → ℕ)

lemma last_event {E : Finset α} (ne : E.Nonempty) (inj : Function.Injective r) :
    ∃ e F, E = insert e F ∧ e ∉ F ∧ ∀ d ∈ F, r d < r e := by
  obtain ⟨e, he, maxe⟩ := exists_max_image E r ne
  refine ⟨e, E.erase e, (insert_erase he).symm, notMem_erase _ _, ?_⟩
  intro d hd
  obtain ⟨hne, hm⟩ := mem_erase.mp hd
  exact lt_of_le_of_ne (maxe d hm) (inj.ne hne)

/-- Positive rank increase is checked even at absent events. -/
lemma expand [Fintype α] (inj : Function.Injective r) (E : Finset α) (W : Finset α → ℤ)
    (stable : ∀ A B : Finset α, A ⊆ B → R B ≤ R A → ∀ U, W (A ∪ U) = W (B ∪ U)) :
    (∑ T ∈ E.powerset, (-1 : ℤ)^T.card * W T) =
      ∑ T ∈ E.powerset, if ∀ e ∈ E,
        let P := T.filter fun d => r d < r e
        R P < R (insert e P)
      then (-1 : ℤ)^T.card * W T else 0 := by
  induction E using Finset.strongInductionOn generalizing W with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with h|h
    · subst E
      simp
    obtain ⟨e,F,rfl,he,ord⟩ := last_event r h inj
    have sub : F ⊂ insert e F := ssubset_insert he
    have left := ih F sub W stable
    have right := ih F sub (fun T => W (insert e T)) (by
      intro A B le flat U
      simpa only [union_insert] using stable A B le flat (insert e U))
    rw [sum_powerset_insert he, sum_powerset_insert he]
    have shift : (∑ T ∈ F.powerset, (-1 : ℤ)^(insert e T).card * W (insert e T)) =
        -∑ T ∈ F.powerset, (-1 : ℤ)^T.card * W (insert e T) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun T hT => ?_
      have ht : e ∉ T := fun h => he (mem_powerset.mp hT h)
      rw [card_insert_of_notMem ht, pow_succ]
      ring
    rw [shift, left, right, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun T hT => ?_
    have ht : e ∉ T := fun h => he (mem_powerset.mp hT h)
    have pre : (T.filter fun d => r d < r e) = T := by
      exact filter_true_of_mem fun d hd => ord d (mem_powerset.mp hT hd)
    have eq : ∀ d ∈ insert e F,
        ((insert e T).filter fun u => r u < r d) = T.filter fun u => r u < r d := by
      intro d hd
      have le : r d ≤ r e := by
        rcases mem_insert.mp hd with rfl|hm
        · exact le_rfl
        · exact (ord d hm).le
      rw [filter_insert, if_neg (not_lt.mpr le)]
    have iff : (∀ d ∈ insert e F,
        let P := (insert e T).filter fun u => r u < r d
        R P < R (insert d P)) ↔ (∀ d ∈ insert e F,
        let P := T.filter fun u => r u < r d
        R P < R (insert d P)) := by
      apply forall_congr'
      intro d
      apply forall_congr'
      intro hd
      rw [eq d hd]
    simp only [iff]
    simp only [forall_mem_insert, pre, card_insert_of_notMem ht, pow_succ]
    by_cases inc : R T < R (insert e T)
    · simp [inc]
      split <;> simp
    · have same : W T = W (insert e T) := by
        simpa using stable T (insert e T) (subset_insert _ _) (le_of_not_gt inc) ∅
      simp [inc, same]

lemma length_bound (inj : Function.Injective r) (T : Finset α)
    (good : ∀ e ∈ T, let P := T.filter fun d => r d < r e
                     R P < R (insert e P)) :
    R ∅ + T.card ≤ R T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · subst T
      simp
    obtain ⟨e,F,rfl,he,ord⟩ := last_event r h inj
    have step := good e (mem_insert_self _ _)
    have pre : ((insert e F).filter fun d => r d < r e) = F := by
      rw [filter_insert, if_neg (lt_irrefl _)]
      exact filter_true_of_mem ord
    dsimp only at step
    rw [pre] at step
    have prior := ih F (ssubset_insert he) (by
      intro d hd
      have h := good d (mem_insert_of_mem hd)
      dsimp only at h
      rw [filter_insert, if_neg (not_lt.mpr (ord d hd).le)] at h
      exact h)
    rw [card_insert_of_notMem he]
    omega

end Ordering

section Fibers
variable {V : Type} [DecidableEq V]

/-- A product over labels can be indexed by the actual nonempty fibers. -/
lemma relabel {β : Type} [DecidableEq β] (s : Finset V) (f : V → β) (w : ℕ → ℕ) :
    (∏ z ∈ s.image f, w (s.filter (fun x => f x = z)).card) =
      ∏ C ∈ s.image (fun x => s.filter fun y => f y = f x), w C.card := by
  apply prod_bij (fun z _ => s.filter fun x => f x = z)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x, hx, rfl⟩
  · intro a ha b _ eq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    have mem : x ∈ s.filter (fun y => f y = b) :=
      eq ▸ mem_filter.mpr ⟨hx, rfl⟩
    exact (mem_filter.mp mem).2
  · intro C hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    exact ⟨f x, mem_image_of_mem _ hx, rfl⟩
  · intro _ _
    rfl

lemma sig_union (A B : Finset (Finset V)) (x y : V) :
    ((A ∪ B).filter (x ∈ ·) = (A ∪ B).filter (y ∈ ·)) ↔
      A.filter (x ∈ ·) = A.filter (y ∈ ·) ∧ B.filter (x ∈ ·) = B.filter (y ∈ ·) := by
  simp only [Finset.ext_iff, mem_filter, mem_union]
  constructor
  · intro h
    constructor <;> intro S <;> specialize h S <;> tauto
  · rintro ⟨a,b⟩ S
    specialize a S
    specialize b S
    tauto

lemma project (s : Finset V) {A B : Finset (Finset V)} (sub : A ⊆ B) :
    let f := fun x : V => A.filter (x ∈ ·)
    let g := fun x : V => B.filter (x ∈ ·)
    (s.image f).card ≤ (s.image g).card ∧
    ((s.image g).card ≤ (s.image f).card →
      ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) := by
  intro f g
  let π := fun z : Finset (Finset V) => z ∩ A
  have proj (x : V) : π (g x) = f x := by
    ext S
    simp only [π, g, f, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  have heq : (s.image g).image π = s.image f := by
    rw [image_image, show π ∘ g = f from funext proj]
  refine ⟨heq ▸ card_image_le, ?_⟩
  intro le x hx y hy xy
  have hj : Set.InjOn π ↑(s.image g) := card_image_iff.mp
    (le_antisymm card_image_le (heq.symm ▸ le))
  apply hj (mem_image_of_mem g hx) (mem_image_of_mem g hy)
  rw [proj, proj, xy]

lemma partner_mono (root v : V) {A B : Finset (Finset V)} (sub : A ⊆ B)
    (h : B.filter (root ∈ ·) = B.filter (v ∈ ·)) :
    A.filter (root ∈ ·) = A.filter (v ∈ ·) := by
  exact ((sig_union A B root v).mp (by rwa [union_eq_right.mpr sub])).1

lemma rank_mono (s : Finset V) (root v : V)
    {A B : Finset (Finset V)} (sub : A ⊆ B) :
    let R := fun D : Finset (Finset V) =>
      let f := fun x : V => D.filter (x ∈ ·)
      (s.image f).card + if f root ≠ f v then 1 else 0
    R A ≤ R B := by
  apply Nat.add_le_add (project s sub).1
  dsimp only
  split_ifs with h k k <;> first | omega | exact (h (partner_mono root v sub (not_not.mp k))).elim

lemma stable_fibers (s : Finset V) (root v : V)
    {A B : Finset (Finset V)} (sub : A ⊆ B) (U : Finset (Finset V)) (w : ℕ → ℕ) :
    let R := fun D : Finset (Finset V) =>
      let f := fun x : V => D.filter (x ∈ ·)
      (s.image f).card + if f root ≠ f v then 1 else 0
    let W := fun D : Finset (Finset V) =>
      let f := fun x : V => D.filter (x ∈ ·)
      if f root ≠ f v then 0 else ∏ z ∈ s.image f, w (s.filter (f · = z)).card
    R B ≤ R A → W (A ∪ U) = W (B ∪ U) := by
  intro R W le
  have guard (h : B.filter (root ∈ ·) ≠ B.filter (v ∈ ·)) :
      A.filter (root ∈ ·) ≠ A.filter (v ∈ ·) := by
    intro eq
    have small := (project s sub).1
    dsimp only [R] at le
    rw [if_pos h, if_neg (not_not.mpr eq)] at le
    omega
  have both : (A.filter (root ∈ ·) = A.filter (v ∈ ·)) ↔
      B.filter (root ∈ ·) = B.filter (v ∈ ·) :=
    ⟨fun h => Classical.byContradiction fun bad => guard bad h, partner_mono root v sub⟩
  dsimp only [R] at le
  simp only [ne_eq, both] at le
  have proj := (project s sub).2 (Nat.le_of_add_le_add_right le)
  dsimp only [W]
  simp only [ne_eq, sig_union, both]
  split
  · rfl
  · rw [relabel, relabel]
    apply prod_congr _ (fun _ _ => rfl)
    apply image_congr
    intro x hx
    apply filter_congr
    intro y hy
    rw [sig_union, sig_union]
    exact and_congr_left' ⟨proj y hy x hx, partner_mono y x sub⟩

end Fibers

/-- An explicit sum over levels up to K. There is no need to enumerate
the unrestricted powerset in the sum on the right. -/
theorem truncate_events {α : Type} [DecidableEq α] [Fintype α] (r : α → ℕ) (inj : Function.Injective r)
    (E : Finset α) (R : Finset α → ℕ) (W : Finset α → ℤ) (K : ℕ)
    (stable : ∀ A B : Finset α, A ⊆ B → R B ≤ R A → ∀ U, W (A ∪ U) = W (B ∪ U))
    (bound : ∀ T, W T ≠ 0 → R T ≤ R ∅ + K) :
    (∑ T ∈ E.powerset, (-1 : ℤ)^T.card * W T) =
      ∑ k ∈ range (K+1), ∑ T ∈ E.powersetCard k,
        if ∀ e ∈ E, let P := T.filter fun d => r d < r e
                    R P < R (insert e P)
        then (-1 : ℤ)^T.card * W T else 0 := by
  rw [expand r R inj E W stable]
  simp_rw [powersetCard_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [sum_ite_eq]
  by_cases h : T.card ∈ range (K+1)
  · rw [if_pos h]
  rw [if_neg h]
  split
  · next good =>
    by_cases w : W T = 0
    · simp [w]
    have lo := length_bound r R inj T (fun e he => good e (mem_powerset.mp hT he))
    have hi := bound T w
    rw [mem_range] at h
    omega
  · rfl

lemma fiber_bound {V β : Type} [DecidableEq β] {s : Finset V} (f : V → β)
    (h : ∀ z ∈ s.image f, Even (s.filter (f · = z)).card) :
    2 * (s.image f).card ≤ s.card := by
  calc
    _ = ∑ _z ∈ s.image f, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ s.image f, (s.filter (f · = z)).card := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨k,hk⟩ := h z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have pos : 0 < (s.filter (f · = f x)).card :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩
      omega
    _ = _ := (card_eq_sum_card_image f s).symm

lemma rank_cap {V : Type} [DecidableEq V] {n : ℕ}
    (s : Finset V) (hs : s.card = 2*n) (root v : V) (D : Finset (Finset V)) :
    let R := fun C : Finset (Finset V) =>
      let f := fun x : V => C.filter (x ∈ ·)
      (s.image f).card + if f root ≠ f v then 1 else 0
    let f := fun x : V => D.filter (x ∈ ·)
    (if f root ≠ f v then 0 else ∏ z ∈ s.image f,
      let k := (s.filter (f · = z)).card
      if Even k then Nat.doubleFactorial (k-1) else 0) ≠ 0 →
    R D ≤ R ∅ + (n-1) := by
  intro R f w
  split at w
  · contradiction
  next eq =>
    have even : ∀ z ∈ s.image f, Even (s.filter (f · = z)).card := by
      intro z hz
      have one := prod_ne_zero_iff.mp w z hz
      dsimp only at one
      by_contra h
      exact one (if_neg h)
    have hi := fiber_bound f even
    have le : R D = (s.image f).card := by
      change (s.image f).card + (if f root ≠ f v then 1 else 0) = _
      rw [if_neg eq, Nat.add_zero]
    rw [le]
    by_cases z : n = 0
    · omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    have pos : 0 < R ∅ := lt_of_lt_of_le
      (card_pos.mpr ⟨_, mem_image_of_mem (fun y : V => (∅ : Finset (Finset V)).filter (y ∈ ·)) hx⟩)
      (Nat.le_add_right ..)
    omega

/-- Aggregate the local statements without using a particular event type. -/
lemma total_rule {C V α : Type} [Fintype C] [DecidableEq α] [DecidableEq V] (n : ℕ)
    (rem : C → Finset V) (root : V) (mate : C → V)
    (cuts : Finset α → C → Finset (Finset V))
    (size : ∀ c, (rem c).card = 2*n)
    (empty : ∀ c, cuts ∅ c = ∅)
    (add : ∀ T U c, cuts (T ∪ U) c = cuts T c ∪ cuts U c)
    (mono : ∀ A B, A ⊆ B → ∀ c, cuts A c ⊆ cuts B c) :
    let weight (c : C) (D : Finset (Finset V)) : ℕ :=
      let f := fun v : V => D.filter (v ∈ ·)
      if f root ≠ f (mate c) then 0 else
        ∏ z ∈ (rem c).image f, let k := ((rem c).filter (f · = z)).card
                               if Even k then Nat.doubleFactorial (k-1) else 0
    let W := fun T : Finset α => ∏ c, (weight c (cuts T c) : ℤ)
    let score := fun (c : C) (D : Finset (Finset V)) =>
      let f := fun x : V => D.filter (x ∈ ·)
      ((rem c).image f).card + if f root ≠ f (mate c) then 1 else 0
    let R := fun T : Finset α => ∑ c, score c (cuts T c)
    (∀ A B, A ⊆ B → R B ≤ R A → ∀ U, W (A ∪ U) = W (B ∪ U)) ∧
    (∀ T, W T ≠ 0 → R T ≤ R ∅ + Fintype.card C * (n-1)) := by
  intro weight W score R
  constructor
  · intro A B sub le U
    have component (c : C) : score c (cuts A c) ≤ score c (cuts B c) :=
      rank_mono (rem c) root (mate c) (mono A B sub c)
    have reverse (c : C) : score c (cuts B c) ≤ score c (cuts A c) := by
      by_contra! h
      exact (not_lt.mpr le) (sum_lt_sum (fun i _ => component i) ⟨c,mem_univ _,h⟩)
    unfold W
    refine prod_congr rfl fun c _ => ?_
    rw [add, add]
    exact congrArg (fun z : ℕ => (z : ℤ)) (stable_fibers (rem c) root (mate c)
      (mono A B sub c) (cuts U c)
      (fun k => if Even k then Nat.doubleFactorial (k-1) else 0) (reverse c))
  · intro T ne
    have per (c : C) : score c (cuts T c) ≤ score c (cuts ∅ c) + (n-1) := by
      have nonzero : weight c (cuts T c) ≠ 0 := by
        intro z
        dsimp only [W] at ne
        have wn := prod_ne_zero_iff.mp ne c (mem_univ _)
        rw [z, Nat.cast_zero] at wn
        exact wn rfl
      rw [empty]
      exact rank_cap (rem c) (size c) root (mate c) (cuts T c) nonzero
    have eq : (∑ _ : C, (n-1)) = Fintype.card C * (n-1) := by
      rw [sum_const, card_univ, smul_eq_mul]
    calc
      R T ≤ ∑ c, (score c (cuts ∅ c) + (n-1)) := sum_le_sum fun c _ => per c
      _ = R ∅ + _ := by rw [sum_add_distrib, eq]

/-- The open step concerns simultaneous composite cases only.
Each term uses at most (2n+1)(n-1) events.
Any injective choice of priorities witnessing positivity suffices. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ (2*n+1).Prime → ¬ (n+1).Prime →
    let m := 2*n + 1
    let V := Fin (m+1)
    let Event := Fin m × Fin m × Finset V
    let rem := fun c : Fin m => (univ.erase (Fin.last m)).erase c.castSucc
    let weight (c : Fin m) (D : Finset (Finset V)) : ℕ :=
      let f := fun v : V => D.filter (v ∈ ·)
      if f (Fin.last m) ≠ f c.castSucc then 0 else
        ∏ z ∈ (rem c).image f, let k := ((rem c).filter (f · = z)).card
                               if Even k then Nat.doubleFactorial (k-1) else 0
    let E := (univ : Finset Event).filter
      fun (i,j,S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
    let cuts := fun (T : Finset Event) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    let W := fun T : Finset Event => ∏ c, (weight c (cuts T c) : ℤ)
    let score := fun (c : Fin m) (D : Finset (Finset V)) =>
      let f := fun x : V => D.filter (x ∈ ·)
      ((rem c).image f).card + if f (Fin.last m) ≠ f c.castSucc then 1 else 0
    let R := fun T : Finset Event => ∑ c, score c (cuts T c)
    ∃ r : Event → ℕ, Function.Injective r ∧ 0 <
      ∑ k ∈ range (m * (n-1) + 1), ∑ T ∈ E.powersetCard k,
        if ∀ e ∈ E, let P := T.filter fun d => r d < r e
                    R P < R (insert e P)
        then (-1 : ℤ)^T.card * W T else 0

/-- Exact cancellation and degree bound, for every priority order. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let m := 2*n + 1
    let V := Fin (m+1)
    let Event := Fin m × Fin m × Finset V
    let rem := fun c : Fin m => (univ.erase (Fin.last m)).erase c.castSucc
    let weight (c : Fin m) (D : Finset (Finset V)) : ℕ :=
      let f := fun v : V => D.filter (v ∈ ·)
      if f (Fin.last m) ≠ f c.castSucc then 0 else
        ∏ z ∈ (rem c).image f, let k := ((rem c).filter (f · = z)).card
                               if Even k then Nat.doubleFactorial (k-1) else 0
    let E := (univ : Finset Event).filter
      fun (i,j,S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
    let cuts := fun (T : Finset Event) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    let W := fun T : Finset Event => ∏ c, (weight c (cuts T c) : ℤ)
    let score := fun (c : Fin m) (D : Finset (Finset V)) =>
      let f := fun x : V => D.filter (x ∈ ·)
      ((rem c).image f).card + if f (Fin.last m) ≠ f c.castSucc then 1 else 0
    let R := fun T : Finset Event => ∑ c, score c (cuts T c)
    ∀ r : Event → ℕ, Function.Injective r →
    (∑ T ∈ E.powerset, (-1 : ℤ)^T.card * W T) =
      ∑ k ∈ range (m * (n-1) + 1), ∑ T ∈ E.powersetCard k,
        if ∀ e ∈ E, let P := T.filter fun d => r d < r e
                    R P < R (insert e P)
        then (-1 : ℤ)^T.card * W T else 0

theorem compression : H2 := by
  intro n m V Event rem weight E cuts W score R r inj
  have size (c : Fin m) : (rem c).card = 2*n := by
    have hm : c.castSucc ∈ univ.erase (Fin.last m) :=
      mem_erase.mpr ⟨Fin.castSucc_ne_last _,mem_univ _⟩
    unfold rem
    rw [card_erase_of_mem hm, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    simp [m]
  have rule := total_rule n rem (Fin.last m) Fin.castSucc cuts size
    (by intro c; simp [cuts])
    (by intro T U c; simp only [cuts, filter_union, image_union])
    (by intro A B sub c; exact image_mono _ (filter_subset_filter _ sub))
  have bound : ∀ T, W T ≠ 0 → R T ≤ R ∅ + m*(n-1) := by
    intro T ne
    have h : R T ≤ R ∅ + Fintype.card (Fin m)*(n-1) := rule.2 T ne
    rwa [Fintype.card_fin] at h
  exact truncate_events r inj E R W (m*(n-1)) rule.1 bound

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma small_sum (n : ℕ) (hn : n ≤ 1) :
    let m := 2*n + 1
    let V := Fin (m+1)
    let Event := Fin m × Fin m × Finset V
    let rem := fun c : Fin m => (univ.erase (Fin.last m)).erase c.castSucc
    let weight (c : Fin m) (D : Finset (Finset V)) : ℕ :=
      let f := fun v : V => D.filter (v ∈ ·)
      if f (Fin.last m) ≠ f c.castSucc then 0 else
        ∏ z ∈ (rem c).image f, let k := ((rem c).filter (f · = z)).card
                               if Even k then Nat.doubleFactorial (k-1) else 0
    let E := (univ : Finset Event).filter
      fun (i,j,S) => i < j ∧ S.Nonempty ∧ Fin.last m ∉ S
    let cuts := fun (T : Finset Event) (c : Fin m) =>
      (T.filter (fun e => e.1 = c ∨ e.2.1 = c)).image (fun e => e.2.2)
    let W := fun T : Finset Event => ∏ c, (weight c (cuts T c) : ℤ)
    let score := fun (c : Fin m) (D : Finset (Finset V)) =>
      let f := fun x : V => D.filter (x ∈ ·)
      ((rem c).image f).card + if f (Fin.last m) ≠ f c.castSucc then 1 else 0
    let R := fun T : Finset Event => ∑ c, score c (cuts T c)
    ∀ r : Event → ℕ, (
      ∑ k ∈ range (m * (n-1) + 1), ∑ T ∈ E.powersetCard k,
        if ∀ e ∈ E, let P := T.filter fun d => r d < r e
                    R P < R (insert e P)
        then (-1 : ℤ)^T.card * W T else 0) = 1 := by
  intro m V Event rem weight E cuts W score R r
  have k : m * (n-1) = 0 := by rw [show n-1 = 0 by omega, mul_zero]
  rw [k]
  simp only [Nat.zero_add, range_one, sum_singleton, powersetCard_zero, filter_empty]
  unfold R score W cuts E weight rem Event V m
  interval_cases n <;> decide +kernel

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_wp_perfect_1_factorization_conjecture_R1.H2 := by
  intro h1 h2 n
  by_cases hn : 2 ≤ n
  · by_cases prime : (2*n+1).Prime ∨ (n+1).Prime
    · exact prime_value n hn prime
    obtain ⟨r, inj, pos⟩ := h1 n hn (fun p => prime (.inl p)) (fun p => prime (.inr p))
    exact lt_of_lt_of_eq pos (h2 n r inj).symm
  · let A := Fin (2*n+1) × Fin (2*n+1) × Finset (Fin (2*n+1+1))
    let r : A → ℕ := fun x => (Fintype.equivFin A x).val
    have inj : Function.Injective r := fun _ _ h => (Fintype.equivFin A).injective (Fin.ext h)
    have e := (h2 n r inj).trans (small_sum n (by omega) r)
    exact lt_of_lt_of_eq Int.zero_lt_one e.symm


end OMA.R_wp_perfect_1_factorization_conjecture_R1_H2_R2
