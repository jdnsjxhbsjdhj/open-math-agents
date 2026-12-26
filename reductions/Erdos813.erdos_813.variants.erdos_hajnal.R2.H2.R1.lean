import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R2

namespace OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2_H2_R1

open Erdos813 SimpleGraph Finset

/-- Elementary off-diagonal Ramsey bound on a vertex subset. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
    (∀ A ⊆ S, G.IsIndepSet A → A.card ≤ 3) →
    S.card ≤ (G.cliqueNum + 1) ^ 3

/-- Alteration input. Allow up to half as many exceptional seven-sets as vertices. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n ≥ 1, ∃ (G : SimpleGraph (Fin (2*n)))
    (B : Finset (Finset (Fin (2*n)))),
    G.cliqueNum ^ 2 ≤ C * n ∧ B.card ≤ n ∧
    ∀ S : Finset (Fin (2*n)), S.card = 7 → S ∉ B → ∃ t ⊆ S, G.IsNClique 3 t

theorem main : H1 → H2 → OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2.H2 := by
  rintro ram ⟨C, build⟩
  have lower(ram : H1) (n : ℕ) (G : SimpleGraph (Fin n))
      (hg : EverySevenHasTriangle G) : n ≤ (G.cliqueNum + 1)^3 + 4 := by
    classical
    by_cases ha : ∃ A : Finset (Fin n), G.IsIndepSet A ∧ A.card = 4
    · obtain ⟨A, ia, ca⟩ := ha
      have bound := ram n G (univ \ A) (by
        intro D hd idp
        by_contra! big
        obtain ⟨B, hb, cb⟩ := exists_subset_card_eq (show 3 ≤ D.card by omega)
        have dis : Disjoint A B := disjoint_left.mpr fun x hx hy =>
          (mem_sdiff.mp (hd (hb hy))).2 hx
        obtain ⟨t, ht, ct⟩ := hg (A ∪ B) (by rw [card_union_of_disjoint dis, ca, cb])
        have small (U : Finset (Fin n)) (iu : G.IsIndepSet U) : (t ∩ U).card ≤ 1 := by
          apply card_le_one.mpr
          intro x hx y hy
          obtain ⟨xt,xu⟩ := mem_inter.mp hx
          obtain ⟨yt,yu⟩ := mem_inter.mp hy
          exact Classical.byContradiction fun ne => iu xu yu ne (ct.isClique xt yt ne)
        have cover : t ⊆ (t ∩ A) ∪ (t ∩ B) := by
          intro x hx
          exact mem_union.mpr ((mem_union.mp (ht hx)).imp
            (fun h => mem_inter.mpr ⟨hx,h⟩) (fun h => mem_inter.mpr ⟨hx,h⟩))
        have := (card_le_card cover).trans (card_union_le _ _)
        have ba := small A ia
        have bb := small B (fun _ hx _ hy => idp (hb hx) (hb hy))
        have := ct.card_eq
        omega)
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ca] at bound
      omega
    · have bound := ram n G univ (by
        intro D _ idp
        by_contra! big
        obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (show 4 ≤ D.card by omega)
        exact ha ⟨A, fun _ hx _ hy => idp (hA hx) (hA hy), cA⟩)
      rw [card_univ, Fintype.card_fin] at bound
      omega
  
  have upper (n C : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin (2*n)))
      (B : Finset (Finset (Fin (2*n)))) (hc : G.cliqueNum ^ 2 ≤ C * n)
      (hb : B.card ≤ n)
      (good : ∀ S : Finset (Fin (2*n)), S.card = 7 → S ∉ B → ∃ t ⊆ S, G.IsNClique 3 t) :
      h n ^ 2 ≤ C * n := by
    classical
    letI : NeZero (2*n) := ⟨by omega⟩
    let pick := fun S : Finset (Fin (2*n)) => if hs : S.Nonempty then hs.choose else 0
    let R := univ \ B.image pick
    have size : n ≤ R.card := by
      unfold R
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := (card_image_le (f := pick) (s := B)).trans hb
      omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin n) ≤ Fintype.card R by simpa using size)
    let f : Fin n ↪ Fin (2*n) := e.trans (Function.Embedding.subtype _)
    let F := G.comap f
    have ok : EverySevenHasTriangle F := by
      intro S cs
      have cm : (S.map f).card = 7 := by simpa using cs
      have out : S.map f ∉ B := by
        intro bad
        have ne := card_pos.mp (show 0 < (S.map f).card by omega)
        have hp : pick (S.map f) ∈ S.map f := by simp [pick, ne, ne.choose_spec]
        obtain ⟨x, _, hx⟩ := mem_map.mp hp
        exact (mem_sdiff.mp (e x).property).2
          (show f x ∈ B.image pick from mem_image.mpr ⟨_,bad,hx.symm⟩)
      obtain ⟨t, ht, ct⟩ := good _ cm out
      let U := S.filter fun x => f x ∈ t
      have eq : U.map f = t := by
        ext y
        constructor
        · intro hy
          obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
          exact (mem_filter.mp hx).2
        · intro hy
          obtain ⟨x,hx,rfl⟩ := mem_map.mp (ht hy)
          exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
      refine ⟨U, filter_subset _ _, ?_, by rw [← card_map f, eq, ct.card_eq]⟩
      intro x hx y hy ne
      exact ct.isClique (mem_filter.mp hx).2 (mem_filter.mp hy).2 (f.injective.ne ne)
    have hmin : h n ≤ F.cliqueNum := Nat.sInf_le
      (show F.cliqueNum ∈ {k | ∃ J : SimpleGraph (Fin n), EverySevenHasTriangle J ∧ J.cliqueNum = k}
        from ⟨F,ok,rfl⟩)
    obtain ⟨T, ct⟩ := F.exists_isNClique_cliqueNum
    have cl : G.IsClique (T.map f) := by
      intro x hx y hy ne
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      obtain ⟨b,hb',rfl⟩ := mem_map.mp hy
      exact ct.isClique ha hb' (fun he => ne (congrArg f he))
    have le := cl.card_le_cliqueNum
    rw [card_map, ct.card_eq] at le
    exact (Nat.pow_le_pow_left (hmin.trans le) 2).trans hc
  refine ⟨C + 12, 7, by omega, ?_⟩
  intro n hn
  obtain ⟨G,hg,eq⟩ := Nat.sInf_mem (show {k | ∃ J : SimpleGraph (Fin n),
    EverySevenHasTriangle J ∧ J.cliqueNum = k}.Nonempty from
      ⟨_,⊤,everySevenHasTriangle_top n,rfl⟩)
  change G.cliqueNum = h n at eq
  have b := lower ram n G hg
  rw [eq] at b
  constructor
  · have pos : 1 ≤ h n := by
      by_contra! bad
      rw [show h n = 0 by omega] at b
      norm_num at b
      omega
    have p := Nat.pow_le_pow_left (show h n + 1 ≤ 2 * h n by omega) 3
    have q := Nat.pow_le_pow_left pos 3
    rw [mul_pow] at p
    exact le_trans (show n ≤ 12 * h n ^ 3 by omega)
      (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨J,B,c,d,g⟩ := build n (by omega)
    exact (upper n C (by omega) J B c d g).trans (Nat.mul_le_mul_right _ (by omega))

end OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2_H2_R1
