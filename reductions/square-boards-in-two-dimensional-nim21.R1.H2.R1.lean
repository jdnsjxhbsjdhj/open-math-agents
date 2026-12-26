import OMAReductions.R_square_boards_in_two_dimensional_nim21_R1

-- Credit: @GTXFerrari

/-!
# Two-move normal forms for odd square Nim21 boards

After transposition and relabeling, a first move deletes columns 1 through
k of the last row. For k = n or n-1, clearing the last column leaves the
even square of order n-1. For shorter openings, the stabilizer of the
missing cells reduces a reply to one of two forms. In a new row, only
the two counts inside and outside the first k columns matter. In a
column, only its class, the number removed in the first n-1 rows and
the possible removal in the last row matter.

The reduction also proves necessity of the reply condition. Thus the
restriction to those shapes does not ask for a stronger winning strategy.
-/

namespace OMA.R_square_boards_in_two_dimensional_nim21_R1_H2_R1
open Finset OMA.S_square_boards_in_two_dimensional_nim21
  OMA.R_square_boards_in_two_dimensional_nim21_R1

/-- The first remaining board. A certificate can use a table of
representatives up to independent row and column permutations and transpose. -/
def H1 : Prop :=
  grundy (Icc 1 5 ×ˢ Icc 1 5) = 0

/-- The two families of possible replies to a normalized opening.
In the column family, v = 0 omits the last row and v = 1 includes it. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n % 2 = 1 → ∀ k : ℕ, 1 ≤ k → k + 2 ≤ n →
    let S := (Icc 1 n ×ˢ Icc 1 n) \ ({n} ×ˢ Icc 1 k)
    ∃ U : Finset (ℕ × ℕ), IsLegalRemoval S U ∧ grundy (S \ U) = 0 ∧
      ((∃ u v : ℕ, u ≤ k ∧ k + v ≤ n ∧
        U = {1} ×ˢ (Icc 1 u ∪ Icc (k+1) (k+v))) ∨
       (∃ j u v : ℕ, (j = 1 ∨ j = n) ∧ u < n ∧ v ≤ 1 ∧
        U = (Icc 1 u ∪ Icc n (n-1+v)) ×ˢ {j}))

section

/-- The value of a board depends only on which cells share a row or a
column. It is enough to have an injection preserving and reflecting lines. -/
theorem grundy_image (F : ℕ × ℕ → ℕ × ℕ) (hi : Function.Injective F)
    (hl : ∀ T : Finset (ℕ × ℕ), T.Nonempty →
      (((∃ i, ∀ p ∈ T.image F, p.1 = i) ∨ (∃ j, ∀ p ∈ T.image F, p.2 = j)) ↔
       ((∃ i, ∀ p ∈ T, p.1 = i) ∨ (∃ j, ∀ p ∈ T, p.2 = j))))
    (S : Finset (ℕ × ℕ)) : grundy (S.image F) = grundy S := by
  have legal (A T : Finset (ℕ × ℕ)) :
      IsLegalRemoval (A.image F) (T.image F) ↔ IsLegalRemoval A T := by
    unfold IsLegalRemoval
    rw [image_nonempty, image_subset_image_iff hi]
    exact and_congr_right fun ht => and_congr_right fun _ => hl T ht
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [grundy_unfold, grundy_unfold S]
    congr 1
    ext k
    constructor
    · rintro ⟨U,hu,hk⟩
      let T := S.filter fun x => F x ∈ U
      have ht : T.image F = U := by
        ext p
        constructor
        · intro m
          obtain ⟨x,hx,rfl⟩ := mem_image.mp m
          exact (mem_filter.mp hx).2
        · intro m
          obtain ⟨x,hx,rfl⟩ := mem_image.mp (hu.2.1 m)
          exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,m⟩,rfl⟩
      rw [← ht] at hu hk
      have h := (legal S T).mp hu
      rw [← image_sdiff _ _ hi, ih _ (sdiff_ssubset h.2.1 h.1)] at hk
      exact ⟨T,h,hk⟩
    · rintro ⟨T,h,hk⟩
      refine ⟨T.image F,(legal S T).mpr h,?_⟩
      rwa [← image_sdiff _ _ hi, ih _ (sdiff_ssubset h.2.1 h.1)]

theorem grundy_transpose (S : Finset (ℕ × ℕ)) :
    grundy (S.image Prod.swap) = grundy S := by
  apply grundy_image Prod.swap (fun _ _ h => by simpa using congrArg Prod.swap h)
  intro T _
  simp only [forall_mem_image, Prod.fst_swap, Prod.snd_swap]
  exact or_comm

theorem grundy_relabel (f h : ℕ → ℕ) (hf : Function.Injective f)
    (hh : Function.Injective h) (S : Finset (ℕ × ℕ)) :
    grundy (S.image (Prod.map f h)) = grundy S := by
  apply grundy_image
  · intro p q e
    exact Prod.ext (hf (congrArg Prod.fst e)) (hh (congrArg Prod.snd e))
  · rintro T ⟨z,hz⟩
    simp only [forall_mem_image, Prod.map_fst, Prod.map_snd]
    constructor
    · rintro (⟨i,hi⟩|⟨j,hj⟩)
      · exact Or.inl ⟨z.1,fun p hp => hf ((hi hp).trans (hi hz).symm)⟩
      · exact Or.inr ⟨z.2,fun p hp => hh ((hj hp).trans (hj hz).symm)⟩
    · rintro (⟨i,hi⟩|⟨j,hj⟩)
      · exact Or.inl ⟨f i,fun p hp => congrArg f (hi p hp)⟩
      · exact Or.inr ⟨h j,fun p hp => congrArg h (hj p hp)⟩

private theorem match_sets {A B : Finset ℕ} (h : A.card = B.card) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ A.image f = B ∧
      ∀ x, x ∉ A → x ∉ B → f x = x := by
  let D := A ∪ B
  let l : A → D := fun x => ⟨x,mem_union_left _ x.2⟩
  let e := A.equivOfCardEq h
  let r : A → D := fun x => ⟨e x,mem_union_right _ (e x).2⟩
  have li : Function.Injective l := fun _ _ q => Subtype.ext (congrArg (fun z : D => z.val) q)
  have ri : Function.Injective r :=
    fun _ _ q => e.injective (Subtype.ext (congrArg (fun z : D => z.val) q))
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair l r li ri
  let f := fun x : ℕ => if hx : x ∈ D then (σ ⟨x,hx⟩).val else x
  have inj : Function.Injective f := by
    intro x y eq
    dsimp only [f] at eq
    split_ifs at eq with hx hy hy
    · exact congrArg Subtype.val (σ.injective (Subtype.ext eq))
    · exact (hy (eq ▸ (σ ⟨x,hx⟩).property)).elim
    · exact (hx (eq.symm ▸ (σ ⟨y,hy⟩).property)).elim
    · exact eq
  refine ⟨f,inj,?_,?_⟩
  · apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ inj,h])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hD : x ∈ D := mem_union_left _ hx
    dsimp only [f]
    rw [dif_pos hD]
    change (σ (l ⟨x,hx⟩)).val ∈ B
    rw [hs]
    exact (e ⟨x,hx⟩).property
  · intro x a b
    simp [f,D,a,b]

private theorem stays {f : ℕ → ℕ} (inj : Function.Injective f) {A : Finset ℕ}
    (out : ∀ x ∉ A, f x = x) : A.image f = A := by
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ inj])
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  by_contra miss
  apply miss
  rwa [inj (out (f y) miss)]

private theorem rename_in {A B D : Finset ℕ} (ha : A ⊆ D) (hb : B ⊆ D)
    (eq : A.card = B.card) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ D.image f = D ∧ A.image f = B ∧
      ∀ x ∉ D, f x = x := by
  obtain ⟨f,hf,h,fix⟩ := match_sets eq
  have out (x) (hx : x ∉ D) : f x = x :=
    fix x (fun h => hx (ha h)) (fun h => hx (hb h))
  exact ⟨f,hf,stays hf out,h,out⟩

private theorem row_form {T : Finset (ℕ × ℕ)} {i : ℕ} (h : ∀ p ∈ T, p.1 = i) :
    T = {i} ×ˢ T.image Prod.snd := by
  ext p
  constructor
  · intro hp
    exact mem_product.mpr ⟨mem_singleton.mpr (h _ hp),mem_image_of_mem _ hp⟩
  · intro hp
    obtain ⟨u,v⟩ := mem_product.mp hp
    obtain ⟨q,hq,hqp⟩ := mem_image.mp v
    have eq := Prod.ext ((h q hq).trans (mem_singleton.mp u).symm) hqp
    exact eq ▸ hq

private theorem col_form {T : Finset (ℕ × ℕ)} {j : ℕ} (h : ∀ p ∈ T, p.2 = j) :
    T = T.image Prod.fst ×ˢ {j} := by
  ext p
  constructor
  · intro hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hp,mem_singleton.mpr (h _ hp)⟩
  · intro hp
    obtain ⟨u,v⟩ := mem_product.mp hp
    obtain ⟨q,hq,hqp⟩ := mem_image.mp u
    have eq := Prod.ext hqp ((h _ hq).trans (mem_singleton.mp v).symm)
    exact eq ▸ hq

private theorem swap_image {D : Finset ℕ} {i j : ℕ} (hi : i ∈ D) (hj : j ∈ D) :
    D.image (Equiv.swap i j) = D := by
  apply stays (Equiv.swap i j).injective
  exact fun x hx => Equiv.swap_apply_of_ne_of_ne
    (fun e => hx (e.symm ▸ hi)) (fun e => hx (e.symm ▸ hj))

/-- All openings leave one of these n values, independently of which
row or column the first player chose. -/
theorem opening {n : ℕ} {T : Finset (ℕ × ℕ)}
    (h : IsLegalRemoval (Icc 1 n ×ˢ Icc 1 n) T) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
      grundy ((Icc 1 n ×ˢ Icc 1 n) \ T) =
      grundy ((Icc 1 n ×ˢ Icc 1 n) \ ({n} ×ˢ Icc 1 k)) := by
  have aux (U : Finset (ℕ × ℕ)) (hne : U.Nonempty) (sub : U ⊆ Icc 1 n ×ˢ Icc 1 n)
      (line : ∃ i, ∀ p ∈ U, p.1 = i) :
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
        grundy ((Icc 1 n ×ˢ Icc 1 n) \ U) =
        grundy ((Icc 1 n ×ˢ Icc 1 n) \ ({n} ×ˢ Icc 1 k)) := by
    obtain ⟨i,hi⟩ := line
    obtain ⟨p,hp⟩ := hne
    have mem : i ∈ Icc 1 n := hi _ hp ▸ (mem_product.mp (sub hp)).1
    have nn : n ∈ Icc 1 n := mem_Icc.mpr ⟨(mem_Icc.mp mem).1.trans (mem_Icc.mp mem).2,le_rfl⟩
    let A := U.image Prod.snd
    have ha : A ⊆ Icc 1 n := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (sub hy)).2
    have le := card_le_card ha
    rw [Nat.card_Icc] at le
    have lim : Icc 1 A.card ⊆ Icc 1 n := by
      intro x hx
      simp only [mem_Icc] at *
      omega
    obtain ⟨f,hf,hI,hA,_⟩ := rename_in ha lim (by rw [Nat.card_Icc]; omega)
    refine ⟨A.card,card_pos.mpr ⟨_,mem_image_of_mem Prod.snd hp⟩,by omega,?_⟩
    rw [← grundy_relabel _ _ (Equiv.swap i n).injective hf,
      image_sdiff _ _ (Prod.map_injective.mpr ⟨(Equiv.swap i n).injective,hf⟩),
      prodMap_image_product, swap_image mem nn, hI, row_form hi, prodMap_image_product,
      image_singleton, Equiv.swap_apply_left]
    rw [show (U.image Prod.snd).image f = Icc 1 A.card from hA]
  obtain ⟨hne,sub,hu|hu⟩ := h
  · exact aux _ hne sub hu
  · have st : T.image Prod.swap ⊆ Icc 1 n ×ˢ Icc 1 n := by
      simpa only [image_swap_product] using image_mono Prod.swap sub
    have line : ∃ r, ∀ p ∈ T.image Prod.swap, p.1 = r := by
      obtain ⟨r,hr⟩ := hu
      exact ⟨r,by simpa only [forall_mem_image, Prod.fst_swap] using hr⟩
    obtain ⟨k,lo,le,he⟩ := aux _ (hne.image _) st line
    refine ⟨k,lo,le,?_⟩
    rwa [← grundy_transpose, image_sdiff _ _ (fun _ _ h => by simpa using congrArg Prod.swap h),
      image_swap_product]

private theorem fixed_image {f : ℕ → ℕ} {D : Finset ℕ}
    (h : ∀ x ∈ D, f x = x) : D.image f = D := by
  exact (image_congr (g := fun x => x) (fun x hx => h x hx)).trans image_id'

/-- Relabel the two intervals independently, keeping each of them invariant. -/
private theorem two_blocks {k n : ℕ} (le : k ≤ n) {A : Finset ℕ} (ha : A ⊆ Icc 1 n) :
    ∃ (f : ℕ → ℕ) (u v : ℕ), Function.Injective f ∧
      (Icc 1 n).image f = Icc 1 n ∧ (Icc 1 k).image f = Icc 1 k ∧
      u ≤ k ∧ k+v ≤ n ∧ A.image f = Icc 1 u ∪ Icc (k+1) (k+v) := by
  let L := Icc 1 k
  let R := Icc (k+1) n
  let X := A ∩ L
  let Y := A ∩ R
  have hx : X ⊆ L := inter_subset_right
  have hy : Y ⊆ R := inter_subset_right
  have xu : X.card ≤ k := by
    have := card_le_card hx
    dsimp [L] at this
    rw [Nat.card_Icc] at this
    omega
  have yu : k+Y.card ≤ n := by
    have := card_le_card hy
    dsimp [R] at this
    rw [Nat.card_Icc] at this
    omega
  have sx : Icc 1 X.card ⊆ L :=
    fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans xu⟩
  have sy : Icc (k+1) (k+Y.card) ⊆ R :=
    fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans yu⟩
  obtain ⟨f,hf,fl,fx,fo⟩ := rename_in hx sx (by rw [Nat.card_Icc]; omega)
  obtain ⟨g,hg,_,gy,go⟩ := rename_in hy sy (by rw [Nat.card_Icc]; omega)
  have lr {x : ℕ} (h : x ∈ L) : x ∉ R := by
    simp only [L,R,mem_Icc] at h ⊢
    omega
  have gl (x) (h : x ∈ L) : g x = x := go x (lr h)
  have fy : Y.image f = Y :=
    fixed_image fun x h => fo x (fun hx => lr hx (hy h))
  have decomp : A = X ∪ Y := by
    ext x
    simp only [X,Y,L,R,mem_inter,mem_union,mem_Icc]
    have bound : x ∈ A → 1 ≤ x ∧ x ≤ n := fun h => mem_Icc.mp (ha h)
    grind
  refine ⟨g ∘ f,X.card,Y.card,hg.comp hf,?_,?_,xu,yu,?_⟩
  · apply stays (hg.comp hf)
    intro x miss
    have l : x ∉ L := by simp only [L,mem_Icc] at *; omega
    have r : x ∉ R := by simp only [R,mem_Icc] at *; omega
    rw [Function.comp_apply,fo x l,go x r]
  · rw [← image_image,fl,fixed_image gl]
  · calc
      A.image (g ∘ f) = ((X ∪ Y).image f).image g := by rw [image_image,← decomp]
      _ = _ := by
        rw [image_union,fx,fy,image_union,gy,
          fixed_image (D := Icc 1 X.card) (fun x h => gl x (sx h))]

private theorem stable {n k : ℕ} {U : Finset (ℕ × ℕ)}
    {S : Finset (ℕ × ℕ)} (hs : S = (Icc 1 n ×ˢ Icc 1 n) \ ({n} ×ˢ Icc 1 k))
    (hu : IsLegalRemoval S U) (zero : grundy (S \ U) = 0)
    {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (fi : (Icc 1 n).image f = Icc 1 n) (gi : (Icc 1 n).image g = Icc 1 n)
    (fn : f n = n) (gk : (Icc 1 k).image g = Icc 1 k) :
    IsLegalRemoval S (U.image (Prod.map f g)) ∧ grundy (S \ U.image (Prod.map f g)) = 0 := by
  have inj := Prod.map_injective.mpr ⟨hf,hg⟩
  have same : S.image (Prod.map f g) = S := by
    rw [hs,image_sdiff _ _ inj,prodMap_image_product,prodMap_image_product,
      fi,gi,image_singleton,fn,gk]
  have sub : U.image (Prod.map f g) ⊆ S := same ▸ image_mono (Prod.map f g) hu.2.1
  rw [← grundy_relabel f g hf hg,image_sdiff _ _ inj,same] at zero
  refine ⟨⟨hu.1.image _,sub,?_⟩,zero⟩
  simp only [forall_mem_image,Prod.map_fst,Prod.map_snd]
  rcases hu.2.2 with ⟨i,hi⟩|⟨j,hj⟩
  · exact Or.inl ⟨f i,fun {p} hp => congrArg f (hi p hp)⟩
  · exact Or.inr ⟨g j,fun {p} hp => congrArg g (hj p hp)⟩

/-- The representative reply property is necessary as well as sufficient. -/
theorem necessary (wins : OMA.R_square_boards_in_two_dimensional_nim21_R1.H2) : H2 := by
  intro n hn ho k hk kn
  let I := Icc 1 n
  let A := Icc 1 k
  let B := I ×ˢ I
  let T := ({n} : Finset ℕ) ×ˢ A
  let S := B \ T
  have bn : n ∈ I := mem_Icc.mpr ⟨by omega,le_rfl⟩
  have b1 : 1 ∈ I := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have a1 : 1 ∈ A := mem_Icc.mpr ⟨le_rfl,hk⟩
  have hz : grundy B = 0 := wins n (by omega) ho
  have op : IsLegalRemoval B T := by
    refine ⟨⟨(n,1),mem_product.mpr ⟨mem_singleton_self _,a1⟩⟩,?_,
      Or.inl ⟨n,fun p hp => mem_singleton.mp (mem_product.mp hp).1⟩⟩
    intro p hp
    obtain ⟨x,y⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨by rw [mem_singleton.mp x]; exact bn,
      mem_Icc.mpr ⟨(mem_Icc.mp y).1,le_trans (mem_Icc.mp y).2 (by omega)⟩⟩
  have ne : grundy S ≠ 0 := fun h => grundy_ne_zero_of_move B T op h hz
  have reply : ∃ U, IsLegalRemoval S U ∧ grundy (S \ U) = 0 := by
    by_contra miss
    apply ne
    rw [grundy_unfold]
    apply mex_eq_zero_of_notMem
    rintro ⟨U,legal,zero⟩
    exact miss ⟨U,legal,zero⟩
  obtain ⟨U,hu,zero⟩ := reply
  have sub (p) (h : p ∈ U) : p.1 ∈ I ∧ p.2 ∈ I :=
    mem_product.mp (mem_sdiff.mp (hu.2.1 h)).1
  obtain ⟨p,hp⟩ := hu.1
  have shape : S = (Icc 1 n ×ˢ Icc 1 n) \ ({n} ×ˢ Icc 1 k) := rfl
  rcases hu.2.2 with ⟨i,hi⟩|⟨j,hj⟩
  · have bi : i ∈ I := hi p hp ▸ (sub p hp).1
    have other : i ≠ n := by
      intro h
      have both : IsLegalRemoval B (T ∪ U) := by
        refine ⟨op.1.mono subset_union_left,union_subset op.2.1
          (fun q hq => (mem_sdiff.mp (hu.2.1 hq)).1),Or.inl ⟨n,?_⟩⟩
        intro q hq
        rcases mem_union.mp hq with ht|ht
        · exact mem_singleton.mp (mem_product.mp ht).1
        · exact (hi q ht).trans h
      have board : B \ (T ∪ U) = S \ U := by
        ext x
        simp only [S,mem_sdiff,mem_union]
        tauto
      exact grundy_ne_zero_of_move _ _ both (board.symm ▸ zero) hz
    have side : U.image Prod.snd ⊆ I := by
      intro l hl
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
      exact (sub q hq).2
    obtain ⟨g,u,v,hg,gi,gk,ul,vl,gu⟩ := two_blocks (k := k) (by omega) side
    have fn := Equiv.swap_apply_of_ne_of_ne other.symm (show n ≠ 1 by omega)
    obtain ⟨legal,z⟩ := stable shape hu zero (Equiv.swap i 1).injective hg
      (swap_image bi b1) gi fn gk
    refine ⟨_,legal,z,Or.inl ⟨u,v,ul,vl,?_⟩⟩
    rw [row_form hi,prodMap_image_product,gu,image_singleton,Equiv.swap_apply_left]
  · have bj : j ∈ I := hj p hp ▸ (sub p hp).2
    have relabel : ∃ z : ℕ, (z = 1 ∨ z = n) ∧ z ∈ I ∧ A.image (Equiv.swap j z) = A := by
      by_cases h : j ∈ A
      · exact ⟨1,Or.inl rfl,b1,swap_image h a1⟩
      refine ⟨n,Or.inr rfl,bn,fixed_image ?_⟩
      intro x hx
      exact Equiv.swap_apply_of_ne_of_ne (fun e => h (e ▸ hx))
        (by have := (mem_Icc.mp hx).2; omega)
    obtain ⟨z,zc,bz,gk⟩ := relabel
    have side : U.image Prod.fst ⊆ I := by
      intro l hl
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
      exact (sub q hq).1
    obtain ⟨f,u,v,hf,fi,fl,ul,vl,fu⟩ := two_blocks (k := n-1) (by omega) side
    have fn : f n = n := by
      have hi : f n ∈ Icc 1 n := by rw [← fi]; exact mem_image_of_mem f bn
      have h : f n ∉ Icc 1 (n-1) := by
        intro h
        rw [← fl] at h
        obtain ⟨l,hl,e⟩ := mem_image.mp h
        have := (mem_Icc.mp hl).2
        have := hf e
        omega
      simp only [mem_Icc] at hi h
      omega
    obtain ⟨legal,hz'⟩ := stable shape hu zero hf (Equiv.swap j z).injective
      fi (swap_image bj bz) fn gk
    refine ⟨_,legal,hz',Or.inr ⟨z,u,v,zc,by omega,by omega,?_⟩⟩
    rw [col_form hj,prodMap_image_product,fu,image_singleton,Equiv.swap_apply_left,
      show n-1+1 = n by omega]

/-- A full line or all but one cell have an explicit reply. -/
theorem long_opening {n k : ℕ} (hn : 2 ≤ n) (ho : n % 2 = 1)
    (hk : n ≤ k+1) :
    grundy ((Icc 1 n ×ˢ Icc 1 n) \ ({n} ×ˢ Icc 1 k)) ≠ 0 := by
  let S := (Icc 1 n ×ˢ Icc 1 n) \ ({n} ×ˢ Icc 1 k)
  let U := S.filter fun p => p.2 = n
  have hu : IsLegalRemoval S U := by
    refine ⟨⟨(1,n),?_⟩,filter_subset _ _, Or.inr ⟨n,fun p hp => (mem_filter.mp hp).2⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨(mem_board n (1,n)).mpr ⟨le_rfl, by omega, by omega, le_rfl⟩,?_⟩,rfl⟩
    intro h
    have h1 : 1 = n := mem_singleton.mp (mem_product.mp h).1
    omega
  have rest : S \ U = Icc 1 (n-1) ×ˢ Icc 1 (n-1) := by
    ext p
    simp only [U,S,mem_filter,mem_sdiff,mem_product,mem_singleton,mem_Icc]
    omega
  apply grundy_ne_zero_of_move _ _ hu
  rw [rest]
  exact grundy_even (n-1) (by omega)

end

theorem main : H1 → H2 → OMA.R_square_boards_in_two_dimensional_nim21_R1.H2 := by
  intro small replies n hn ho
  by_cases h : n = 5
  · subst n; exact small
  rw [grundy_unfold]
  apply mex_eq_zero_of_notMem
  rintro ⟨T,hT,lose⟩
  obtain ⟨k,lo,_,e⟩ := opening hT
  rw [e] at lose
  by_cases hk : k + 2 ≤ n
  · obtain ⟨U,legal,zero,_⟩ := replies n (by omega) ho k lo hk
    exact grundy_ne_zero_of_move _ _ legal zero lose
  · exact long_opening (by omega) ho (by omega) lose

end OMA.R_square_boards_in_two_dimensional_nim21_R1_H2_R1
