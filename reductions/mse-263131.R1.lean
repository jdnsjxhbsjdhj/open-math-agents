import OMAStatements.S_mse_263131
import Mathlib

/-!
# S(6,9,45) via a puncture and a gap for local defects

Remove 0 and keep just the nine-sets missing it. For a five-set T,
C(T) consists of T and the three points that complete it to uncovered
six-sets. A four-link is defective when two neighboring extensions of a
four-set disagree on C. We prove that either there are at least 15 bad
links, or C reconstructs all blocks through 0. No symmetry is assumed.
-/
-- Credit: @erubboli
namespace OMA.R_mse_263131_R1
open OMA.S_mse_263131 Finset
open scoped Classical

/-- A saturated packing on the other 44 points. -/
def H1 : Prop :=
  let P := (univ : Finset (Fin 45)).erase 0
  ∃ (B : Finset (Finset (Fin 45))) (C : Finset (Fin 45) → Finset (Fin 45)),
    (∀ b ∈ B, b ⊆ P ∧ b.card = 9) ∧
    ∀ T ∈ powersetCard 5 P, T ⊆ C T ∧ C T ⊆ P ∧ (C T).card = 8 ∧
      ∀ x ∈ P \ T, (B.filter (fun b => insert x T ⊆ b)).card + (if x ∈ C T then 1 else 0) = 1

/-- Improvement above the defect gap. The replacement packing need
not be related to the old packing by any specific type of trade. -/
def H2 : Prop :=
  let P := (univ : Finset (Fin 45)).erase 0
  let good := fun (B : Finset (Finset (Fin 45))) (C : Finset (Fin 45) → Finset (Fin 45)) =>
    (∀ b ∈ B, b ⊆ P ∧ b.card = 9) ∧
    ∀ T ∈ powersetCard 5 P, T ⊆ C T ∧ C T ⊆ P ∧ (C T).card = 8 ∧
      ∀ x ∈ P \ T, (B.filter (fun b => insert x T ⊆ b)).card + (if x ∈ C T then 1 else 0) = 1
  let score := fun C : Finset (Fin 45) → Finset (Fin 45) =>
    ((powersetCard 4 P).filter fun D => ∃ x ∈ P \ D, ∃ y ∈ P \ D,
      y ∈ C (insert x D) ∧ C (insert x D) ≠ C (insert y D)).card
  ∀ B C, good B C → 15 ≤ score C → ∃ B' C', good B' C' ∧ score C' < score C

/-- A nonempty k-uniform family in which every ridge in the shadow
has at least three cofaces has size at least (k+1)(k+2)/2. -/
lemma shadow_gap {α : Type} [DecidableEq α] (k : ℕ) (F : Finset (Finset α))
    (ne : F.Nonempty) (size : ∀ D ∈ F, D.card = k)
    (branch : ∀ D ∈ F, ∀ u ∈ D, ∃ x ∉ D, ∃ y ∉ D, x ≠ y ∧
      insert x (D.erase u) ∈ F ∧ insert y (D.erase u) ∈ F) :
    (k+1)*(k+2) ≤ 2*F.card := by
  induction k generalizing F with
  | zero => have := card_pos.mpr ne; omega
  | succ k ih =>
    let V := F.biUnion id
    have bound : k+3 ≤ V.card := by
      obtain ⟨D,hd⟩ := ne
      have h := size D hd
      obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < D.card)
      obtain ⟨x,hx,y,hy,diff,ax,ay⟩ := branch D hd u hu
      have sub : insert x (insert y D) ⊆ V := by
        intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact mem_biUnion.mpr ⟨_,ax,mem_insert_self _ _⟩
        rcases mem_insert.mp hz with rfl|hz
        · exact mem_biUnion.mpr ⟨_,ay,mem_insert_self _ _⟩
        exact mem_biUnion.mpr ⟨_,hd,hz⟩
      have c := card_le_card sub
      rw [card_insert_of_notMem (by simp [hx,diff]),card_insert_of_notMem hy,h] at c
      exact c
    have link (a : α) (ha : a ∈ V) :
        (k+1)*(k+2) ≤ 2*(F.filter fun D => a ∈ D).card := by
      let T := F.filter fun D => a ∈ D
      let G := T.image fun D => D.erase a
      obtain ⟨D,hd,hda⟩ := mem_biUnion.mp ha
      have gd : G.Nonempty := ⟨_,mem_image_of_mem _ (show D ∈ T from mem_filter.mpr ⟨hd,hda⟩)⟩
      apply le_trans _ (Nat.mul_le_mul_left 2 (show G.card ≤ T.card from card_image_le))
      apply ih G gd
      · intro E he
        obtain ⟨Q,hq,rfl⟩ := mem_image.mp he
        obtain ⟨hq,aq⟩ := mem_filter.mp hq
        rw [card_erase_of_mem aq,size Q hq,Nat.add_sub_cancel]
      · intro E he u hu
        obtain ⟨Q,hq,rfl⟩ := mem_image.mp he
        obtain ⟨hq,aq⟩ := mem_filter.mp hq
        obtain ⟨na,uq⟩ := mem_erase.mp hu
        obtain ⟨x,hx,y,hy,neq,bx,by'⟩ := branch Q hq u uq
        have lift (z : α) (hz : z ∉ Q) (bz : insert z (Q.erase u) ∈ F) :
            insert z ((Q.erase a).erase u) ∈ G := by
          have za : z ≠ a := fun e => hz (e.symm ▸ aq)
          refine mem_image.mpr ⟨insert z (Q.erase u),mem_filter.mpr ⟨bz,?_⟩,?_⟩
          · exact mem_insert_of_mem (mem_erase.mpr ⟨na.symm,aq⟩)
          · ext i; simp only [mem_erase,mem_insert]; grind
        exact ⟨x,fun h => hx (mem_erase.mp h).2,y,fun h => hy (mem_erase.mp h).2,
          neq,lift x hx bx,lift y hy by'⟩
    have total : (∑ a ∈ V, (F.filter fun D => a ∈ D).card) = F.card*(k+1) := by
      simp_rw [card_filter]
      rw [sum_comm]
      have row (D : Finset α) (h : D ∈ F) : (∑ a ∈ V, if a ∈ D then 1 else 0 : ℕ) = k+1 := by
        rw [← card_filter,show V.filter (fun a => a ∈ D) = D by
          ext a
          simp only [mem_filter,and_iff_right_iff_imp]
          exact fun ha => mem_biUnion.mpr ⟨_,h,ha⟩,size D h]
      rw [sum_congr rfl row,sum_const,smul_eq_mul]
    have h := sum_le_sum link
    rw [sum_const,smul_eq_mul,← mul_sum,total] at h
    have g := (Nat.mul_le_mul_right _ bound).trans h
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    nlinarith only [g]

section
variable {α : Type} [DecidableEq α] {P : Finset α} {C : Finset α → Finset α}

lemma five {D : Finset α} (hd : D ∈ powersetCard 4 P) {x : α} (hx : x ∈ P \ D) :
    insert x D ∈ powersetCard 5 P := by
  obtain ⟨dp,ds⟩ := mem_powersetCard.mp hd
  obtain ⟨xp,xd⟩ := mem_sdiff.mp hx
  exact mem_powersetCard.mpr ⟨insert_subset xp dp,by rw [card_insert_of_notMem xd,ds]⟩

/-- An inconsistent edge forces two disjoint inconsistent edges in
its four-link. Each edge gives a choice of two neighboring four-links
at every ridge; at least one of the two neighbors must be defective. -/
lemma coherent (traces : ∀ T ∈ powersetCard 5 P, T ⊆ C T ∧ C T ⊆ P ∧ (C T).card = 8)
    (symm : ∀ D ∈ powersetCard 4 P, ∀ x ∈ P \ D, ∀ y ∈ P \ D,
      y ∈ C (insert x D) → x ∈ C (insert y D))
    (small : ((powersetCard 4 P).filter fun D => ∃ x ∈ P \ D, ∃ y ∈ P \ D,
      y ∈ C (insert x D) ∧ C (insert x D) ≠ C (insert y D)).card < 15) :
    ∀ D ∈ powersetCard 4 P, ∀ x ∈ P \ D, ∀ y ∈ P \ D,
      y ∈ C (insert x D) → C (insert x D) = C (insert y D) := by
  let bad := (powersetCard 4 P).filter fun D => ∃ x ∈ P \ D, ∃ y ∈ P \ D,
    y ∈ C (insert x D) ∧ C (insert x D) ≠ C (insert y D)
  suffices empty : ¬ bad.Nonempty from fun D hd x hx y hy e => by
    by_contra ne
    exact empty ⟨D,mem_filter.mpr ⟨hd,x,hx,y,hy,e,ne⟩⟩
  intro ne
  have sizes (D) (hd : D ∈ bad) := (mem_powersetCard.mp (mem_filter.mp hd).1).2
  apply (show ¬ 5*6 ≤ 2*bad.card by change bad.card < 15 at small; omega)
  apply shadow_gap 4 bad ne sizes
  intro D hD u hu
  obtain ⟨hd,x,hx,y,hy,xy,ne⟩ := mem_filter.mp hD
  obtain ⟨dp,ds⟩ := mem_powersetCard.mp hd
  let N := fun z => C (insert z D)
  have sub (z) (hz : z ∈ P \ D) : insert z D ⊆ N z := (traces _ (five hd hz)).1
  have outside (a b : α) (ha : a ∈ P \ D) (hb : b ∈ P \ D)
      (ab : b ∈ N a) (neq : N a ≠ N b) :
      ∃ z ∈ P \ D, z ∈ N a ∧ z ∉ N b ∧ N a ≠ N z := by
    have ca : (N a).card = 8 := (traces _ (five hd ha)).2.2
    have cb : (N b).card = 8 := (traces _ (five hd hb)).2.2
    have no : ¬ N a ⊆ N b := fun h => neq (eq_of_subset_of_card_le h (by omega))
    obtain ⟨z,za,zb⟩ := not_subset.mp no
    have hz : z ∈ P \ D := mem_sdiff.mpr ⟨(traces _ (five hd ha)).2.1 za,
      fun h => zb (sub b hb (mem_insert_of_mem h))⟩
    exact ⟨z,hz,za,zb,fun e => zb (symm D hd z hz b hb (show b ∈ N z by rw [← e]; exact ab))⟩
  have moves (a b : α) (ha : a ∈ P \ D) (hb : b ∈ P \ D) (ab : b ∈ N a)
      (dif : N a ≠ N b) : insert a (D.erase u) ∈ bad ∨ insert b (D.erase u) ∈ bad := by
    have change (v w : α) (hv : v ∈ P \ D) (hw : w ∈ P \ D) (vw : w ∈ N v)
        (different : v ≠ w) (good : insert v (D.erase u) ∉ bad) :
        N v = C (insert w (insert v (D.erase u))) := by
      obtain ⟨vp,vd⟩ := mem_sdiff.mp hv
      obtain ⟨wp,wd⟩ := mem_sdiff.mp hw
      have vu : v ≠ u := fun e => vd (e.symm ▸ hu)
      have dq : insert v (D.erase u) ∈ powersetCard 4 P := mem_powersetCard.mpr
        ⟨insert_subset vp ((erase_subset u D).trans dp),by
          rw [card_insert_of_notMem (by simp [vd]),card_erase_of_mem hu,ds]⟩
      have ue : u ∈ P \ insert v (D.erase u) := by simp [dp hu,vu.symm]
      have we : w ∈ P \ insert v (D.erase u) := by simp [wp,wd,different.symm]
      have e : insert u (insert v (D.erase u)) = insert v D := by rw [insert_comm,insert_erase hu]
      by_contra nx
      apply good
      refine mem_filter.mpr ⟨dq,u,ue,w,we,?_,?_⟩
      · rwa [e]
      · rwa [e]
    by_contra! none
    have dif' : a ≠ b := fun h => dif (congrArg N h)
    have eq1 := change a b ha hb ab dif' none.1
    have eq2 := change b a hb ha (symm D hd a ha b hb ab) dif'.symm none.2
    rw [insert_comm b a] at eq1
    exact dif (eq1.trans eq2.symm)
  have yx := symm D hd x hx y hy xy
  obtain ⟨z,hz,zx,zy,dz⟩ := outside x y hx hy xy ne
  obtain ⟨w,hw,wy,wx,dw⟩ := outside y x hy hx yx ne.symm
  have choose (a b : α) (ha : a ∈ P \ D) (hb : b ∈ P \ D) (ab : b ∈ N a)
      (dif : N a ≠ N b) (inc : a ∈ N a) :
      ∃ v ∉ D, v ∈ N a ∧ (v = a ∨ v = b) ∧ insert v (D.erase u) ∈ bad := by
    rcases moves a b ha hb ab dif with h|h
    · exact ⟨a,(mem_sdiff.mp ha).2,inc,Or.inl rfl,h⟩
    · exact ⟨b,(mem_sdiff.mp hb).2,ab,Or.inr rfl,h⟩
  obtain ⟨v,hv,vx,ev,bv⟩ := choose x z hx hz zx dz (sub x hx (mem_insert_self _ _))
  obtain ⟨t,ht,ty,et,bt⟩ := choose y w hy hw wy dw (sub y hy (mem_insert_self _ _))
  refine ⟨v,hv,t,ht,?_,bv,bt⟩
  intro e
  have xt : t ∈ N x := e ▸ vx
  have yv : v ∈ N y := e.symm ▸ ty
  rcases ev with rfl|rfl
  · rcases et with rfl|rfl
    · exact ne (congrArg N e)
    · exact wx xt
  · exact zy yv

/-- By successive one-point exchanges every five-set inside C(T)
receives exactly the same completion C(T). -/
lemma inside (agree : ∀ D ∈ powersetCard 4 P, ∀ x ∈ P \ D, ∀ y ∈ P \ D,
      y ∈ C (insert x D) → C (insert x D) = C (insert y D))
    (T U : Finset α) (ht : T ∈ powersetCard 5 P) (hu : U ∈ powersetCard 5 P)
    (sub : U ⊆ C T) : C U = C T := by
  let candidates := (powersetCard 5 P).filter fun R => C R = C T
  have ht' : T ∈ candidates := mem_filter.mpr ⟨ht,rfl⟩
  obtain ⟨R,hr,minimal⟩ := exists_min_image candidates (fun R => (R \ U).card) ⟨T,ht'⟩
  obtain ⟨hR,eq⟩ := mem_filter.mp hr
  obtain ⟨rp,rs⟩ := mem_powersetCard.mp hR
  obtain ⟨up,us⟩ := mem_powersetCard.mp hu
  by_cases e : R=U
  · exact e ▸ eq
  obtain ⟨x,xr,xu⟩ := not_subset.mp (show ¬ R ⊆ U from fun h => e (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨y,yu,yr⟩ := not_subset.mp (show ¬ U ⊆ R from fun h => e (eq_of_subset_of_card_le h (by omega)).symm)
  let D := R.erase x
  have hd : D ∈ powersetCard 4 P := mem_powersetCard.mpr
    ⟨(erase_subset x R).trans rp,by unfold D; rw [card_erase_of_mem xr,rs]⟩
  have hx : x ∈ P \ D := mem_sdiff.mpr ⟨rp xr,notMem_erase _ _⟩
  have hy : y ∈ P \ D := mem_sdiff.mpr ⟨up yu,fun h => yr (mem_erase.mp h).2⟩
  have h := agree D hd x hx y hy (by unfold D; rw [insert_erase xr,eq]; exact sub yu)
  have h' : C (insert y D) = C T := h.symm.trans (by unfold D; rw [insert_erase xr,eq])
  have improve : insert y D \ U ⊂ R \ U := by
    refine (ssubset_iff_of_subset ?_).mpr ⟨x,mem_sdiff.mpr ⟨xr,xu⟩,?_⟩
    · intro z hz
      obtain ⟨hz,zu⟩ := mem_sdiff.mp hz
      rcases mem_insert.mp hz with rfl|hz
      · exact (zu yu).elim
      · exact mem_sdiff.mpr ⟨(mem_erase.mp hz).2,zu⟩
    · simp [D,show x ≠ y from fun h => xu (h.symm ▸ yu)]
  exact (card_lt_card improve).not_ge (minimal _ (mem_filter.mpr ⟨five hd hy,h'⟩)) |>.elim
end

lemma restore (B : Finset (Finset (Fin 45))) (C : Finset (Fin 45) → Finset (Fin 45))
    (P : Finset (Fin 45)) (hp : P = univ.erase 0)
    (old : ∀ b ∈ B, b ⊆ P ∧ b.card = 9)
    (tr : ∀ T ∈ powersetCard 5 P, T ⊆ C T ∧ C T ⊆ P ∧ (C T).card = 8 ∧
      ∀ x ∈ P \ T, (B.filter (fun b => insert x T ⊆ b)).card + (if x ∈ C T then 1 else 0) = 1)
    (few : ((powersetCard 4 P).filter fun D => ∃ x ∈ P \ D, ∃ y ∈ P \ D,
      y ∈ C (insert x D) ∧ C (insert x D) ≠ C (insert y D)).card < 15) :
    ∃ blocks, IsSteinerSystem 6 9 45 blocks := by
  have no : 0 ∉ P := by simp [hp]
  have symm : ∀ D ∈ powersetCard 4 P, ∀ x ∈ P \ D, ∀ y ∈ P \ D,
      y ∈ C (insert x D) → x ∈ C (insert y D) := by
    intro D hd x hx y hy yx
    by_cases ne : x=y
    · subst x; exact yx
    have yh : y ∈ P \ insert x D := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
      by simp [Ne.symm ne,(mem_sdiff.mp hy).2]⟩
    have xh : x ∈ P \ insert y D := mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
      by simp [ne,(mem_sdiff.mp hx).2]⟩
    have h := (tr _ (five hd hx)).2.2.2 y yh
    have g := (tr _ (five hd hy)).2.2.2 x xh
    rw [insert_comm y x,if_pos yx] at h
    by_contra fail
    rw [if_neg fail] at g
    omega
  have agree := coherent (C := C) (P := P) (fun T h =>
    ⟨(tr T h).1,(tr T h).2.1,(tr T h).2.2.1⟩) symm (by
      convert few using 1
      congr 1
      ext a
      simp only [mem_filter])
  let extra := (powersetCard 5 P).image fun T => insert (0 : Fin 45) (C T)
  refine ⟨B ∪ extra,?_,?_⟩
  · intro b hb
    rcases mem_union.mp hb with h|h
    · exact (old b h).2
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    have t := tr T ht
    rw [card_insert_of_notMem (fun h => no (t.2.1 h)),t.2.2.1]
  intro X size
  obtain ⟨x,hx,choice⟩ : ∃ x ∈ X, (0 : Fin 45) ∈ X → x = 0 := by
    by_cases e : (0 : Fin 45) ∈ X
    · exact ⟨0,e,fun _ => rfl⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
    exact ⟨x,hx,fun h => (e h).elim⟩
  let T := X.erase x
  have tp : T ⊆ P := by
    intro z hz
    obtain ⟨ne,hz⟩ := mem_erase.mp hz
    rw [hp]
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact ne (choice hz).symm
  have ht : T ∈ powersetCard 5 P := mem_powersetCard.mpr
    ⟨tp,by unfold T; rw [card_erase_of_mem hx,size]⟩
  have xt : insert x T = X := insert_erase hx
  have sub : T ⊆ X := erase_subset _ _
  have only (b : Finset (Fin 45)) (hb : b ∈ extra) (s : X ⊆ b) : b = insert 0 (C T) := by
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hb
    have tu : T ⊆ C U := by
      intro z hz
      exact (mem_insert.mp (s (sub hz))).resolve_left (fun e => no (e ▸ tp hz))
    rw [inside agree U T hu ht tu]
  have casesX : (x = 0 ∨ x ∈ C T) ∧ (∀ b ∈ B, ¬ X ⊆ b) ∨
      (x ≠ 0 ∧ x ∉ C T) ∧ ∃! b, b ∈ B ∧ X ⊆ b := by
    by_cases e : x=0
    · exact Or.inl ⟨Or.inl e,fun b hb sb => no ((old b hb).1 (sb (e ▸ hx)))⟩
    have xp : x ∈ P := by simp [hp,e]
    have h := (tr T ht).2.2.2 x (mem_sdiff.mpr ⟨xp,notMem_erase _ _⟩)
    rw [xt] at h
    by_cases c : x ∈ C T
    · rw [if_pos c] at h
      left
      refine ⟨Or.inr c,fun b hb sb => ?_⟩
      have hm : b ∈ B.filter (fun b => X ⊆ b) := mem_filter.mpr ⟨hb,sb⟩
      have := card_pos.mpr ⟨b,hm⟩
      omega
    · rw [if_neg c,add_zero,card_eq_one_iff_existsUnique] at h
      exact Or.inr ⟨⟨e,c⟩,by simpa only [mem_filter] using h⟩
  rcases casesX with ⟨has,none⟩|⟨miss,b,hb,uniq⟩
  · have nb : insert 0 (C T) ∈ extra := mem_image_of_mem _ ht
    refine ⟨_,⟨mem_union_right B nb,?_⟩,?_⟩
    · rw [← xt]
      exact insert_subset (mem_insert.mpr has) ((tr T ht).1.trans (subset_insert _ _))
    · rintro b ⟨hb,sb⟩
      rcases mem_union.mp hb with oldb|newb
      · exact (none b oldb sb).elim
      · exact only b newb sb
  · refine ⟨b,⟨mem_union_left _ hb.1,hb.2⟩,?_⟩
    rintro u ⟨hu,su⟩
    rcases mem_union.mp hu with oldb|newb
    · exact uniq u ⟨oldb,su⟩
    · have hit := su hx
      rw [only u newb su] at hit
      exact (not_or.mpr miss (mem_insert.mp hit)).elim

theorem main : H1 → H2 → type_of% @OMA.S_mse_263131.main := by
  classical
  intro seed improve
  let P := (univ : Finset (Fin 45)).erase 0
  let good := fun (B : Finset (Finset (Fin 45))) (C : Finset (Fin 45) → Finset (Fin 45)) =>
    (∀ b ∈ B, b ⊆ P ∧ b.card = 9) ∧
    ∀ T ∈ powersetCard 5 P, T ⊆ C T ∧ C T ⊆ P ∧ (C T).card = 8 ∧
      ∀ x ∈ P \ T, (B.filter (fun b => insert x T ⊆ b)).card + (if x ∈ C T then 1 else 0) = 1
  let score := fun C : Finset (Fin 45) → Finset (Fin 45) =>
    ((powersetCard 4 P).filter fun D => ∃ x ∈ P \ D, ∃ y ∈ P \ D,
      y ∈ C (insert x D) ∧ C (insert x D) ≠ C (insert y D)).card
  have possible : ∃ n : ℕ, ∃ B C, good B C ∧ score C = n := by
    obtain ⟨B,C,h⟩ := seed
    exact ⟨score C,B,C,h,rfl⟩
  obtain ⟨B,C,h,eq⟩ := Nat.find_spec possible
  have few : score C < 15 := by
    by_contra! many
    obtain ⟨B',C',h',lt⟩ := improve B C h many
    have low := Nat.find_min' possible (m := score C') ⟨B',C',h',rfl⟩
    exact not_lt_of_ge (eq.le.trans low) lt
  exact restore B C P rfl h.1 h.2 few

end OMA.R_mse_263131_R1
