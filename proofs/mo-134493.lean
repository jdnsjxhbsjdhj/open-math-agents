import OMAStatements.S_mo_134493
import Mathlib

open OMA.S_mo_134493 Matrix

namespace OMA_Helpers

variable {G L : Type} [Group G] [Group L] {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

open Module.End

lemma scalar (V : L →* unitaryGroup (Fin n) ℂ) (hn : 1 ≤ n)
    (hi : IsIrreducibleRep V) (M : Mat n)
    (hc : ∀ l, (V l).val * M = M * (V l).val) : ∃ c : ℂ, M = c • (1 : Mat n) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨c,hc'⟩ := exists_eigenvalue (toLin' M)
  have ht := (hi (eigenspace (toLin' M) c) (by
    intro l v hv
    rw [mem_eigenspace_iff,toLin'_apply] at hv ⊢
    rw [mulVec_mulVec,← hc,← mulVec_mulVec,hv,mulVec_smul])).resolve_left
      (hasEigenvalue_iff.mp hc')
  refine ⟨c,toLin'.injective ?_⟩
  apply LinearMap.ext
  intro v
  have hv : v ∈ eigenspace (toLin' M) c := by rw [ht]; trivial
  rw [mem_eigenspace_iff] at hv
  rw [hv,toLin'_apply,smul_mulVec,one_mulVec]

lemma abel (V : L →* unitaryGroup (Fin n) ℂ) (hn : 1 ≤ n)
    (h : ∀ l k : L, l*k = k*l) (hi : IsIrreducibleRep V) : n = 1 := by
  have allM (M : Mat n) := scalar V hn hi M (by
    intro l
    obtain ⟨c,he⟩ := scalar V hn hi (V l).val (by
      intro k
      exact congrArg Subtype.val (show V k * V l = V l * V k by rw [← map_mul,h,map_mul]))
    rw [he,smul_mul,Matrix.mul_smul,one_mul,mul_one])
  by_contra hn'
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  obtain ⟨c,he⟩ := allM (single i j 1)
  simpa [Matrix.one_apply,ne] using congrArg (fun M : Mat n => M i j) he

lemma leftU (U : unitaryGroup (Fin n) ℂ) : U.valᴴ * U.val = 1 := U.property.1

lemma rightU (U : unitaryGroup (Fin n) ℂ) : U.val * U.valᴴ = 1 := U.property.2

variable [DecidableEq G]

lemma energy (S : Finset G) (A : G → Mat n) (hu : IsUnitaryQCA (fullNeighborhood S) A)
    (c : ℂ) (hc : A 1 = c • (1 : Mat n)) (i : Fin n) :
    ‖c‖ ^ 2 + ∑ h ∈ (fullNeighborhood S).erase 1, ∑ j, ‖A h j i‖ ^ 2 = 1 := by
  have he := hu.1
  rw [← Finset.add_sum_erase _ _ (show (1:G) ∈ fullNeighborhood S by simp [fullNeighborhood]),
    hc,conjTranspose_smul,smul_mul,Matrix.mul_smul,conjTranspose_one,one_mul,smul_smul] at he
  have e := congrArg (fun M : Mat n => M i i) he
  apply Complex.ofReal_injective
  push_cast
  simpa [Matrix.sum_apply,Matrix.mul_apply,Complex.conj_mul'] using e

lemma bounds (S : Finset G) (act : L →* MulAut G) (V : L →* unitaryGroup (Fin n) ℂ)
    (A : G → Mat n) (hn : 1 ≤ n) (hi : IsIrreducibleRep V) (ha : IsCovariant act V A)
    (hu : IsUnitaryQCA (fullNeighborhood S) A) :
    ∃ c : ℂ, A 1 = c • (1 : Mat n) ∧ ‖c‖ ≤ 1 := by
  obtain ⟨c,hc⟩ := scalar V hn hi (A 1) (by
    intro l
    have e := ha l 1
    rw [map_one] at e
    simpa only [Matrix.mul_assoc,leftU,Matrix.mul_one] using
      (congrArg (fun M => M * (V l).val) e).symm)
  refine ⟨c,hc,?_⟩
  have he := energy S A hu c hc ⟨0,hn⟩
  have h := (le_add_of_nonneg_right (by positivity)).trans he.le
  nlinarith

lemma disj (S : Finset G) (ho : 1 ∉ S) : Disjoint (S ∪ S.image (·⁻¹)) {1} := by
  simp [Finset.disjoint_singleton_right,ho]

lemma conservation (S : Finset G) (act : L →* MulAut G) (V : L →* unitaryGroup (Fin n) ℂ)
    (A : G → Mat n) (a : G) (hs : ValidIQCASetup S act) (ha : a ∈ S)
    (hc : IsCovariant act V A) (hu : IsUnitaryQCA (fullNeighborhood S) A) :
    (∀ h ∈ S, ((A h)ᴴ * A h).trace = ((A a)ᴴ * A a).trace) ∧
    (∀ h ∈ S.image (·⁻¹), ((A h)ᴴ * A h).trace = ((A a⁻¹)ᴴ * A a⁻¹).trace) ∧
    ((S.card : ℂ) * (((A a)ᴴ * A a).trace + ((A a⁻¹)ᴴ * A a⁻¹).trace) +
      ((A 1)ᴴ * A 1).trace = (n : ℂ)) ∧
    (∀ c : ℂ, A 1 = c • (1 : Mat n) → ‖c‖ = 1 →
      ∀ h ∈ S ∪ S.image (·⁻¹), A h = 0) := by
  have tr (l : L) (g : G) : ((A (act l g))ᴴ * A (act l g)).trace = ((A g)ᴴ * A g).trace := by
    rw [hc,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V l).valᴴ,leftU,Matrix.one_mul,trace_mul_comm]
    simp only [Matrix.mul_assoc,leftU,Matrix.mul_one]
  have p (h) (hh : h ∈ S) : ((A h)ᴴ * A h).trace = ((A a)ᴴ * A a).trace := by
    obtain ⟨l,rfl⟩ := hs.2.2.2 a ha h hh
    exact tr l a
  have m (h) (hh : h ∈ S.image (·⁻¹)) :
      ((A h)ᴴ * A h).trace = ((A a⁻¹)ᴴ * A a⁻¹).trace := by
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨l,rfl⟩ := hs.2.2.2 a ha g hg
    rw [← map_inv]
    exact tr l _
  refine ⟨p,m,?_,?_⟩
  · have e := congrArg Matrix.trace hu.1
    rw [trace_sum,trace_one,fullNeighborhood,Finset.sum_union (disj S hs.1),
      Finset.sum_union hs.2.1,Finset.sum_singleton,
      Finset.sum_congr rfl p,Finset.sum_congr rfl m,Finset.sum_const,Finset.sum_const,
      Finset.card_image_of_injective _ inv_injective,nsmul_eq_mul,nsmul_eq_mul,← mul_add] at e
    simpa using e
  · intro c h1 h2 h hh
    ext j i
    have e := energy S A hu c h1 i
    rw [h2,one_pow,add_eq_left] at e
    have hm : h ∈ (fullNeighborhood S).erase 1 :=
      Finset.mem_erase.mpr ⟨fun he => Finset.disjoint_left.mp (disj S hs.1) hh (by simp [he]),
        Finset.mem_union_left _ hh⟩
    have z := (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp e h hm
    simpa using (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp z j (Finset.mem_univ _)

omit [DecidableEq G] in
lemma back (act : L →* MulAut G) (l : L) (g : G) : act l⁻¹ (act l g) = g := by
  rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]

lemma orbit (S : Finset G) (act : L →* MulAut G) (V : L →* unitaryGroup (Fin n) ℂ)
    (a : G) (M : Mat n) (hs : ValidIQCASetup S act) (ha : a ∈ S)
    (hm : ∀ l, act l a = a → (V l).val * M = M * (V l).val) :
    ∃ F : G → Mat n, IsCovariant act V F ∧ F a = M ∧ ∀ g, g ∉ S → F g = 0 := by
  let C := fun (l : L) (X : Mat n) => (V l).val * X * (V l).valᴴ
  have cm (l k : L) (X : Mat n) : C (l*k) X = C l (C k X) := by
    unfold C
    rw [map_mul]
    change ((V l).val * (V k).val) * X * ((V l).val * (V k).val)ᴴ = _
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  have same (k l : L) (he : act k a = act l a) : C k M = C l M := by
    have e : act (l⁻¹*k) a = a := by rw [map_mul,MulAut.mul_apply,he,back]
    have u : C (l⁻¹*k) M = M := by
      unfold C
      rw [hm _ e,Matrix.mul_assoc,rightU,Matrix.mul_one]
    have w := cm l (l⁻¹*k) M
    rwa [mul_inv_cancel_left,u] at w
  let F := fun g : G => if h : g ∈ S then C (hs.2.2.2 a ha g h).choose M else 0
  have val (l : L) : F (act l a) = C l M := by
    dsimp [F]
    rw [dif_pos (hs.2.2.1 l a ha)]
    exact same _ _ (hs.2.2.2 a ha _ (hs.2.2.1 l a ha)).choose_spec
  have zero (g) (hg : g ∉ S) : F g = 0 := dif_neg hg
  refine ⟨F,?_,by simpa [C] using val 1,zero⟩
  intro l g
  by_cases hg : g ∈ S
  · obtain ⟨k,rfl⟩ := hs.2.2.2 a ha g hg
    rw [← MulAut.mul_apply,← map_mul,val,val,cm]
  · have hn : act l g ∉ S := fun h => hg (by simpa only [back] using hs.2.2.1 l⁻¹ _ h)
    rw [zero _ hn,zero _ hg,Matrix.mul_zero,Matrix.zero_mul]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_134493.main := by
  refine ⟨fun V hn h hi => abel V hn h hi, ?_, ?_, ?_, ?_⟩
  · intro G L _ _ _ n
    exact bounds
  · intro G L _ _ _ n
    exact conservation
  · intro G L _ _ _ n S act V a B P N hs ha hb hm
    obtain ⟨F,hF,f,z⟩ := orbit S act V a P hs ha fun l h => (hm l h).1
    obtain ⟨H,hH,k,w⟩ := orbit S act V a N hs ha fun l h => (hm l h).2
    let A := fun g : G => if g = 1 then B else F g + H g⁻¹
    have ne : a ≠ 1 := fun e => hs.1 (e ▸ ha)
    have ni : a⁻¹ ∉ S := fun h =>
      Finset.disjoint_left.mp hs.2.1 h (Finset.mem_image_of_mem _ ha)
    have cv : IsCovariant act V A := by
      intro l g
      by_cases hg : g = 1
      · subst g
        simp only [A,map_one,if_true,hb,Matrix.mul_assoc,rightU,Matrix.mul_one]
      · simp only [A,map_eq_one_iff _ (act l).injective,hg,if_false,← map_inv,hF l,hH l,
          Matrix.mul_add,Matrix.add_mul]
    have out (g) (hg : g ∉ fullNeighborhood S) : A g = 0 := by
      simp only [fullNeighborhood,Finset.mem_union,Finset.mem_singleton,not_or] at hg
      have u : g⁻¹ ∉ S := fun h => hg.1.2 (Finset.mem_image.mpr ⟨_,h,inv_inv g⟩)
      simp [A,hg.2,z g hg.1.1,w _ u]
    have v : A a = P := by simp [A,ne,f,w _ ni]
    have t : A a⁻¹ = N := by simp [A,ne,k,z _ ni]
    refine ⟨A,⟨cv,out,by simp [A],v,t⟩,?_⟩
    rintro D ⟨cd,od,b,d,e⟩
    funext g
    by_cases hg : g ∈ fullNeighborhood S
    · simp only [fullNeighborhood,Finset.mem_union,Finset.mem_singleton] at hg
      rcases hg with (hg|hg)|rfl
      · obtain ⟨l,rfl⟩ := hs.2.2.2 a ha g hg
        rw [cd,cv,d,v]
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨l,rfl⟩ := hs.2.2.2 a ha x hx
        rw [← map_inv,cd,cv,e,t]
      · simp [A,b]
    rw [od _ hg,out _ hg]
  · intro G L _ _ _ S act hn ho hd hp
    let e : Fin S.card ≃ ↥S := (Finset.equivFin S).symm
    let f := fun i => (e i).val
    have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
    let U := fun l : L => Matrix.of fun i j : Fin S.card =>
      if f i = act l (f j) then (1:ℂ) else 0
    have entry (l : L) (i j) : U l i j = if f i = act l (f j) then 1 else 0 := rfl
    have one : U 1 = 1 := by
      ext i j
      simp [entry,inj.eq_iff,Matrix.one_apply]
    have mul (l k : L) : U (l*k) = U l * U k := by
      ext i j
      let r := e.symm ⟨act k (f j),hp k _ (e j).property⟩
      have fr : f r = act k (f j) := by simp [f,r]
      rw [Matrix.mul_apply,Finset.sum_eq_single r]
      · simp [entry,fr,map_mul,MulAut.mul_apply]
      · intro b _ hb
        have h : f b ≠ act k (f j) := by rw [← fr]; exact inj.ne hb
        simp [entry,h]
      · simp
    have adj (l : L) : (U l)ᴴ = U l⁻¹ := by
      ext i j
      have eq : f j = act l (f i) ↔ f i = act l⁻¹ (f j) := by
        constructor
        · intro h; rw [h,back]
        · intro h; rw [h,← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]
      simp [entry,eq]
    let V : L →* unitaryGroup (Fin S.card) ℂ :=
      { toFun := fun l => ⟨U l,show (U l)ᴴ * U l = 1 ∧ U l * (U l)ᴴ = 1 by
          rw [adj,← mul,← mul,inv_mul_cancel,mul_inv_cancel,one]; exact ⟨rfl,rfl⟩⟩
        map_one' := Subtype.ext one
        map_mul' := fun l k => Subtype.ext (mul l k) }
    let A := fun g : G => diagonal fun i => if f i = g then (1:ℂ) else 0
    have self (g) : (A g)ᴴ = A g := by
      ext i j
      by_cases h : i = j <;> simp [A,h,Ne.symm]
    have proj (g) : A g * A g = A g := by
      unfold A
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      split <;> simp
    have orth (g h : G) (ne : g ≠ h) : A g * A h = 0 := by
      unfold A
      rw [diagonal_mul_diagonal]
      ext i j
      simp only [diagonal_apply,Matrix.zero_apply]
      split_ifs <;> simp_all only [mul_zero,zero_mul]
    have total : ∑ g ∈ fullNeighborhood S, A g = 1 := by
      ext i j
      have hi : f i ∈ fullNeighborhood S :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (e i).property)
      by_cases h : i = j
      · simp [Matrix.sum_apply,A,h,Matrix.one_apply,show f j ∈ fullNeighborhood S by rwa [← h]]
      · simp [Matrix.sum_apply,A,h]
    refine ⟨V,A,⟨by simp only [self,proj,total],by simp only [self,proj,total],?_,?_⟩,?_,?_,?_⟩
    · intro x hx
      apply Finset.sum_eq_zero
      intro g _
      apply Finset.sum_eq_zero
      intro h _
      split
      · exact (congrArg (fun M => M * A h) (self g)).trans
          (orth g h (by rintro rfl; rename_i he; exact hx (by simpa using he.symm)))
      · rfl
    · intro x hx
      apply Finset.sum_eq_zero
      intro g _
      apply Finset.sum_eq_zero
      intro h _
      split
      · rw [self,orth g h (by rintro rfl; rename_i he; exact hx (by simpa using he.symm))]
      · rfl
    · intro l g
      have comm : U l * A g = A (act l g) * U l := by
        ext i j
        simp only [A,mul_diagonal,diagonal_mul,entry]
        by_cases h : f i = act l (f j)
        · simp [h,(act l).injective.eq_iff]
        · simp [h]
      change _ = U l * A g * (U l)ᴴ
      rw [comm,Matrix.mul_assoc,adj,← mul,mul_inv_cancel,one,Matrix.mul_one]
    · intro g hg
      have ne (i) : f i ≠ g := fun h => hg (h ▸ (show f i ∈ S from (e i).property))
      ext i j
      simp [A,diagonal_apply,ne]
    · intro g hg hz
      let i := e.symm ⟨g,hg⟩
      have hi : f i = g := by simp [f,i]
      simpa [A,hi] using congrArg (fun M : Mat S.card => M i i) hz
