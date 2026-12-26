import OMAStatements.S_mo_317197
import Mathlib

open OMA.S_mo_317197

namespace OMA317197

lemma split_step (Obj : Type u) (S : SplitHomology Obj) (d : ℕ) (X : Obj) :
    ∃ e : @AddEquiv (S.H (d + 1) (S.mulS1 X)) (S.H (d + 1) X × S.H d X)
        (S.instACG (d + 1) (S.mulS1 X)).toAdd
        (@Prod.instAdd _ _ (S.instACG (d + 1) X).toAdd (S.instACG d X).toAdd),
      ∀ x, e x = (S.proj d X x, S.bdry d X x) := by
  letI := S.instACG (d + 1) (S.mulS1 X)
  letI := S.instACG (d + 1) X
  letI := S.instACG d X
  let f : S.H (d + 1) (S.mulS1 X) →+ S.H (d + 1) X × S.H d X :=
    { toFun := fun x => (S.proj d X x, S.bdry d X x)
      map_zero' := by simp [map_zero]
      map_add' := fun x y => by simp [map_add] }
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hp : S.proj d X x = S.proj d X y := congrArg Prod.fst hxy
      have hb : S.bdry d X x = S.bdry d X y := congrArg Prod.snd hxy
      have hsub : S.bdry d X (x - y) = 0 := by rw [map_sub, hb, sub_self]
      obtain ⟨a, ha⟩ := (S.exact d X (x - y)).mp hsub
      have ha0 : a = 0 := by
        have := congrArg (S.proj d X) ha
        rw [S.proj_incl, map_sub, hp, sub_self] at this
        exact this
      rw [ha0, map_zero] at ha
      exact sub_eq_zero.mp ha.symm
    · rintro ⟨a, c⟩
      obtain ⟨b₀, hb₀⟩ := S.bdry_surj d X c
      refine ⟨b₀ + S.incl d X (a - S.proj d X b₀), Prod.ext ?_ ?_⟩
      · change S.proj d X (b₀ + S.incl d X (a - S.proj d X b₀)) = a
        rw [map_add, S.proj_incl]; abel
      · have hbi : S.bdry d X (S.incl d X (a - S.proj d X b₀)) = 0 :=
          (S.exact d X _).mpr ⟨a - S.proj d X b₀, rfl⟩
        change S.bdry d X (b₀ + S.incl d X (a - S.proj d X b₀)) = c
        rw [map_add, hb₀, hbi, add_zero]
  exact ⟨AddEquiv.ofBijective f hbij, fun _ => rfl⟩

lemma binom_zero (Obj : Type u) (S : SplitHomology Obj) (d : ℕ) (X : Obj) :
    Nonempty (@AddEquiv (S.H d X) (BinomSum S 0 d X)
      (S.instACG d X).toAdd (binomSumACG S 0 d X).toAdd) := by
  letI := S.instACG d X
  letI := binomSumACG S 0 d X
  let fwd : S.H d X →+ BinomSum S 0 d X :=
    { toFun := fun x j i =>
        match j with
        | ⟨0, _⟩ => x
        | ⟨m + 1, _⟩ => absurd i.isLt (by simp [Nat.choose_zero_succ])
      map_zero' := by
        funext j i
        cases j with
        | mk jv hj =>
          cases jv with
          | zero => rfl
          | succ m => exact absurd i.isLt (by simp [Nat.choose_zero_succ])
      map_add' := fun x y => by
        funext j i
        cases j with
        | mk jv hj =>
          cases jv with
          | zero => rfl
          | succ m => exact absurd i.isLt (by simp [Nat.choose_zero_succ]) }
  let inv : BinomSum S 0 d X → S.H d X := fun f => f ⟨0, Nat.succ_pos d⟩ ⟨0, by simp⟩
  refine ⟨{ toFun := fwd, invFun := inv, map_add' := fwd.map_add', left_inv := fun _ => rfl, right_inv := fun f => ?_ }⟩
  funext j i
  cases j with
  | mk jv hj =>
    cases jv with
    | zero =>
      have hi : i = ⟨0, by simp⟩ := Fin.ext (by
        have := i.isLt; simp at this; exact this)
      subst hi; rfl
    | succ m => exact absurd i.isLt (by simp [Nat.choose_zero_succ])

lemma binom_succ_zero (Obj : Type u) (S : SplitHomology Obj) (k : ℕ) (X : Obj) :
    Nonempty (@AddEquiv (BinomSum S k 0 X) (BinomSum S (k + 1) 0 X)
      (binomSumACG S k 0 X).toAdd (binomSumACG S (k + 1) 0 X).toAdd) := by
  letI := binomSumACG S k 0 X
  letI := binomSumACG S (k + 1) 0 X
  let e : BinomSum S k 0 X ≃+ BinomSum S (k + 1) 0 X :=
    { toFun := fun f j i =>
        match j with
        | ⟨0, _⟩ => f ⟨0, Nat.succ_pos 0⟩ ⟨0, by simp⟩
      invFun := fun g j i =>
        match j with
        | ⟨0, _⟩ => g ⟨0, Nat.succ_pos 0⟩ ⟨0, by simp⟩
      left_inv := fun f => by
        funext j i
        cases j with
        | mk jv hj =>
          have hj0 : jv = 0 := by omega
          subst hj0
          have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; exact this)
          subst hi; rfl
      right_inv := fun g => by
        funext j i
        cases j with
        | mk jv hj =>
          have hj0 : jv = 0 := by omega
          subst hj0
          have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; exact this)
          subst hi; rfl
      map_add' := fun f₁ f₂ => by
        funext j i
        cases j with
        | mk jv hj =>
          have hj0 : jv = 0 := by omega
          subst hj0; rfl }
  exact ⟨e⟩

lemma binom_succ_succ (Obj : Type u) (S : SplitHomology Obj) (k d : ℕ) (X : Obj) :
    Nonempty (@AddEquiv (BinomSum S k (d + 1) X × BinomSum S k d X) (BinomSum S (k + 1) (d + 1) X)
      (@Prod.instAdd _ _ (binomSumACG S k (d + 1) X).toAdd (binomSumACG S k d X).toAdd)
      (binomSumACG S (k + 1) (d + 1) X).toAdd) := by
  letI := binomSumACG S k (d + 1) X
  letI := binomSumACG S k d X
  letI := binomSumACG S (k + 1) (d + 1) X
  let fwd : BinomSum S k (d + 1) X × BinomSum S k d X → BinomSum S (k + 1) (d + 1) X :=
    fun ⟨f, g⟩ j =>
      Fin.cases
        (fun _ => f ⟨0, Nat.succ_pos _⟩ ⟨0, by simp⟩)
        (fun m i =>
          if hi : i.1 < k.choose m.1 then
            cast (congrArg (fun t => S.H t X) (show d - m.1 = d + 1 - m.succ.1 by simp [Fin.val_succ]))
              (g m ⟨i.1, hi⟩)
          else
            f m.succ ⟨i.1 - k.choose m.1, by
              have hlt : i.1 < (k + 1).choose (m.1 + 1) := i.isLt
              have hc : (k + 1).choose (m.1 + 1) = k.choose m.1 + k.choose (m.1 + 1) :=
                Nat.choose_succ_succ k m.1
              exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) (hc ▸ hlt)⟩)
        j
  let inv : BinomSum S (k + 1) (d + 1) X → BinomSum S k (d + 1) X × BinomSum S k d X :=
    fun h =>
      (fun j =>
        Fin.cases
          (fun _ => h ⟨0, Nat.succ_pos _⟩ ⟨0, by simp⟩)
          (fun m i =>
            h m.succ ⟨k.choose m.1 + i.1, by
              have hlt : i.1 < k.choose (m.1 + 1) := i.isLt
              have hc : (k + 1).choose (m.1 + 1) = k.choose m.1 + k.choose (m.1 + 1) :=
                Nat.choose_succ_succ k m.1
              change k.choose m.1 + i.1 < (k + 1).choose (m.1 + 1)
              omega⟩)
          j,
       fun j i =>
        cast (congrArg (fun t => S.H t X) (show d + 1 - j.succ.1 = d - j.1 by simp [Fin.val_succ]))
          (h j.succ ⟨i.1, by
            have hlt : i.1 < k.choose j.1 := i.isLt
            have hc : (k + 1).choose (j.1 + 1) = k.choose j.1 + k.choose (j.1 + 1) :=
              Nat.choose_succ_succ k j.1
            change i.1 < (k + 1).choose (j.1 + 1)
            omega⟩))
  refine ⟨{ toFun := fwd, invFun := inv, left_inv := ?_, right_inv := ?_, map_add' := ?_ }⟩
  · rintro ⟨f, g⟩
    apply Prod.ext
    · funext j
      refine Fin.cases ?_ ?_ j
      · funext i
        have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; exact this)
        subst hi; rfl
      · intro m; funext i
        change (if hi : k.choose m.1 + i.1 < k.choose m.1 then _ else f m.succ ⟨k.choose m.1 + i.1 - k.choose m.1, _⟩) = f m.succ i
        rw [dif_neg (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
    · funext j i
      change cast _ (if hi : i.1 < k.choose j.1 then cast _ (g j ⟨i.1, hi⟩) else _) = g j i
      rw [dif_pos i.isLt, cast_cast, cast_eq]
  · intro h
    funext j
    refine Fin.cases ?_ ?_ j
    · funext i
      have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; exact this)
      subst hi; rfl
    · intro m; funext i
      change (if hi : i.1 < k.choose m.1 then cast _ (cast _ (h m.succ ⟨i.1, _⟩)) else h m.succ ⟨k.choose m.1 + (i.1 - k.choose m.1), _⟩) = h m.succ i
      split_ifs with hi
      · rw [cast_cast, cast_eq]
      · congr 1; apply Fin.ext; dsimp only; omega
  · rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩
    funext j
    refine Fin.cases (funext fun _ => rfl) (fun m => funext fun i => ?_) j
    letI := S.instACG (d - m.1) X
    letI := S.instACG (d + 1 - m.succ.1) X
    change (if hi : i.1 < k.choose m.1 then cast _ (g₁ m ⟨i.1, hi⟩ + g₂ m ⟨i.1, hi⟩) else f₁ m.succ ⟨i.1 - k.choose m.1, _⟩ + f₂ m.succ ⟨i.1 - k.choose m.1, _⟩) =
      (if hi : i.1 < k.choose m.1 then cast _ (g₁ m ⟨i.1, hi⟩) else f₁ m.succ ⟨i.1 - k.choose m.1, _⟩) +
      (if hi : i.1 < k.choose m.1 then cast _ (g₂ m ⟨i.1, hi⟩) else f₂ m.succ ⟨i.1 - k.choose m.1, _⟩)
    split_ifs with hi
    · have hcast_add : ∀ {s t : ℕ} (heq : s = t) (a b : S.H s X),
          letI := S.instACG s X; letI := S.instACG t X
          cast (congrArg (fun u => S.H u X) heq) (a + b) =
            cast (congrArg (fun u => S.H u X) heq) a + cast (congrArg (fun u => S.H u X) heq) b := by
        intro s t heq a b; subst heq; rfl
      exact hcast_add (show d - m.1 = d + 1 - m.succ.1 by simp [Fin.val_succ]) _ _
    · rfl

lemma binom_decomp' (Obj : Type u) (S : SplitHomology Obj) (k d : ℕ) (X : Obj) :
    Nonempty (@AddEquiv (S.H d (S.mulS1^[k] X)) (BinomSum S k d X)
      (S.instACG d (S.mulS1^[k] X)).toAdd (binomSumACG S k d X).toAdd) := by
  induction k generalizing d with
  | zero => exact binom_zero Obj S d X
  | succ k ih =>
    have hiter : S.mulS1^[k + 1] X = S.mulS1 (S.mulS1^[k] X) :=
      Function.iterate_succ_apply' S.mulS1 k X
    rw [hiter]
    cases d with
    | zero =>
      letI := S.instACG 0 (S.mulS1^[k] X)
      letI := S.instACG 0 (S.mulS1 (S.mulS1^[k] X))
      letI := binomSumACG S k 0 X
      letI := binomSumACG S (k + 1) 0 X
      let e0 := (S.zeroEquiv (S.mulS1^[k] X)).symm
      obtain ⟨e1⟩ := ih 0
      obtain ⟨e2⟩ := binom_succ_zero Obj S k X
      exact ⟨(e0.trans e1).trans e2⟩
    | succ d =>
      letI := S.instACG (d + 1) (S.mulS1^[k] X)
      letI := S.instACG d (S.mulS1^[k] X)
      letI := S.instACG (d + 1) (S.mulS1 (S.mulS1^[k] X))
      letI := binomSumACG S k (d + 1) X
      letI := binomSumACG S k d X
      letI := binomSumACG S (k + 1) (d + 1) X
      obtain ⟨e0, _⟩ := split_step Obj S d (S.mulS1^[k] X)
      obtain ⟨e1⟩ := ih (d + 1)
      obtain ⟨e2⟩ := ih d
      obtain ⟨e3⟩ := binom_succ_succ Obj S k d X
      let eProd : (S.H (d + 1) (S.mulS1^[k] X) × S.H d (S.mulS1^[k] X)) ≃+
          (BinomSum S k (d + 1) X × BinomSum S k d X) :=
        AddEquiv.prodCongr e1 e2
      exact ⟨((e0.trans eProd).trans e3)⟩

lemma sum_choose_eq (k d : ℕ) (hk : k ≤ d) : ∑ j : Fin (d + 1), k.choose j.1 = 2 ^ k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => k.choose j)]
  have hsub : ∑ j ∈ Finset.range (d + 1), k.choose j = ∑ j ∈ Finset.range (k + 1), k.choose j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hnot
    rw [Finset.mem_range] at hnot
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hsub, Nat.sum_range_choose]

lemma torus_model :
    ∃ S : SplitHomology.{0} ℕ, S.mulS1 = (· + 1) ∧ ∀ d k, S.H d k = (Fin (k.choose d) → ℤ) := by
  let S : SplitHomology.{0} ℕ :=
    { H := fun d k => Fin (k.choose d) → ℤ
      instACG := fun _ _ => inferInstance
      mulS1 := (· + 1)
      zeroEquiv := fun k =>
        { toFun := fun f _ => f ⟨0, by simp⟩
          invFun := fun g _ => g ⟨0, by simp⟩
          left_inv := fun f => by
            funext i; have : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; exact this)
            subst this; rfl
          right_inv := fun g => by
            funext i; have : i = ⟨0, by simp⟩ := Fin.ext (by have := i.isLt; simp at this; exact this)
            subst this; rfl
          map_add' := fun _ _ => rfl }
      incl := fun d k =>
        { toFun := fun f i =>
            if hi : i.1 < k.choose (d + 1) then f ⟨i.1, hi⟩ else 0
          map_zero' := by funext i; split_ifs <;> rfl
          map_add' := fun f g => by
            funext i
            change (if hi : i.1 < k.choose (d + 1) then (f + g) ⟨i.1, hi⟩ else 0) =
              (if hi : i.1 < k.choose (d + 1) then f ⟨i.1, hi⟩ else 0) +
              (if hi : i.1 < k.choose (d + 1) then g ⟨i.1, hi⟩ else 0)
            by_cases hi : i.1 < k.choose (d + 1) <;> simp [hi] }
      proj := fun d k =>
        { toFun := fun f i => f ⟨i.1, by
            have hc : (k + 1).choose (d + 1) = k.choose d + k.choose (d + 1) := Nat.choose_succ_succ k d
            omega⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      bdry := fun d k =>
        { toFun := fun f i => f ⟨k.choose (d + 1) + i.1, by
            have hc : (k + 1).choose (d + 1) = k.choose d + k.choose (d + 1) := Nat.choose_succ_succ k d
            omega⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      proj_incl := fun d k f => by
        funext i; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_pos i.isLt]
      bdry_surj := fun d k g =>
        ⟨fun i =>
          if hi : i.1 < k.choose (d + 1) then 0
          else g ⟨i.1 - k.choose (d + 1), by
            have hlt : i.1 < (k + 1).choose (d + 1) := i.isLt
            have hc : (k + 1).choose (d + 1) = k.choose d + k.choose (d + 1) := Nat.choose_succ_succ k d
            omega⟩,
         by
          funext i
          change (if hi : k.choose (d + 1) + i.1 < k.choose (d + 1) then (0 : ℤ)
            else g ⟨k.choose (d + 1) + i.1 - k.choose (d + 1), _⟩) = g i
          rw [dif_neg (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega⟩
      exact := fun d k x => by
        constructor
        · intro hx
          refine ⟨fun i => x ⟨i.1, by
            have hc : (k + 1).choose (d + 1) = k.choose d + k.choose (d + 1) := Nat.choose_succ_succ k d
            omega⟩, ?_⟩
          funext i
          change (if hi : i.1 < k.choose (d + 1) then x ⟨i.1, _⟩ else 0) = x i
          split_ifs with hi
          · rfl
          · have hlt : i.1 < (k + 1).choose (d + 1) := i.isLt
            have hc : (k + 1).choose (d + 1) = k.choose d + k.choose (d + 1) := Nat.choose_succ_succ k d
            have hval := congrFun hx ⟨i.1 - k.choose (d + 1), by omega⟩
            change x ⟨k.choose (d + 1) + (i.1 - k.choose (d + 1)), _⟩ = 0 at hval
            have hidx : (⟨k.choose (d + 1) + (i.1 - k.choose (d + 1)), by omega⟩ : Fin ((k + 1).choose (d + 1))) = i :=
              Fin.ext (by dsimp only; omega)
            rw [hidx] at hval
            exact hval.symm
        · rintro ⟨a, rfl⟩
          funext i
          change (if hi : k.choose (d + 1) + i.1 < k.choose (d + 1) then a ⟨_, hi⟩ else 0) = 0
          rw [dif_neg (by omega)] }
  exact ⟨S, rfl, fun _ _ => rfl⟩

end OMA317197

theorem OMA.solution : type_of% @OMA.S_mo_317197.main :=
  ⟨OMA317197.split_step, OMA317197.binom_decomp', OMA317197.sum_choose_eq, OMA317197.torus_model⟩
