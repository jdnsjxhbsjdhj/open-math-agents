import OMAStatements.S_mo_417051

/-!
# MathOverflow 417051: Projective Determinacy Refutes `ξ = ω₁`

Source: https://mathoverflow.net/questions/417051
-/

namespace OMA.P_mo_417051

open OMA.S_mo_417051
open Classical
open Function (update update_of_ne update_self update_idem update_comm)
open List (getElem_append_left getElem_append_right length_append getD_eq_getElem
  append_assoc ext_getElem)
open Option (bind_eq_some_iff map_eq_some_iff)
open Finset (mem_insert_of_mem mem_insert_self notMem_empty)
open Nat (lt_succ_iff_lt_or_eq lt_succ_of_lt zero_lt_succ lt_succ_self succ_lt_succ
  exists_eq_succ_of_ne_zero)
open Set (mem_ofPred_eq mem_iInter)

private lemma uNe {β : Type*} {a b : ℕ} (h : b ≠ a) (v : β) (f : ℕ → β) :
    update f a v b = f b := update_of_ne (f := f) h v

/-! ### Section 1: Cantor pairing, list coding, Baire topology, Banach--Mazur, and E₀ 0-1 law -/
def cPair (a b : ℕ) : ℕ := (a + b) * (a + b + 1) / 2 + a
lemma cPair_two_mul (a b : ℕ) : 2 * cPair a b = (a + b) * (a + b + 1) + 2 * a := by
  unfold cPair; have hev : 2 ∣ (a + b) * (a + b + 1) := Nat.even_mul_succ_self (a + b) |>.two_dvd
  have h1 : 2 * ((a + b) * (a + b + 1) / 2) = (a + b) * (a + b + 1) := Nat.mul_div_cancel' hev
  omega
lemma cPair_eq_iff (a b z : ℕ) : cPair a b = z ↔ 2 * z = (a + b) * (a + b + 1) + 2 * a := by
  have h := cPair_two_mul a b; omega
lemma cPair_inj {a₁ b₁ a₂ b₂ : ℕ} (h : cPair a₁ b₁ = cPair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := cPair_two_mul a₁ b₁; have h2 := cPair_two_mul a₂ b₂
  have heq : (a₁ + b₁) * (a₁ + b₁ + 1) + 2 * a₁ = (a₂ + b₂) * (a₂ + b₂ + 1) + 2 * a₂ := by omega
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : a₁ + b₁ + 1 ≤ a₂ + b₂ := hlt
      have hm : (a₁ + b₁ + 1) * (a₁ + b₁ + 2) ≤ (a₂ + b₂) * (a₂ + b₂ + 1) :=
        Nat.mul_le_mul hle (by omega)
      nlinarith
    · have hle : a₂ + b₂ + 1 ≤ a₁ + b₁ := hgt
      have hm : (a₂ + b₂ + 1) * (a₂ + b₂ + 2) ≤ (a₁ + b₁) * (a₁ + b₁ + 1) :=
        Nat.mul_le_mul hle (by omega)
      nlinarith
  rw [hsum] at heq; omega
def cUnpA (z : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | s + 1 =>
    if s * (s + 1) ≤ 2 * z then
      let a := (2 * z - s * (s + 1)) / 2
      (a, s - a)
    else cUnpA z s
def cUnp (z : ℕ) : ℕ × ℕ := cUnpA z (2 * z + 1)
lemma cUnpA_spec (z : ℕ) :
    ∀ k, 2 * z < k * (k + 1) → cPair (cUnpA z k).1 (cUnpA z k).2 = z := by
  intro k hk
  induction k with
  | zero => omega
  | succ s ih =>
    simp only [cUnpA]
    split_ifs with hle
    · rw [cPair_eq_iff]; have hev : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
      have hdvd : 2 ∣ 2 * z - s * (s + 1) := by
        rcases hev with ⟨m, hm⟩; refine ⟨z - m, ?_⟩; omega
      have ha2 : 2 * ((2 * z - s * (s + 1)) / 2) = 2 * z - s * (s + 1) := Nat.mul_div_cancel' hdvd
      have has : (2 * z - s * (s + 1)) / 2 ≤ s := by
        have hring : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * s + 2 := by ring
        omega
      have hsum : (2 * z - s * (s + 1)) / 2 + (s - (2 * z - s * (s + 1)) / 2) = s := by omega
      rw [hsum]; omega
    · exact ih (by omega)
lemma cP_cUnp (z : ℕ) : cPair (cUnp z).1 (cUnp z).2 = z :=
  cUnpA_spec z (2 * z + 1) (by nlinarith)
lemma cUnp_cP (a b : ℕ) : cUnp (cPair a b) = (a, b) := by
  have h := cPair_inj (cP_cUnp (cPair a b)); exact Prod.ext h.1 h.2
lemma cUnpair_snd_le (z : ℕ) : (cUnp z).2 ≤ z := by
  have h := cPair_two_mul (cUnp z).1 (cUnp z).2; rw [cP_cUnp] at h; nlinarith
def encL : List ℕ → ℕ
  | [] => 0
  | a :: l => cPair a (encL l) + 1
def decL : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    have _ : (cUnp n).2 < n + 1 := Nat.lt_succ_of_le (cUnpair_snd_le n)
    (cUnp n).1 :: decL (cUnp n).2
termination_by n => n
lemma decL_encL (l : List ℕ) : decL (encL l) = l := by
  induction l with
  | nil => simp [encL, decL]
  | cons a t ih =>
    simp [encL, decL, cUnp_cP, ih]
lemma encL_decL (n : ℕ) : encL (decL n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [encL, decL]
    | succ m =>
      have hlt : (cUnp m).2 < m + 1 := Nat.lt_succ_of_le (cUnpair_snd_le m)
      simp [decL, encL, ih _ hlt, cP_cUnp]
def decodeNonempty (n : ℕ) : List ℕ := (cUnp n).1 :: decL (cUnp n).2
lemma decodeNonempty_surj {l : List ℕ} (hl : l ≠ []) : ∃ n, decodeNonempty n = l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a t =>
    exact ⟨cPair a (encL t), by simp [decodeNonempty, cUnp_cP, decL_encL]⟩
def evenB (x : Baire) : Baire := fun n => x (2 * n)
def oddB (x : Baire) : Baire := fun n => x (2 * n + 1)
lemma evenB_interleave (x y : Baire) : evenB (interleave x y) = x := by
  funext n; simp [evenB, interleave]
lemma oddB_interleave (x y : Baire) : oddB (interleave x y) = y := by
  funext n; simp [oddB, interleave]; congr 1; omega
lemma interleave_evenB_oddB (p : Baire) : interleave (evenB p) (oddB p) = p := by
  funext n
  simp only [interleave, evenB, oddB]
  split_ifs with h
  · congr 1; omega
  · congr 1; omega
lemma continuous_evenB : Continuous evenB :=
  continuous_pi fun n => continuous_apply (2 * n)
lemma continuous_oddB : Continuous oddB :=
  continuous_pi fun n => continuous_apply (2 * n + 1)
lemma continuous_interleave_left (c : Baire) : Continuous (fun y => interleave c y) := by
  refine continuous_pi fun n => ?_; dsimp [interleave]
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

/-! #### Baire space cones, comeager/meager sets, and Baire category theorem -/
def takeP (x : Baire) (n : ℕ) : List ℕ := List.ofFn (fun i : Fin n => x i)
@[simp] lemma takePrefix_length (x : Baire) (n : ℕ) : (takeP x n).length = n := by simp [takeP]
@[simp] lemma takePrefix_getElem (x : Baire) (n i : ℕ) (h : i < (takeP x n).length) :
    (takeP x n)[i] = x i := by
  simp [takeP]
def cone (s : List ℕ) : Set Baire := {x : Baire | ∀ i (h : i < s.length), x i = s[i]}
lemma mem_cone_takePrefix (x : Baire) (n : ℕ) : x ∈ cone (takeP x n) := by
  intro i hi; simp [takeP]
lemma cone_nil : cone [] = Set.univ := by ext x; simp [cone]
lemma cone_subset_of_prefix {s t : List ℕ} (h : s <+: t) : cone t ⊆ cone s := by
  rcases h with ⟨u, rfl⟩; intro x hx i hi; have hi' : i < (s ++ u).length := by simp; omega
  simpa [getElem_append_left hi] using hx i hi'
lemma cone_disjoint_or_prefix (s t : List ℕ) :
    Disjoint (cone s) (cone t) ∨ s <+: t ∨ t <+: s := by
  by_cases h : (cone s ∩ cone t).Nonempty
  · rcases h with ⟨x, hxs, hxt⟩; right
    rcases Nat.le_total s.length t.length with hle | hle
    · left; refine ⟨t.drop s.length, ?_⟩
      apply ext_getElem
      · simp; omega
      · intro i hi1 hi2
        by_cases his : i < s.length
        · rw [getElem_append_left his, ← hxs i his, hxt i (by omega)]
        · rw [getElem_append_right (by omega), List.getElem_drop]
          congr 1; omega
    · right; refine ⟨s.drop t.length, ?_⟩
      apply ext_getElem
      · simp; omega
      · intro i hi1 hi2
        by_cases hit : i < t.length
        · rw [getElem_append_left hit, ← hxt i hit, hxs i (by omega)]
        · rw [getElem_append_right (by omega), List.getElem_drop]
          congr 1; omega
  · left; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)
def patch (x : Baire) (s : List ℕ) : Baire :=
  fun n => if h : n < s.length then s[n] else x n
lemma patch_mem_cone (x : Baire) (s : List ℕ) : patch x s ∈ cone s := by
  intro i hi; simp [patch, hi]
lemma cone_nonempty (s : List ℕ) : (cone s).Nonempty := ⟨patch (fun _ => 0) s, patch_mem_cone _ s⟩
lemma isOpen_cone (s : List ℕ) : IsOpen (cone s) := by
  have heq : cone s = ⋂ i : Fin s.length, (fun x : Baire => x i.1) ⁻¹' {s[i.1]} := by
    ext x; simp [cone, Fin.forall_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply i.1)
lemma exists_cone_subset_of_isOpen {U : Set Baire} (hU : IsOpen U) {x : Baire} (hx : x ∈ U) :
    ∃ n : ℕ, cone (takeP x n) ⊆ U := by
  rw [isOpen_pi_iff] at hU; rcases hU x hx with ⟨I, u, hu, hsub⟩
  let N := I.sup id + 1; refine ⟨N, fun y hy => hsub fun i hi => ?_⟩
  have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hyeq : y i = x i := by
    have := hy i (by rw [takePrefix_length]; exact hiN); rwa [takePrefix_getElem] at this
  rw [hyeq]; exact (hu i hi).2
lemma dense_iff_forall_cone {U : Set Baire} :
    Dense U ↔ ∀ s : List ℕ, (U ∩ cone s).Nonempty := by
  constructor
  · intro hU s; rw [Set.inter_comm]
    exact hU.inter_open_nonempty (cone s) (isOpen_cone s) (cone_nonempty s)
  · intro h x; rw [mem_closure_iff]
    intro V hV hxV; rcases exists_cone_subset_of_isOpen hV hxV with ⟨n, hn⟩
    rcases h (takeP x n) with ⟨y, hyU, hyC⟩; exact ⟨y, hn hyC, hyU⟩
def Comeager (A : Set Baire) : Prop :=
  ∃ U : ℕ → Set Baire, (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧ (⋂ n, U n) ⊆ A
def Meager (A : Set Baire) : Prop := Comeager Aᶜ
lemma Comeager.mono {A B : Set Baire} (hA : Comeager A) (hAB : A ⊆ B) : Comeager B := by
  rcases hA with ⟨U, hU, hsub⟩; exact ⟨U, hU, hsub.trans hAB⟩
lemma Meager.mono {A B : Set Baire} (hB : Meager B) (hAB : A ⊆ B) : Meager A :=
  Comeager.mono hB (Set.compl_subset_compl.mpr hAB)
lemma comeager_iInter {A : ℕ → Set Baire} (hA : ∀ n, Comeager (A n)) :
    Comeager (⋂ n, A n) := by
  choose U hU hsub using hA
  refine ⟨fun k => U (cUnp k).1 (cUnp k).2, fun k => hU _ _, ?_⟩; intro x hx
  rw [mem_iInter] at hx ⊢; intro n; apply hsub n; rw [mem_iInter]
  intro m; have := hx (cPair n m); rwa [cUnp_cP] at this
lemma comeager_iInter_countable {ι : Type*} [Countable ι] {A : ι → Set Baire}
    (hA : ∀ i, Comeager (A i)) : Comeager (⋂ i, A i) := by
  by_cases hne : Nonempty ι
  · rcases exists_surjective_nat ι with ⟨f, hf⟩
    refine (comeager_iInter (fun n => hA (f n))).mono ?_; intro x hx
    rw [mem_iInter] at hx ⊢; intro i; rcases hf i with ⟨n, rfl⟩; exact hx n
  · refine ⟨fun _ => Set.univ, fun _ => ⟨isOpen_univ, dense_univ⟩, ?_⟩; intro x _
    rw [mem_iInter]; intro i; exact (hne ⟨i⟩).elim
lemma meager_iUnion_countable {ι : Type*} [Countable ι] {A : ι → Set Baire}
    (hA : ∀ i, Meager (A i)) : Meager (⋃ i, A i) := by
  unfold Meager; rw [Set.compl_iUnion]; exact comeager_iInter_countable hA
lemma Comeager.inter {A B : Set Baire} (hA : Comeager A) (hB : Comeager B) :
    Comeager (A ∩ B) := by
  have h := comeager_iInter (A := fun n => if n = 0 then A else B) (fun n => by
    split_ifs <;> assumption)
  refine h.mono fun x hx => ?_; rw [mem_iInter] at hx
  exact ⟨by simpa using hx 0, by simpa using hx 1⟩
lemma Meager.union {A B : Set Baire} (hA : Meager A) (hB : Meager B) :
    Meager (A ∪ B) := by
  unfold Meager; rw [Set.compl_union]; exact hA.inter hB
lemma comeager_inter_cone_nonempty {A : Set Baire} (hA : Comeager A) (s₀ : List ℕ) :
    (A ∩ cone s₀).Nonempty := by
  rcases hA with ⟨U, hU, hsub⟩
  have hstep : ∀ (n : ℕ) (s : List ℕ), ∃ t : List ℕ,
      s <+: t ∧ s.length < t.length ∧ cone t ⊆ U n := by
    intro n s
    rcases (hU n).2.inter_open_nonempty (cone s) (isOpen_cone s) (cone_nonempty s) with
      ⟨x, hxC, hxU⟩
    rcases exists_cone_subset_of_isOpen (hU n).1 hxU with ⟨k, hk⟩; let m := max k (s.length + 1)
    refine ⟨takeP x m, ?_, by simp [m], ?_⟩
    · refine ⟨(takeP x m).drop s.length, ?_⟩; apply ext_getElem
      · simp [m]
      · intro i hi1 hi2
        by_cases his : i < s.length
        · rw [getElem_append_left his, takePrefix_getElem]; exact (hxC i his).symm
        · rw [getElem_append_right (Nat.le_of_not_lt his), List.getElem_drop]
          congr 1; omega
    · refine (cone_subset_of_prefix ?_).trans hk; refine ⟨(takeP x m).drop k, ?_⟩
      apply ext_getElem
      · simp [m]
      · intro i hi1 hi2
        by_cases hik : i < k
        · have hik' : i < (takeP x k).length := by rw [takePrefix_length]; exact hik
          rw [getElem_append_left hik', takePrefix_getElem, takePrefix_getElem]
        · have hle : (takeP x k).length ≤ i := by rw [takePrefix_length]; omega
          rw [getElem_append_right hle, List.getElem_drop]
          congr 1; rw [takePrefix_length]; omega
  choose step hpref hlen hcone using hstep
  let seq : ℕ → List ℕ := Nat.rec s₀ (fun n prev => step n prev)
  have hseq_pref : ∀ n, seq n <+: seq (n + 1) := fun n => hpref n (seq n)
  have hseq_len : ∀ n, s₀.length + n ≤ (seq n).length := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih => have := hlen n (seq n); dsimp [seq] at *; omega
  have hseq_mono : ∀ m n, m ≤ n → seq m <+: seq n := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hseq_pref _)
  let z : Baire := fun i => (seq (i + 1)).getD i 0
  have hz_cone : ∀ n, z ∈ cone (seq n) := by
    intro n i hi; dsimp [z]
    rcases Nat.le_total (i + 1) n with hle | hle
    · rcases hseq_mono (i + 1) n hle with ⟨u, hu⟩
      have hi1 : i < (seq (i + 1)).length := by have := hseq_len (i + 1); omega
      rw [getD_eq_getElem _ _ hi1]; simp [← hu, getElem_append_left hi1]
    · rcases hseq_mono n (i + 1) hle with ⟨u, hu⟩
      have hi1 : i < (seq (i + 1)).length := by have := hseq_len (i + 1); omega
      rw [getD_eq_getElem _ _ hi1]; simp [← hu, getElem_append_left hi]
  refine ⟨z, hsub ?_, hz_cone 0⟩; rw [mem_iInter]
  intro n; exact hcone n (seq n) (hz_cone (n + 1))
lemma Comeager.nonempty {A : Set Baire} (hA : Comeager A) : A.Nonempty := by
  rcases comeager_inter_cone_nonempty hA [] with ⟨x, hx, _⟩; exact ⟨x, hx⟩
lemma not_comeager_and_meager {A : Set Baire} (hC : Comeager A) (hM : Meager A) : False := by
  rcases (hC.inter hM).nonempty with ⟨x, hx1, hx2⟩; exact hx2 hx1
lemma not_meager_cone (s : List ℕ) : ¬ Meager (cone s) := by
  intro hM; rcases comeager_inter_cone_nonempty hM s with ⟨x, hx1, hx2⟩; exact hx1 hx2
lemma meager_singleton (x₀ : Baire) : Meager ({x₀} : Set Baire) := by
  refine ⟨fun _ => ({x₀} : Set Baire)ᶜ, fun _ => ⟨?_, ?_⟩, ?_⟩
  · rw [isOpen_compl_iff]; exact isClosed_singleton
  · rw [dense_iff_forall_cone]; intro s
    let y : Baire := patch (fun n => x₀ n + 1) s; refine ⟨y, ?_, patch_mem_cone _ s⟩
    intro hy; have : y s.length = x₀ s.length := congrFun hy s.length; simp [y, patch] at this
  · intro x hx; exact mem_iInter.mp hx 0
lemma meager_of_countable {S : Set Baire} (hS : S.Countable) : Meager S := by
  have : Countable S := hS.to_subtype
  have heq : S = ⋃ x : S, ({x.1} : Set Baire) := by
    ext y; simp
  rw [heq]; exact meager_iUnion_countable fun x => meager_singleton x.1

/-! #### Banach--Mazur game and `PD → HasBaireProperty` -/
def bmCatL : List ℕ → List ℕ
  | [] => []
  | a :: l => decodeNonempty a ++ bmCatL l
lemma bmConcatList_append (l₁ l₂ : List ℕ) :
    bmCatL (l₁ ++ l₂) = bmCatL l₁ ++ bmCatL l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a t ih => simp [bmCatL, ih, append_assoc]
lemma length_le_bmConcatList (l : List ℕ) : l.length ≤ (bmCatL l).length := by
  induction l with
  | nil => simp [bmCatL]
  | cons a t ih =>
    simp [bmCatL, decodeNonempty]; omega
def bmPref (p : Baire) : ℕ → List ℕ
  | 0 => []
  | n + 1 => bmPref p n ++ decodeNonempty (p n)
lemma bmPrefix_eq_bmConcatList (p : Baire) (n : ℕ) :
    bmPref p n = bmCatL (takeP p n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have htp : takeP p (n + 1) = takeP p n ++ [p n] := by
      apply ext_getElem
      · simp
      · intro i hi1 hi2; rw [takePrefix_getElem]
        by_cases h : i < n
        · rw [getElem_append_left (by simp; exact h), takePrefix_getElem]
        · have heq : i = n := by simp at hi1; omega
          subst heq; rw [getElem_append_right (by simp)]; simp
    rw [htp, bmConcatList_append, ← ih]; simp [bmPref, bmCatL]
lemma length_le_bmPrefix (p : Baire) (n : ℕ) : n ≤ (bmPref p n).length := by
  rw [bmPrefix_eq_bmConcatList]; simpa [takeP] using length_le_bmConcatList (takeP p n)
lemma bmPrefix_prefix (p : Baire) {m n : ℕ} (h : m ≤ n) : bmPref p m <+: bmPref p n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans ⟨decodeNonempty (p _), rfl⟩
def bmCat (p : Baire) : Baire := fun k => (bmPref p (k + 1)).getD k 0
lemma bmConcat_mem_cone (p : Baire) (n : ℕ) : bmCat p ∈ cone (bmPref p n) := by
  intro k hk; dsimp [bmCat]
  have hk1 : k < (bmPref p (k + 1)).length := Nat.lt_of_lt_of_le (lt_succ_self k)
    (length_le_bmPrefix p (k + 1))
  rw [getD_eq_getElem _ _ hk1]
  rcases Nat.le_total (k + 1) n with hle | hle
  · rcases bmPrefix_prefix p hle with ⟨u, hu⟩; simp [← hu, getElem_append_left hk1]
  · rcases bmPrefix_prefix p hle with ⟨u, hu⟩; simp [← hu, getElem_append_left hk]
lemma continuous_bmConcat : Continuous bmCat := by
  refine continuous_pi fun k => ?_; rw [continuous_discrete_rng]
  intro v; rw [isOpen_iff_forall_mem_open]
  intro p hp; refine ⟨cone (takeP p (k + 1)), ?_, isOpen_cone _, mem_cone_takePrefix p (k + 1)⟩
  intro q hq
  have htp : takeP q (k + 1) = takeP p (k + 1) := by
    apply ext_getElem
    · simp
    · intro i hi1 hi2; rw [takePrefix_getElem, takePrefix_getElem]
      have := hq i hi2; rwa [takePrefix_getElem] at this
  change bmCat q k = v
  have hbp : bmPref q (k + 1) = bmPref p (k + 1) := by
    rw [bmPrefix_eq_bmConcatList, bmPrefix_eq_bmConcatList, htp]
  simpa [bmCat, hbp] using hp
lemma playPrefix_length (σ τ : Strategy) (n : ℕ) : (playPrefix σ τ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [playPrefix, ih]
lemma playPrefix_takePrefix (σ τ : Strategy) (n : ℕ) :
    playPrefix σ τ n = takeP (play σ τ) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply ext_getElem
    · simp [playPrefix_length]
    · intro i hi1 hi2; rw [takePrefix_getElem]
      by_cases h : i < n
      · have hlen : (playPrefix σ τ n).length = n := playPrefix_length σ τ n
        have h1 : (playPrefix σ τ (n + 1))[i] = (playPrefix σ τ n)[i]'(by omega) := by
          simp [playPrefix, getElem_append_left (by omega : i < (playPrefix σ τ n).length)]
        rw [h1]
        have h2 : (playPrefix σ τ n)[i]'(by omega) =
            (takeP (play σ τ) n)[i]'(by simp; exact h) := by
          congr 1
        rw [h2, takePrefix_getElem]
      · have heq : i = n := by simp at hi2; omega
        subst heq; simp only [play]
        have hlen : (playPrefix σ τ i).length = i := playPrefix_length σ τ i
        simp [playPrefix, getElem_append_right (by omega : (playPrefix σ τ i).length ≤ i),
              List.getLastD_eq_getLast?]
inductive HistII (τ : Strategy) : List ℕ → Prop where
  | nil : HistII τ []
  | step {h : List ℕ} (hh : HistII τ h) (a : ℕ) :
      HistII τ (h ++ [a, τ (h ++ [a])])
lemma histII_greedy_step (τ : Strategy) (h : List ℕ) (_hh : HistII τ h) :
    ∃ (C : Set (List ℕ)),
      (∀ h' ∈ C, ∃ a, h' = h ++ [a, τ (h ++ [a])]) ∧
      (∀ h₁ ∈ C, ∀ h₂ ∈ C, h₁ ≠ h₂ →
        Disjoint (cone (bmCatL h₁)) (cone (bmCatL h₂))) ∧
      (∀ w : List ℕ, (cone (bmCatL h ++ w) ∩
        ⋃ h' ∈ C, cone (bmCatL h')).Nonempty) := by
  classical
  let ext (a : ℕ) : List ℕ := h ++ [a, τ (h ++ [a])]
  let ok (L : List (List ℕ)) (w : List ℕ) : Prop :=
    ∀ h' ∈ L, Disjoint (cone (bmCatL h ++ w)) (cone (bmCatL h'))
  let stepL : List (List ℕ) → ℕ → List (List ℕ) := fun L n =>
    let w := decL n
    if ok L w then
      let a' := Classical.choose (decodeNonempty_surj (List.append_ne_nil_of_right_ne_nil w
        (List.cons_ne_nil 0 [])))
      L ++ [ext a']
    else L
  let seq : ℕ → List (List ℕ) := Nat.rec [] (fun n L => stepL L n)
  let C : Set (List ℕ) := {h' | ∃ n, h' ∈ seq n}
  have hseq_sub : ∀ n, ∀ h' ∈ seq n, h' ∈ seq (n + 1) := by
    intro n h' hh'; change h' ∈ stepL (seq n) n; dsimp [stepL]
    rcases Classical.em (ok (seq n) (decL n)) with hd | hd
    · simp only [hd, ↓reduceIte]; exact List.mem_append_left _ hh'
    · simp only [hd, ↓reduceIte]; exact hh'
  have hseq_mono : ∀ {m n}, m ≤ n → ∀ h' ∈ seq m, h' ∈ seq n := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ hx => hx
    | step _ ih => exact fun h' hh' => hseq_sub _ h' (ih h' hh')
  have hseq_ext : ∀ n, ∀ h' ∈ seq n, ∃ a, h' = ext a := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      intro h' hh'; change h' ∈ stepL (seq n) n at hh'; dsimp [stepL] at hh'
      rcases Classical.em (ok (seq n) (decL n)) with hd | hd
      · simp only [hd, ↓reduceIte] at hh'
        rcases List.mem_append.mp hh' with h1 | h2
        · exact ih h' h1
        · rcases List.mem_singleton.mp h2 with rfl; exact ⟨_, rfl⟩
      · simp only [hd, ↓reduceIte] at hh'; exact ih h' hh'
  have hseq_disj : ∀ n, (seq n).Nodup ∧
      ∀ h₁ ∈ seq n, ∀ h₂ ∈ seq n, h₁ ≠ h₂ →
        Disjoint (cone (bmCatL h₁)) (cone (bmCatL h₂)) := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change (stepL (seq n) n).Nodup ∧ _; dsimp [stepL]
      rcases Classical.em (ok (seq n) (decL n)) with hd | hd
      · simp only [hd, ↓reduceIte]
        set a' := Classical.choose (decodeNonempty_surj (List.append_ne_nil_of_right_ne_nil
          (decL n) (List.cons_ne_nil 0 [])))
        have ha' : decodeNonempty a' = decL n ++ [0] :=
          Classical.choose_spec (decodeNonempty_surj (List.append_ne_nil_of_right_ne_nil
            (decL n) (List.cons_ne_nil 0 [])))
        have hsub_cone : cone (bmCatL (ext a')) ⊆
            cone (bmCatL h ++ decL n) := by
          apply cone_subset_of_prefix; rw [bmConcatList_append]; simp [bmCatL, ha', append_assoc]
        have hnew_disj : ∀ h' ∈ seq n,
            Disjoint (cone (bmCatL (ext a'))) (cone (bmCatL h')) :=
          fun h' hh' => (hd h' hh').mono_left hsub_cone
        have hnotmem : ext a' ∉ seq n := by
          intro hm; have hdj := hnew_disj (ext a') hm
          rcases cone_nonempty (bmCatL (ext a')) with ⟨x, hx⟩
          exact Set.disjoint_left.mp hdj hx hx
        refine ⟨?_, ?_⟩
        · rw [List.nodup_append]
          exact ⟨ih.1, List.nodup_singleton _, fun x hx y hy => by
            rw [List.mem_singleton.mp hy]; exact fun hxy => hnotmem (hxy ▸ hx)⟩
        · intro h₁ hh₁ h₂ hh₂ hne; change h₁ ∈ stepL (seq n) n at hh₁
          change h₂ ∈ stepL (seq n) n at hh₂; dsimp [stepL] at hh₁ hh₂
          simp only [hd, ↓reduceIte] at hh₁ hh₂
          rcases List.mem_append.mp hh₁ with h1 | h1 <;>
            rcases List.mem_append.mp hh₂ with h2 | h2
          · exact ih.2 h₁ h1 h₂ h2 hne
          · rw [List.mem_singleton.mp h2]; exact (hnew_disj h₁ h1).symm
          · rw [List.mem_singleton.mp h1]; exact hnew_disj h₂ h2
          · rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2] at hne; exact (hne rfl).elim
      · simp only [hd, ↓reduceIte]; refine ⟨ih.1, fun h₁ hh₁ h₂ hh₂ hne => ?_⟩
        change h₁ ∈ stepL (seq n) n at hh₁; change h₂ ∈ stepL (seq n) n at hh₂
        dsimp [stepL] at hh₁ hh₂; simp only [hd, ↓reduceIte] at hh₁ hh₂
        exact ih.2 h₁ hh₁ h₂ hh₂ hne
  refine ⟨C, ?_, ?_, ?_⟩
  · rintro h' ⟨n, hn⟩; exact hseq_ext n h' hn
  · rintro h₁ ⟨n₁, hn₁⟩ h₂ ⟨n₂, hn₂⟩ hne; let m := max n₁ n₂
    exact (hseq_disj m).2 h₁ (hseq_mono (le_max_left _ _) h₁ hn₁)
      h₂ (hseq_mono (le_max_right _ _) h₂ hn₂) hne
  · intro w; let n := encL w; have hdw : decL n = w := decL_encL w
    rcases Classical.em (ok (seq n) (decL n)) with hd | hd
    · set a' := Classical.choose (decodeNonempty_surj (List.append_ne_nil_of_right_ne_nil
        (decL n) (List.cons_ne_nil 0 [])))
      have ha' : decodeNonempty a' = w ++ [0] := by
        rw [← hdw]
        exact Classical.choose_spec (decodeNonempty_surj (List.append_ne_nil_of_right_ne_nil
          (decL n) (List.cons_ne_nil 0 [])))
      have hmem : ext a' ∈ seq (n + 1) := by
        change ext a' ∈ stepL (seq n) n; dsimp [stepL]
        simp only [hd, ↓reduceIte]; exact List.mem_append_right _ (List.mem_singleton_self _)
      rcases cone_nonempty (bmCatL (ext a')) with ⟨x, hx⟩
      refine ⟨x, ?_, Set.mem_biUnion ⟨n + 1, hmem⟩ hx⟩; apply cone_subset_of_prefix _ hx
      rw [bmConcatList_append]; simp [bmCatL, ha', append_assoc]
    · simp only [ok, hdw] at hd; rw [not_forall] at hd
      rcases hd with ⟨h', hh'⟩; rw [Classical.not_imp] at hh'
      rcases hh' with ⟨hh', hnd⟩; rw [Set.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hx1, hx2⟩; exact ⟨x, hx1, Set.mem_biUnion ⟨n, hh'⟩ hx2⟩
lemma winningII_bm_meager {S : Set Baire} {τ : Strategy}
    (hτ : IsWinningII (bmCat ⁻¹' S) τ) : Meager S := by
  have hstep : ∀ (h : List ℕ), HistII τ h → ∃ C : Set (List ℕ),
      (∀ h' ∈ C, ∃ a, h' = h ++ [a, τ (h ++ [a])]) ∧
      (∀ h₁ ∈ C, ∀ h₂ ∈ C, h₁ ≠ h₂ →
        Disjoint (cone (bmCatL h₁)) (cone (bmCatL h₂))) ∧
      (∀ w : List ℕ, (cone (bmCatL h ++ w) ∩
        ⋃ h' ∈ C, cone (bmCatL h')).Nonempty) :=
    fun h hh => histII_greedy_step τ h hh
  let child (h : List ℕ) : Set (List ℕ) :=
    if hh : HistII τ h then Classical.choose (hstep h hh) else ∅
  have hchild_spec : ∀ h (hh : HistII τ h),
      (∀ h' ∈ child h, ∃ a, h' = h ++ [a, τ (h ++ [a])]) ∧
      (∀ h₁ ∈ child h, ∀ h₂ ∈ child h, h₁ ≠ h₂ →
        Disjoint (cone (bmCatL h₁)) (cone (bmCatL h₂))) ∧
      (∀ w : List ℕ, (cone (bmCatL h ++ w) ∩
        ⋃ h' ∈ child h, cone (bmCatL h')).Nonempty) := by
    intro h hh; simp only [child, dif_pos hh]; exact Classical.choose_spec (hstep h hh)
  let F : ℕ → Set (List ℕ) := Nat.rec {[]} (fun _ prev => ⋃ h ∈ prev, child h)
  have hF_valid : ∀ k, ∀ h ∈ F k, HistII τ h ∧ h.length = 2 * k := by
    intro k
    induction k with
    | zero =>
      intro h hh; rcases Set.mem_singleton_iff.mp hh with rfl; exact ⟨HistII.nil, rfl⟩
    | succ k ih =>
      intro h' hh'; rcases Set.mem_iUnion₂.mp hh' with ⟨h, hh, hch⟩
      rcases ih h hh with ⟨hv, hl⟩; rcases (hchild_spec h hv).1 h' hch with ⟨a, rfl⟩
      exact ⟨HistII.step hv a, by simp [hl]; omega⟩
  have hF_disj : ∀ k, ∀ h₁ ∈ F k, ∀ h₂ ∈ F k, h₁ ≠ h₂ →
      Disjoint (cone (bmCatL h₁)) (cone (bmCatL h₂)) := by
    intro k
    induction k with
    | zero =>
      intro h₁ hh₁ h₂ hh₂ hne
      rw [Set.mem_singleton_iff.mp hh₁, Set.mem_singleton_iff.mp hh₂] at hne; exact (hne rfl).elim
    | succ k ih =>
      intro h₁ hh₁ h₂ hh₂ hne; rcases Set.mem_iUnion₂.mp hh₁ with ⟨p₁, hp₁, hc₁⟩
      rcases Set.mem_iUnion₂.mp hh₂ with ⟨p₂, hp₂, hc₂⟩
      by_cases heq : p₁ = p₂
      · subst heq; exact (hchild_spec p₁ (hF_valid k p₁ hp₁).1).2.1 h₁ hc₁ h₂ hc₂ hne
      · have hpd := ih p₁ hp₁ p₂ hp₂ heq
        rcases (hchild_spec p₁ (hF_valid k p₁ hp₁).1).1 h₁ hc₁ with ⟨a₁, rfl⟩
        rcases (hchild_spec p₂ (hF_valid k p₂ hp₂).1).1 h₂ hc₂ with ⟨a₂, rfl⟩
        have hs1 : cone (bmCatL (p₁ ++ [a₁, τ (p₁ ++ [a₁])])) ⊆ cone (bmCatL p₁) :=
          cone_subset_of_prefix ⟨_, (bmConcatList_append _ _).symm⟩
        have hs2 : cone (bmCatL (p₂ ++ [a₂, τ (p₂ ++ [a₂])])) ⊆ cone (bmCatL p₂) :=
          cone_subset_of_prefix ⟨_, (bmConcatList_append _ _).symm⟩
        exact hpd.mono hs1 hs2
  let U : ℕ → Set Baire := fun k => ⋃ h ∈ F k, cone (bmCatL h)
  have hU_open : ∀ k, IsOpen (U k) := fun k =>
    isOpen_biUnion fun h _ => isOpen_cone _
  have hU_dense : ∀ k, Dense (U k) := by
    intro k
    induction k with
    | zero =>
      rw [dense_iff_forall_cone]; intro s; rcases cone_nonempty s with ⟨x, hx⟩; refine ⟨x, ?_, hx⟩
      exact Set.mem_biUnion (Set.mem_singleton []) (by simp [bmCatL, cone_nil])
    | succ k ih =>
      rw [dense_iff_forall_cone]; intro s
      rcases (dense_iff_forall_cone.mp ih) s with ⟨y, hyU, hys⟩
      rcases Set.mem_iUnion₂.mp hyU with ⟨h, hh, hyh⟩
      rcases cone_disjoint_or_prefix s (bmCatL h) with hdj | hps | hph
      · exact (Set.disjoint_left.mp hdj hys hyh).elim
      · rcases (hchild_spec h (hF_valid k h hh).1).2.2 [] with ⟨z, _, hzU⟩
        rcases Set.mem_iUnion₂.mp hzU with ⟨h', hh', hzh'⟩
        rcases (hchild_spec h (hF_valid k h hh).1).1 h' hh' with ⟨a, rfl⟩
        have hzs : z ∈ cone s :=
          cone_subset_of_prefix (hps.trans ⟨_, (bmConcatList_append _ _).symm⟩) hzh'
        exact ⟨z, Set.mem_biUnion (Set.mem_biUnion hh hh') hzh', hzs⟩
      · rcases hph with ⟨w, hw⟩
        rcases (hchild_spec h (hF_valid k h hh).1).2.2 w with ⟨z, hzw, hzU⟩
        rcases Set.mem_iUnion₂.mp hzU with ⟨h', hh', hzh'⟩
        refine ⟨z, Set.mem_biUnion (Set.mem_biUnion hh hh') hzh', ?_⟩; rwa [hw] at hzw
  refine ⟨U, fun k => ⟨hU_open k, hU_dense k⟩, ?_⟩; intro x hx; rw [mem_iInter] at hx
  choose hseq hhF hhcone using fun k => Set.mem_iUnion₂.mp (hx k)
  have hseq0 : hseq 0 = [] := Set.mem_singleton_iff.mp (hhF 0)
  have hstep_seq : ∀ k, ∃ a, hseq (k + 1) = hseq k ++ [a, τ (hseq k ++ [a])] := by
    intro k; rcases Set.mem_iUnion₂.mp (hhF (k + 1)) with ⟨p, hp, hch⟩
    rcases (hchild_spec p (hF_valid k p hp).1).1 (hseq (k + 1)) hch with ⟨a, ha⟩
    have hxp : x ∈ cone (bmCatL p) :=
      cone_subset_of_prefix ⟨_, by rw [ha, bmConcatList_append]⟩ (hhcone (k + 1))
    have hpeq : p = hseq k := by
      by_contra hne
      exact Set.disjoint_left.mp (hF_disj k p hp (hseq k) (hhF k) hne) hxp (hhcone k)
    subst hpeq; exact ⟨a, ha⟩
  choose aseq haseq using hstep_seq
  let σ : Strategy := fun hist => aseq (hist.length / 2)
  have hplay_eq : ∀ k, playPrefix σ τ (2 * k) = hseq k := by
    intro k
    induction k with
    | zero => simpa [playPrefix] using hseq0.symm
    | succ k ih =>
      have hlen : (hseq k).length = 2 * k := (hF_valid k (hseq k) (hhF k)).2
      have h1 : playPrefix σ τ (2 * k + 1) = hseq k ++ [aseq k] := by
        simp [playPrefix, ih, σ, hlen]
      have h2 : playPrefix σ τ (2 * k + 2) = hseq k ++ [aseq k, τ (hseq k ++ [aseq k])] := by
        rw [playPrefix, h1]; simp [append_assoc]
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, h2, haseq k]
  have hbm_eq : bmCat (play σ τ) = x := by
    funext i
    have hi : i < (bmPref (play σ τ) (2 * (i + 1))).length :=
      lt_of_lt_of_le (by omega) (length_le_bmPrefix (play σ τ) (2 * (i + 1)))
    have hbp : bmPref (play σ τ) (2 * (i + 1)) = bmCatL (hseq (i + 1)) := by
      rw [bmPrefix_eq_bmConcatList, ← playPrefix_takePrefix, hplay_eq (i + 1)]
    have h1 := bmConcat_mem_cone (play σ τ) (2 * (i + 1)) i hi
    have h2 := hhcone (i + 1) i (by rwa [← hbp]); rw [h1]; simpa [hbp] using h2.symm
  have hnot := hτ σ; change bmCat (play σ τ) ∉ S at hnot; rwa [hbm_eq] at hnot
def prepend (s : List ℕ) (x : Baire) : Baire :=
  fun n => if h : n < s.length then s[n] else x (n - s.length)
def dropPrefix (k : ℕ) (x : Baire) : Baire := fun n => x (n + k)
lemma prepend_mem_cone (s : List ℕ) (x : Baire) : prepend s x ∈ cone s := by
  intro i hi; simp [prepend, hi]
lemma dropPrefix_prepend (s : List ℕ) (x : Baire) : dropPrefix s.length (prepend s x) = x := by
  funext n; simp [dropPrefix, prepend]
lemma prepend_dropPrefix {s : List ℕ} {x : Baire} (hx : x ∈ cone s) :
    prepend s (dropPrefix s.length x) = x := by
  funext n
  dsimp [prepend, dropPrefix]
  split_ifs with h
  · exact (hx n h).symm
  · congr 1; omega
lemma continuous_prepend (s : List ℕ) : Continuous (prepend s) := by
  refine continuous_pi fun n => ?_; dsimp [prepend]
  split_ifs
  · exact continuous_const
  · exact continuous_apply _
lemma continuous_dropPrefix (k : ℕ) : Continuous (dropPrefix k) :=
  continuous_pi fun n => continuous_apply (n + k)
lemma meager_cone_diff_of_meager_preimage {S : Set Baire} (s : List ℕ)
    (hM : Meager (prepend s ⁻¹' S)) : Meager (S ∩ cone s) := by
  rcases hM with ⟨U, hU, hsub⟩
  let V : ℕ → Set Baire := fun n => (cone s)ᶜ ∪ (cone s ∩ dropPrefix s.length ⁻¹' U n)
  refine ⟨V, fun n => ⟨?_, ?_⟩, ?_⟩
  · refine IsOpen.union ?_ ((isOpen_cone s).inter ((hU n).1.preimage (continuous_dropPrefix _)))
    rw [isOpen_compl_iff]
    have heq : cone s = ⋂ i : Fin s.length, (fun x : Baire => x i.1) ⁻¹' {s[i.1]} := by
      ext x; simp [cone, Fin.forall_iff]
    rw [heq]; exact isClosed_iInter fun i => isClosed_singleton.preimage (continuous_apply i.1)
  · rw [dense_iff_forall_cone]; intro t
    rcases cone_disjoint_or_prefix s t with hdj | hst | hts
    · rcases cone_nonempty t with ⟨x, hx⟩; exact ⟨x, Or.inl (Set.disjoint_right.mp hdj hx), hx⟩
    · rcases hst with ⟨w, rfl⟩; rcases (dense_iff_forall_cone.mp (hU n).2) w with ⟨y, hyU, hyw⟩
      refine ⟨prepend s y, Or.inr ⟨prepend_mem_cone s y, ?_⟩, ?_⟩
      · simpa [dropPrefix_prepend] using hyU
      · intro i hi
        by_cases his : i < s.length
        · simp [prepend, his, getElem_append_left his]
        · have hle : s.length ≤ i := Nat.le_of_not_lt his; rw [getElem_append_right hle]
          simp only [prepend, dif_neg his]
          exact hyw (i - s.length) (by rw [length_append] at hi; omega)
    · rcases (dense_iff_forall_cone.mp (hU n).2) [] with ⟨y, hyU, _⟩
      refine ⟨prepend s y, Or.inr ⟨prepend_mem_cone s y, ?_⟩,
        cone_subset_of_prefix hts (prepend_mem_cone s y)⟩
      simpa [dropPrefix_prepend] using hyU
  · intro x hx; rw [mem_iInter] at hx; rintro ⟨hxS, hxs⟩
    have hdrop : dropPrefix s.length x ∈ ⋂ n, U n := by
      rw [mem_iInter]; intro n
      rcases hx n with hnc | ⟨_, hmem⟩
      · exact (hnc hxs).elim
      · exact hmem
    have hnot := hsub hdrop; change prepend s (dropPrefix s.length x) ∉ S at hnot
    rw [prepend_dropPrefix hxs] at hnot; exact hnot hxS
lemma winningI_bm_comeager_in_cone {S : Set Baire} {σ : Strategy}
    (hσ : IsWinningI (bmCat ⁻¹' S) σ) :
    Meager (Sᶜ ∩ cone (decodeNonempty (σ []))) := by
  let s₀ := decodeNonempty (σ []); apply meager_cone_diff_of_meager_preimage s₀
  let τ' : Strategy := fun h => σ (σ [] :: h); refine winningII_bm_meager (τ := τ') ?_; intro σ'
  let τ : Strategy := fun h =>
    match h with
    | [] => 0
    | _ :: t => σ' t
  have hpref : ∀ n, playPrefix σ τ (n + 1) = σ [] :: playPrefix σ' τ' n := by
    intro n
    induction n with
    | zero => simp [playPrefix]
    | succ n ih =>
      rw [playPrefix, ih, playPrefix]
      by_cases he : n % 2 = 0
      · have hodd : ¬ (n + 1) % 2 = 0 := by omega
        simp [he, hodd, τ]
      · have hev : (n + 1) % 2 = 0 := by omega
        simp [he, hev, τ']
  have hplay : ∀ n, play σ τ (n + 1) = play σ' τ' n := by
    intro n; dsimp [play]; rw [hpref (n + 1)]
    have hne : playPrefix σ' τ' (n + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [playPrefix_length] at this
    cases h : playPrefix σ' τ' (n + 1) with
    | nil => exact (hne h).elim
    | cons a l => simp [List.getLastD_eq_getLast?]
  have hplay0 : play σ τ 0 = σ [] := by simp [play, playPrefix]
  have hbm_pref : ∀ n, bmPref (play σ τ) (n + 1) = s₀ ++ bmPref (play σ' τ') n := by
    intro n
    induction n with
    | zero => simp [bmPref, hplay0, s₀]
    | succ n ih => rw [bmPref, ih, bmPref, hplay n, append_assoc]
  have hbm_eq : prepend s₀ (bmCat (play σ' τ')) = bmCat (play σ τ) := by
    funext k
    by_cases hk : k < s₀.length
    · have h1 := bmConcat_mem_cone (play σ τ) 1 k (by simpa [bmPref, hplay0, s₀] using hk)
      simp [prepend, hk, h1, bmPref, hplay0, s₀]
    · have hk' : k < (bmPref (play σ τ) (k + 1)).length :=
        lt_of_lt_of_le (lt_succ_self k) (length_le_bmPrefix _ _)
      have h1 := bmConcat_mem_cone (play σ τ) (k + 1) k hk'
      have hpos : 0 < s₀.length := by simp [s₀, decodeNonempty]
      have hlen2 : k - s₀.length < (bmPref (play σ' τ') k).length := by
        have := length_le_bmPrefix (play σ' τ') k; omega
      have h2 := bmConcat_mem_cone (play σ' τ') k (k - s₀.length) hlen2; rw [h1]
      simp only [prepend, dif_neg hk, h2, hbm_pref k]
      rw [getElem_append_right (Nat.le_of_not_lt hk)]
  change prepend s₀ (bmCat (play σ' τ')) ∉ Sᶜ; rw [Set.mem_compl_iff, not_not, hbm_eq]; exact hσ τ
def HasBaireProperty (S : Set Baire) : Prop :=
  ∃ U : Set Baire, IsOpen U ∧ Meager (symmDiff S U)
lemma pd_hasBaireProperty (hPD : ProjectiveDeterminacy) {S : Set Baire} (hS : IsProjective S) :
    HasBaireProperty S := by
  let U : Set Baire := ⋃ (s : List ℕ) (_ : Meager (Sᶜ ∩ cone s)), cone s
  have hU_open : IsOpen U := isOpen_iUnion fun s => isOpen_iUnion fun _ => isOpen_cone s
  have hU_diff_S : Meager (U \ S) := by
    have heq : U \ S = ⋃ s : {s : List ℕ // Meager (Sᶜ ∩ cone s)}, (Sᶜ ∩ cone s.1) := by
      ext x; simp [U, and_comm]
    rw [heq]; exact meager_iUnion_countable fun s => s.2
  have hS_diff_U : Meager (S \ U) := by
    have hproj : IsProjective (bmCat ⁻¹' (S \ U)) := by
      refine IsProjective.preimage continuous_bmConcat ?_; change IsProjective (S ∩ Uᶜ)
      exact IsProjective.inter hS (IsProjective.compl (IsProjective.open_set hU_open))
    rcases hPD _ hproj with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
    · have hM := winningI_bm_comeager_in_cone hσ
      set s₀ := decodeNonempty (σ [])
      have hMs : Meager (Sᶜ ∩ cone s₀) := hM.mono fun x ⟨hxS, hxs⟩ =>
        ⟨fun h => hxS h.1, hxs⟩
      have hsubU : cone s₀ ⊆ U := fun x hx =>
        Set.mem_iUnion₂.mpr ⟨s₀, hMs, hx⟩
      have hMc : Meager (cone s₀) := hM.mono fun x hx =>
        ⟨fun h => h.2 (hsubU hx), hx⟩
      exact (not_meager_cone s₀ hMc).elim
    · exact winningII_bm_meager hτ
  refine ⟨U, hU_open, ?_⟩; change Meager ((S \ U) ∪ (U \ S)); exact hS_diff_U.union hU_diff_S

/-! #### `E₀` equivalence relation and 0-1 law -/
def E0 (x y : Baire) : Prop := ∃ N : ℕ, ∀ n ≥ N, x n = y n
lemma E0_refl (x : Baire) : E0 x x := ⟨0, fun _ _ => rfl⟩
lemma E0_symm {x y : Baire} (h : E0 x y) : E0 y x := by
  rcases h with ⟨N, hN⟩; exact ⟨N, fun n hn => (hN n hn).symm⟩
lemma E0_trans {x y z : Baire} (h1 : E0 x y) (h2 : E0 y z) : E0 x z := by
  rcases h1 with ⟨N₁, h1⟩; rcases h2 with ⟨N₂, h2⟩
  exact ⟨max N₁ N₂, fun n hn => (h1 n (le_trans (le_max_left _ _) hn)).trans
    (h2 n (le_trans (le_max_right _ _) hn))⟩
lemma E0_patch (x : Baire) (s : List ℕ) : E0 x (patch x s) :=
  ⟨s.length, fun n hn => by simp [patch, not_lt.mpr hn]⟩
lemma E0_iff_exists_patch (x y : Baire) : E0 x y ↔ ∃ s : List ℕ, y = patch x s := by
  constructor
  · rintro ⟨N, hN⟩; refine ⟨takeP y N, ?_⟩
    funext n
    dsimp [patch]
    split_ifs with h
    · simp [takeP]
    · simp [takeP] at h; exact (hN n h).symm
  · rintro ⟨s, rfl⟩; exact E0_patch x s
lemma countable_E0_class (y₀ : Baire) : ({x : Baire | E0 x y₀}).Countable := by
  have hsub : {x : Baire | E0 x y₀} ⊆ Set.range (patch y₀) := by
    intro x hx; rcases (E0_iff_exists_patch y₀ x).mp (E0_symm hx) with ⟨s, rfl⟩; exact ⟨s, rfl⟩
  exact (Set.countable_range _).mono hsub
lemma e0_zero_one_law {S : Set Baire} (hinv : ∀ x y, E0 x y → (x ∈ S ↔ y ∈ S))
    (hBP : HasBaireProperty S) : Meager S ∨ Comeager S := by
  rcases hBP with ⟨U, hU, hsym⟩
  by_cases hne : U.Nonempty
  · right; rcases hne with ⟨x₀, hx₀⟩
    rcases exists_cone_subset_of_isOpen hU hx₀ with ⟨k, hk⟩; let s := takeP x₀ k
    have hMs : Meager (Sᶜ ∩ cone s) := hsym.mono fun x ⟨hxS, hxs⟩ =>
      Or.inr ⟨hk hxs, hxS⟩
    have hMt : ∀ t : List ℕ, t.length = k → Meager (Sᶜ ∩ cone t) := by
      intro t ht; have hlen : s.length = t.length := by simp [s, ht]
      have hMpre : Meager (prepend s ⁻¹' Sᶜ) := by
        rcases hMs with ⟨W, hW, hWsub⟩; let W' : ℕ → Set Baire := fun n => prepend s ⁻¹' W n
        refine ⟨W', fun n => ⟨(hW n).1.preimage (continuous_prepend s), ?_⟩, ?_⟩
        · rw [dense_iff_forall_cone]; intro w
          rcases (dense_iff_forall_cone.mp (hW n).2) (s ++ w) with ⟨z, hzW, hzc⟩
          have hzs : z ∈ cone s := cone_subset_of_prefix ⟨w, rfl⟩ hzc
          refine ⟨dropPrefix s.length z, ?_, ?_⟩
          · change prepend s (dropPrefix s.length z) ∈ W n; rwa [prepend_dropPrefix hzs]
          · intro i hi; have := hzc (i + s.length) (by simp; omega)
            simp [dropPrefix, this, getElem_append_right (by omega : s.length ≤ i + s.length)]
        · intro y hy; have hps : prepend s y ∈ ⋂ n, W n := by rw [mem_iInter] at hy ⊢; exact hy
          have hnot := hWsub hps; change prepend s y ∉ Sᶜ
          intro hc; exact hnot ⟨hc, prepend_mem_cone s y⟩
      have hMpre_t : Meager (prepend t ⁻¹' Sᶜ) := by
        refine hMpre.mono fun y hy => ?_; change prepend t y ∉ S at hy; change prepend s y ∉ S
        have he0 : E0 (prepend s y) (prepend t y) :=
          ⟨s.length, fun n hn => by
            have hnt : ¬ n < t.length := by omega
            simp [prepend, hnt, hlen]⟩
        rwa [hinv _ _ he0]
      exact meager_cone_diff_of_meager_preimage t hMpre_t
    have hcompl : Sᶜ = ⋃ t : {t : List ℕ // t.length = k}, (Sᶜ ∩ cone t.1) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]; constructor
      · intro hx; exact ⟨⟨takeP x k, takePrefix_length x k⟩, hx, mem_cone_takePrefix x k⟩
      · rintro ⟨_, hx, _⟩; exact hx
    have hMc : Meager Sᶜ := by
      rw [hcompl]; exact meager_iUnion_countable fun t => hMt t.1 t.2
    simpa [Meager] using hMc
  · left; rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne; refine hsym.mono fun x hx => Or.inl ⟨hx, by simp⟩

/-! ### Section 2: Lightface Second-Order Arithmetic (`LTerm`, `LForm`, `LightSigma`, `LightPi`) -/
inductive LTerm : Type where
  | const (c : ℕ) : LTerm
  | nvar (i : ℕ) : LTerm
  | add (t₁ t₂ : LTerm) : LTerm
  | mul (t₁ t₂ : LTerm) : LTerm
  | app (j : ℕ) (t : LTerm) : LTerm
inductive LForm : Type where
  | eq (t₁ t₂ : LTerm) : LForm
  | le (t₁ t₂ : LTerm) : LForm
  | not (φ : LForm) : LForm
  | and (φ ψ : LForm) : LForm
  | allNat (i : ℕ) (φ : LForm) : LForm
  | exNat (i : ℕ) (φ : LForm) : LForm
  | allReal (j : ℕ) (φ : LForm) : LForm
  | exReal (j : ℕ) (φ : LForm) : LForm
def LForm.or (φ ψ : LForm) : LForm := .not (.and (.not φ) (.not ψ))
def LForm.imp (φ ψ : LForm) : LForm := LForm.or (.not φ) ψ
def LForm.iff (φ ψ : LForm) : LForm := .and (LForm.imp φ ψ) (LForm.imp ψ φ)
def LForm.lt (t₁ t₂ : LTerm) : LForm := .le (.add t₁ (.const 1)) t₂
def LForm.trueF : LForm := .eq (.const 0) (.const 0)
def LForm.falseF : LForm := .not LForm.trueF
def LEval (v : ℕ → ℕ) (r : ℕ → Baire) : LTerm → ℕ
  | .const c => c
  | .nvar i => v i
  | .add t₁ t₂ => LEval v r t₁ + LEval v r t₂
  | .mul t₁ t₂ => LEval v r t₁ * LEval v r t₂
  | .app j t => r j (LEval v r t)
def LSat : (ℕ → ℕ) → (ℕ → Baire) → LForm → Prop
  | v, r, .eq t₁ t₂ => LEval v r t₁ = LEval v r t₂
  | v, r, .le t₁ t₂ => LEval v r t₁ ≤ LEval v r t₂
  | v, r, .not φ => ¬ LSat v r φ
  | v, r, .and φ ψ => LSat v r φ ∧ LSat v r ψ
  | v, r, .allNat i φ => ∀ n : ℕ, LSat (update v i n) r φ
  | v, r, .exNat i φ => ∃ n : ℕ, LSat (update v i n) r φ
  | v, r, .allReal j φ => ∀ y : Baire, LSat v (update r j y) φ
  | v, r, .exReal j φ => ∃ y : Baire, LSat v (update r j y) φ
@[simp] lemma LSat_or (v r φ ψ) : LSat v r (LForm.or φ ψ) ↔ LSat v r φ ∨ LSat v r ψ := by
  simp [LForm.or, LSat]; tauto
@[simp] lemma LSat_imp (v r φ ψ) : LSat v r (LForm.imp φ ψ) ↔ (LSat v r φ → LSat v r ψ) := by
  simp [LForm.imp, LSat, imp_iff_not_or]
@[simp] lemma LSat_iff (v r φ ψ) : LSat v r (LForm.iff φ ψ) ↔ (LSat v r φ ↔ LSat v r ψ) := by
  simp [LForm.iff, LSat, iff_iff_implies_and_implies]
@[simp] lemma LSat_lt (v r t₁ t₂) : LSat v r (LForm.lt t₁ t₂) ↔ LEval v r t₁ < LEval v r t₂ := by
  simp [LForm.lt, LSat, LEval]
lemma continuous_leval (t : LTerm) {V : Baire → ℕ → ℕ} {R : Baire → ℕ → Baire}
    (hV : ∀ i, Continuous (fun p => V p i)) (hR : ∀ j, Continuous (fun p => R p j)) :
    Continuous (fun p => LEval (V p) (R p) t) := by
  induction t with
  | const _ => exact continuous_const
  | nvar i => exact hV i
  | add t₁ t₂ ih₁ ih₂ =>
    exact (continuous_of_discreteTopology (f := fun x : ℕ × ℕ => x.1 + x.2)).comp (ih₁.prodMk ih₂)
  | mul t₁ t₂ ih₁ ih₂ =>
    exact (continuous_of_discreteTopology (f := fun x : ℕ × ℕ => x.1 * x.2)).comp (ih₁.prodMk ih₂)
  | app j t ih =>
    rw [continuous_discrete_rng]; intro c; rw [isOpen_iff_forall_mem_open]; intro p hp
    let idx := LEval (V p) (R p) t
    have hU1 : IsOpen ((fun q => LEval (V q) (R q) t) ⁻¹' {idx}) :=
      (isOpen_discrete _).preimage ih
    have hU2 : IsOpen ((fun q => R q j idx) ⁻¹' {c}) :=
      (isOpen_discrete _).preimage ((continuous_apply idx).comp (hR j))
    refine ⟨((fun q => LEval (V q) (R q) t) ⁻¹' {idx}) ∩ ((fun q => R q j idx) ⁻¹' {c}),
      ?_, hU1.inter hU2, ⟨rfl, hp⟩⟩
    rintro q ⟨hq1, hq2⟩; change R q j (LEval (V q) (R q) t) = c
    rw [show LEval (V q) (R q) t = idx from hq1]; exact hq2
lemma lsat_isProjective (φ : LForm) :
    ∀ {V : Baire → ℕ → ℕ} {R : Baire → ℕ → Baire},
      (∀ i, Continuous (fun p => V p i)) → (∀ j, Continuous (fun p => R p j)) →
      IsProjective {p : Baire | LSat (V p) (R p) φ} := by
  induction φ with
  | eq t₁ t₂ =>
    intro V R hV hR; apply IsProjective.open_set
    have hc : Continuous (fun p => (LEval (V p) (R p) t₁, LEval (V p) (R p) t₂)) :=
      (continuous_leval t₁ hV hR).prodMk (continuous_leval t₂ hV hR)
    exact (isOpen_discrete {x : ℕ × ℕ | x.1 = x.2}).preimage hc
  | le t₁ t₂ =>
    intro V R hV hR; apply IsProjective.open_set
    have hc : Continuous (fun p => (LEval (V p) (R p) t₁, LEval (V p) (R p) t₂)) :=
      (continuous_leval t₁ hV hR).prodMk (continuous_leval t₂ hV hR)
    exact (isOpen_discrete {x : ℕ × ℕ | x.1 ≤ x.2}).preimage hc
  | not φ ih =>
    intro V R hV hR; exact IsProjective.compl (ih hV hR)
  | and φ ψ ih₁ ih₂ =>
    intro V R hV hR; exact IsProjective.inter (ih₁ hV hR) (ih₂ hV hR)
  | exReal j φ ih =>
    intro V R hV hR
    have hA : IsProjective {q : Baire | LSat (V (evenB q))
        (update (R (evenB q)) j (oddB q)) φ} := by
      refine ih (fun i => (hV i).comp continuous_evenB) (fun j' => ?_)
      by_cases h : j' = j
      · subst h; simpa using continuous_oddB
      · simp only [uNe h]; exact (hR j').comp continuous_evenB
    have heq : {p : Baire | LSat (V p) (R p) (.exReal j φ)} =
        {p : Baire | ∃ y : Baire, interleave p y ∈ {q : Baire | LSat (V (evenB q))
          (update (R (evenB q)) j (oddB q)) φ}} := by
      ext p; simp [LSat, evenB_interleave, oddB_interleave]
    rw [heq]; exact IsProjective.proj hA
  | allReal j φ ih =>
    intro V R hV hR
    have heq : {p : Baire | LSat (V p) (R p) (.allReal j φ)} =
        ({p : Baire | LSat (V p) (R p) (.exReal j (.not φ))})ᶜ := by
      ext p; simp [LSat]
    rw [heq]; apply IsProjective.compl
    have hA : IsProjective {q : Baire | LSat (V (evenB q))
        (update (R (evenB q)) j (oddB q)) (.not φ)} := by
      apply IsProjective.compl; refine ih (fun i => (hV i).comp continuous_evenB) (fun j' => ?_)
      by_cases h : j' = j
      · subst h; simpa using continuous_oddB
      · simp only [uNe h]; exact (hR j').comp continuous_evenB
    have heq2 : {p : Baire | LSat (V p) (R p) (.exReal j (.not φ))} =
        {p : Baire | ∃ y : Baire, interleave p y ∈ {q : Baire | LSat (V (evenB q))
          (update (R (evenB q)) j (oddB q)) (.not φ)}} := by
      ext p; simp [LSat, evenB_interleave, oddB_interleave]
    rw [heq2]; exact IsProjective.proj hA
  | exNat i φ ih =>
    intro V R hV hR
    have hA : IsProjective {q : Baire | LSat (update (V (evenB q)) i (oddB q 0))
        (R (evenB q)) φ} := by
      refine ih (fun i' => ?_) (fun j => (hR j).comp continuous_evenB)
      by_cases h : i' = i
      · subst h; simp only [update_self]; exact (continuous_apply 0).comp continuous_oddB
      · simp only [uNe h]; exact (hV i').comp continuous_evenB
    have heq : {p : Baire | LSat (V p) (R p) (.exNat i φ)} =
        {p : Baire | ∃ y : Baire, interleave p y ∈ {q : Baire |
          LSat (update (V (evenB q)) i (oddB q 0)) (R (evenB q)) φ}} := by
      ext p; simp only [mem_ofPred_eq, LSat, evenB_interleave, oddB_interleave]
      exact ⟨fun ⟨n, hn⟩ => ⟨fun _ => n, hn⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩
    rw [heq]; exact IsProjective.proj hA
  | allNat i φ ih =>
    intro V R hV hR
    have heq : {p : Baire | LSat (V p) (R p) (.allNat i φ)} =
        ({p : Baire | LSat (V p) (R p) (.exNat i (.not φ))})ᶜ := by
      ext p; simp [LSat]
    rw [heq]; apply IsProjective.compl
    have hA : IsProjective {q : Baire | LSat (update (V (evenB q)) i (oddB q 0))
        (R (evenB q)) (.not φ)} := by
      apply IsProjective.compl; refine ih (fun i' => ?_) (fun j => (hR j).comp continuous_evenB)
      by_cases h : i' = i
      · subst h; simp only [update_self]; exact (continuous_apply 0).comp continuous_oddB
      · simp only [uNe h]; exact (hV i').comp continuous_evenB
    have heq2 : {p : Baire | LSat (V p) (R p) (.exNat i (.not φ))} =
        {p : Baire | ∃ y : Baire, interleave p y ∈ {q : Baire |
          LSat (update (V (evenB q)) i (oddB q 0)) (R (evenB q)) (.not φ)}} := by
      ext p; simp only [mem_ofPred_eq, LSat, evenB_interleave, oddB_interleave]
      exact ⟨fun ⟨n, hn⟩ => ⟨fun _ => n, hn⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩
    rw [heq2]; exact IsProjective.proj hA

/-! #### Variable bounds, substitution, and `LightSigma` / `LightPi` hierarchy -/
def LTerm.maxNat : LTerm → ℕ
  | .const _ => 0
  | .nvar i => i + 1
  | .add t₁ t₂ => max t₁.maxNat t₂.maxNat
  | .mul t₁ t₂ => max t₁.maxNat t₂.maxNat
  | .app _ t => t.maxNat
def LTerm.maxReal : LTerm → ℕ
  | .const _ => 0
  | .nvar _ => 0
  | .add t₁ t₂ => max t₁.maxReal t₂.maxReal
  | .mul t₁ t₂ => max t₁.maxReal t₂.maxReal
  | .app j t => max (j + 1) t.maxReal
def LForm.maxNat : LForm → ℕ
  | .eq t₁ t₂ => max t₁.maxNat t₂.maxNat
  | .le t₁ t₂ => max t₁.maxNat t₂.maxNat
  | .not φ => φ.maxNat
  | .and φ ψ => max φ.maxNat ψ.maxNat
  | .allNat i φ => max (i + 1) φ.maxNat
  | .exNat i φ => max (i + 1) φ.maxNat
  | .allReal _ φ => φ.maxNat
  | .exReal _ φ => φ.maxNat
def LForm.maxReal : LForm → ℕ
  | .eq t₁ t₂ => max t₁.maxReal t₂.maxReal
  | .le t₁ t₂ => max t₁.maxReal t₂.maxReal
  | .not φ => φ.maxReal
  | .and φ ψ => max φ.maxReal ψ.maxReal
  | .allNat _ φ => φ.maxReal
  | .exNat _ φ => φ.maxReal
  | .allReal j φ => max (j + 1) φ.maxReal
  | .exReal j φ => max (j + 1) φ.maxReal
lemma leval_congr {t : LTerm} {v₁ v₂ : ℕ → ℕ} {r₁ r₂ : ℕ → Baire}
    (hv : ∀ i < t.maxNat, v₁ i = v₂ i) (hr : ∀ j < t.maxReal, r₁ j = r₂ j) :
    LEval v₁ r₁ t = LEval v₂ r₂ t := by
  induction t with
  | const _ => rfl
  | nvar i => exact hv i (by simp [LTerm.maxNat])
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [LEval, LTerm.maxNat, LTerm.maxReal] at *
    rw [ih₁ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_left _ _)))
            (fun j hj => hr j (lt_of_lt_of_le hj (le_max_left _ _))),
        ih₂ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_right _ _)))
            (fun j hj => hr j (lt_of_lt_of_le hj (le_max_right _ _)))]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [LEval, LTerm.maxNat, LTerm.maxReal] at *
    rw [ih₁ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_left _ _)))
            (fun j hj => hr j (lt_of_lt_of_le hj (le_max_left _ _))),
        ih₂ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_right _ _)))
            (fun j hj => hr j (lt_of_lt_of_le hj (le_max_right _ _)))]
  | app j t ih =>
    simp only [LEval, LTerm.maxNat, LTerm.maxReal] at *
    rw [hr j (lt_of_lt_of_le (lt_succ_self j) (le_max_left _ _)),
        ih hv (fun j' hj' => hr j' (lt_of_lt_of_le hj' (le_max_right _ _)))]
lemma lsat_congr {φ : LForm} :
    ∀ {v₁ v₂ : ℕ → ℕ} {r₁ r₂ : ℕ → Baire},
      (∀ i < φ.maxNat, v₁ i = v₂ i) → (∀ j < φ.maxReal, r₁ j = r₂ j) →
      (LSat v₁ r₁ φ ↔ LSat v₂ r₂ φ) := by
  induction φ with
  | eq t₁ t₂ =>
    intro v₁ v₂ r₁ r₂ hv hr
    simp only [LSat, LForm.maxNat, LForm.maxReal] at *
    rw [leval_congr (fun i hi => hv i (lt_of_lt_of_le hi (le_max_left _ _)))
                    (fun j hj => hr j (lt_of_lt_of_le hj (le_max_left _ _))),
        leval_congr (fun i hi => hv i (lt_of_lt_of_le hi (le_max_right _ _)))
                    (fun j hj => hr j (lt_of_lt_of_le hj (le_max_right _ _)))]
  | le t₁ t₂ =>
    intro v₁ v₂ r₁ r₂ hv hr
    simp only [LSat, LForm.maxNat, LForm.maxReal] at *
    rw [leval_congr (fun i hi => hv i (lt_of_lt_of_le hi (le_max_left _ _)))
                    (fun j hj => hr j (lt_of_lt_of_le hj (le_max_left _ _))),
        leval_congr (fun i hi => hv i (lt_of_lt_of_le hi (le_max_right _ _)))
                    (fun j hj => hr j (lt_of_lt_of_le hj (le_max_right _ _)))]
  | not φ ih =>
    intro v₁ v₂ r₁ r₂ hv hr; exact not_congr (ih hv hr)
  | and φ ψ ih₁ ih₂ =>
    intro v₁ v₂ r₁ r₂ hv hr
    simp only [LSat, LForm.maxNat, LForm.maxReal] at *
    exact and_congr
      (ih₁ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_left _ _)))
           (fun j hj => hr j (lt_of_lt_of_le hj (le_max_left _ _))))
      (ih₂ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_right _ _)))
           (fun j hj => hr j (lt_of_lt_of_le hj (le_max_right _ _))))
  | allNat i φ ih =>
    intro v₁ v₂ r₁ r₂ hv hr; refine forall_congr' fun n => ih (fun i' hi' => ?_) hr
    by_cases h : i' = i
    · subst h; simp
    · simp only [uNe h]; exact hv i' (lt_of_lt_of_le hi' (le_max_right _ _))
  | exNat i φ ih =>
    intro v₁ v₂ r₁ r₂ hv hr; refine exists_congr fun n => ih (fun i' hi' => ?_) hr
    by_cases h : i' = i
    · subst h; simp
    · simp only [uNe h]; exact hv i' (lt_of_lt_of_le hi' (le_max_right _ _))
  | allReal j φ ih =>
    intro v₁ v₂ r₁ r₂ hv hr; refine forall_congr' fun y => ih hv (fun j' hj' => ?_)
    by_cases h : j' = j
    · subst h; simp
    · simp only [uNe h]; exact hr j' (lt_of_lt_of_le hj' (le_max_right _ _))
  | exReal j φ ih =>
    intro v₁ v₂ r₁ r₂ hv hr; refine exists_congr fun y => ih hv (fun j' hj' => ?_)
    by_cases h : j' = j
    · subst h; simp
    · simp only [uNe h]; exact hr j' (lt_of_lt_of_le hj' (le_max_right _ _))
/-- Replace every occurrence of real variable `j` (`app j t`) by `app j' (f t)`. -/
def LTerm.mapApp (j j' : ℕ) (f : LTerm → LTerm) : LTerm → LTerm
  | .const c => .const c
  | .nvar i => .nvar i
  | .add t₁ t₂ => .add (t₁.mapApp j j' f) (t₂.mapApp j j' f)
  | .mul t₁ t₂ => .mul (t₁.mapApp j j' f) (t₂.mapApp j j' f)
  | .app k t =>
    let t' := t.mapApp j j' f
    if k = j then .app j' (f t') else .app k t'
def LForm.mapApp (j j' : ℕ) (f : LTerm → LTerm) : LForm → LForm
  | .eq t₁ t₂ => .eq (t₁.mapApp j j' f) (t₂.mapApp j j' f)
  | .le t₁ t₂ => .le (t₁.mapApp j j' f) (t₂.mapApp j j' f)
  | .not φ => .not (φ.mapApp j j' f)
  | .and φ ψ => .and (φ.mapApp j j' f) (ψ.mapApp j j' f)
  | .allNat i φ => .allNat i (φ.mapApp j j' f)
  | .exNat i φ => .exNat i (φ.mapApp j j' f)
  | .allReal k φ => if k = j then .allReal k φ else .allReal k (φ.mapApp j j' f)
  | .exReal k φ => if k = j then .exReal k φ else .exReal k (φ.mapApp j j' f)
lemma leval_mapApp (t : LTerm) (j j' : ℕ) (f : LTerm → LTerm) (g : ℕ → ℕ)
    (v : ℕ → ℕ) (r : ℕ → Baire)
    (hf : ∀ s, LEval v r (f s) = g (LEval v r s)) :
    LEval v r (t.mapApp j j' f) = LEval v (update r j (fun n => r j' (g n))) t := by
  induction t with
  | const _ => rfl
  | nvar _ => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [LTerm.mapApp, LEval, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [LTerm.mapApp, LEval, ih₁, ih₂]
  | app k s ih =>
    simp only [LTerm.mapApp, LEval]
    split_ifs with h
    · subst h; simp [LEval, hf, ih]
    · simp [LEval, uNe h, ih]
def LForm.isArith : LForm → Prop
  | .eq _ _ => True
  | .le _ _ => True
  | .not φ => φ.isArith
  | .and φ ψ => φ.isArith ∧ ψ.isArith
  | .allNat _ φ => φ.isArith
  | .exNat _ φ => φ.isArith
  | .allReal _ _ => False
  | .exReal _ _ => False
lemma LForm.isArith_mapApp {φ : LForm} (h : φ.isArith) (j j' : ℕ) (f : LTerm → LTerm) :
    (φ.mapApp j j' f).isArith := by
  induction φ with
  | eq _ _ | le _ _ => trivial
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | allNat _ _ ih | exNat _ _ ih => exact ih h
  | allReal _ _ | exReal _ _ => exact h.elim
def LForm.noBindNat (i₀ : ℕ) : LForm → Prop
  | .eq _ _ | .le _ _ => True
  | .not φ => φ.noBindNat i₀
  | .and φ ψ => φ.noBindNat i₀ ∧ ψ.noBindNat i₀
  | .allNat i φ | .exNat i φ => i ≠ i₀ ∧ φ.noBindNat i₀
  | .allReal _ φ | .exReal _ φ => φ.noBindNat i₀
def LForm.noBindReal (j₀ : ℕ) : LForm → Prop
  | .eq _ _ | .le _ _ => True
  | .not φ => φ.noBindReal j₀
  | .and φ ψ => φ.noBindReal j₀ ∧ ψ.noBindReal j₀
  | .allNat _ φ | .exNat _ φ => φ.noBindReal j₀
  | .allReal j φ | .exReal j φ => j ≠ j₀ ∧ φ.noBindReal j₀
lemma lsat_mapApp_gen {φ : LForm} (j j' : ℕ) (f : LTerm → LTerm) (g : ℕ → ℕ)
    (hnb : φ.noBindReal j')
    (hf_indep : ∀ v r s, LEval v r (f s) = g (LEval v r s)) :
    ∀ v r, LSat v r (φ.mapApp j j' f) ↔
      LSat v (update r j (fun n => r j' (g n))) φ := by
  induction φ with
  | eq t₁ t₂ =>
    intro v r; simp [LForm.mapApp, LSat, leval_mapApp _ j j' f g v r (hf_indep v r)]
  | le t₁ t₂ =>
    intro v r; simp [LForm.mapApp, LSat, leval_mapApp _ j j' f g v r (hf_indep v r)]
  | not φ ih =>
    intro v r; exact not_congr (ih hnb v r)
  | and φ ψ ih₁ ih₂ =>
    intro v r; exact and_congr (ih₁ hnb.1 v r) (ih₂ hnb.2 v r)
  | allNat i φ ih =>
    intro v r; exact forall_congr' fun n => ih hnb (update v i n) r
  | exNat i φ ih =>
    intro v r; exact exists_congr fun n => ih hnb (update v i n) r
  | allReal k φ ih =>
    intro v r; simp only [LForm.mapApp]
    split_ifs with hk
    · subst hk; refine forall_congr' fun y => ?_; simp [update_idem]
    · refine forall_congr' fun y => ?_; rw [ih hnb.2 v (update r k y)]
      have hne : k ≠ j' := hnb.1; rw [uNe hne.symm, update_comm hk]
  | exReal k φ ih =>
    intro v r; simp only [LForm.mapApp]
    split_ifs with hk
    · subst hk; refine exists_congr fun y => ?_; simp [update_idem]
    · refine exists_congr fun y => ?_; rw [ih hnb.2 v (update r k y)]
      have hne : k ≠ j' := hnb.1; rw [uNe hne.symm, update_comm hk]
def injPair (n t : ℕ) : ℕ := (n + t) * (n + t + 1) + 2 * n
def injPairTerm (tn tt : LTerm) : LTerm :=
  .add (.mul (.add tn tt) (.add (.add tn tt) (.const 1))) (.add tn tn)
lemma leval_injPairTerm (v r tn tt) :
    LEval v r (injPairTerm tn tt) = injPair (LEval v r tn) (LEval v r tt) := by
  simp [injPairTerm, injPair, LEval]; ring
lemma injPair_inj {n₁ t₁ n₂ t₂ : ℕ} (h : injPair n₁ t₁ = injPair n₂ t₂) :
    n₁ = n₂ ∧ t₁ = t₂ := by
  have h1 : cPair n₁ t₁ = cPair n₂ t₂ := by
    have c1 := cPair_two_mul n₁ t₁; have c2 := cPair_two_mul n₂ t₂; unfold injPair at h; omega
  exact cPair_inj h1
lemma lsat_mapApp_injPair {φ : LForm} (j j' i₀ : ℕ)
    (hnbR : φ.noBindReal j') (hnbN : φ.noBindNat i₀) :
    ∀ v r, LSat v r (φ.mapApp j j' (injPairTerm (.nvar i₀))) ↔
      LSat v (update r j (fun t => r j' (injPair (v i₀) t))) φ := by
  induction φ with
  | eq t₁ t₂ =>
    intro v r
    have hf : ∀ s, LEval v r (injPairTerm (.nvar i₀) s) = injPair (v i₀) (LEval v r s) :=
      fun s => by rw [leval_injPairTerm]; rfl
    simp [LForm.mapApp, LSat, leval_mapApp _ j j' _ _ v r hf]
  | le t₁ t₂ =>
    intro v r
    have hf : ∀ s, LEval v r (injPairTerm (.nvar i₀) s) = injPair (v i₀) (LEval v r s) :=
      fun s => by rw [leval_injPairTerm]; rfl
    simp [LForm.mapApp, LSat, leval_mapApp _ j j' _ _ v r hf]
  | not φ ih =>
    intro v r; exact not_congr (ih hnbR hnbN v r)
  | and φ ψ ih₁ ih₂ =>
    intro v r; exact and_congr (ih₁ hnbR.1 hnbN.1 v r) (ih₂ hnbR.2 hnbN.2 v r)
  | allNat i φ ih =>
    intro v r; refine forall_congr' fun n => ?_
    rw [ih hnbR hnbN.2 (update v i n) r]; rw [uNe hnbN.1.symm]
  | exNat i φ ih =>
    intro v r; refine exists_congr fun n => ?_
    rw [ih hnbR hnbN.2 (update v i n) r]; rw [uNe hnbN.1.symm]
  | allReal k φ ih =>
    intro v r; simp only [LForm.mapApp]
    split_ifs with hk
    · subst hk; exact forall_congr' fun y => by simp [update_idem]
    · refine forall_congr' fun y => ?_; rw [ih hnbR.2 hnbN v (update r k y)]
      rw [uNe hnbR.1.symm, update_comm hk]
  | exReal k φ ih =>
    intro v r; simp only [LForm.mapApp]
    split_ifs with hk
    · subst hk; exact exists_congr fun y => by simp [update_idem]
    · refine exists_congr fun y => ?_; rw [ih hnbR.2 hnbN v (update r k y)]
      rw [uNe hnbR.1.symm, update_comm hk]

/-! #### Prenex `LSigma` / `LPi` hierarchy and closure properties -/
mutual
def IsSigmaForm : ℕ → LForm → Prop
  | 0, φ => φ.isArith
  | k + 1, .exReal _ φ => IsPiForm k φ
  | _ + 1, _ => False
def IsPiForm : ℕ → LForm → Prop
  | 0, φ => φ.isArith
  | k + 1, .allReal _ φ => IsSigmaForm k φ
  | _ + 1, _ => False
end
def LSigma (k : ℕ) (P : (ℕ → ℕ) → (ℕ → Baire) → Prop) : Prop :=
  ∃ φ : LForm, IsSigmaForm k φ ∧ ∀ v r, P v r ↔ LSat v r φ
def LPi (k : ℕ) (P : (ℕ → ℕ) → (ℕ → Baire) → Prop) : Prop :=
  ∃ φ : LForm, IsPiForm k φ ∧ ∀ v r, P v r ↔ LSat v r φ
lemma LSigma.iff_ext {k : ℕ} {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LSigma k P) (h : ∀ v r, P v r ↔ Q v r) : LSigma k Q := by
  rcases hP with ⟨φ, hφ, hsat⟩; exact ⟨φ, hφ, fun v r => (h v r).symm.trans (hsat v r)⟩
lemma LPi.iff_ext {k : ℕ} {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LPi k P) (h : ∀ v r, P v r ↔ Q v r) : LPi k Q := by
  rcases hP with ⟨φ, hφ, hsat⟩; exact ⟨φ, hφ, fun v r => (h v r).symm.trans (hsat v r)⟩
lemma noBindReal_of_le {φ : LForm} {j : ℕ} (h : φ.maxReal ≤ j) : φ.noBindReal j := by
  induction φ with
  | eq _ _ | le _ _ => trivial
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ =>
    simp [LForm.maxReal] at h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | allNat _ _ ih | exNat _ _ ih => exact ih h
  | allReal k _ ih | exReal k _ ih =>
    simp [LForm.maxReal] at h; exact ⟨by omega, ih h.2⟩
lemma noBindNat_of_le {φ : LForm} {i : ℕ} (h : φ.maxNat ≤ i) : φ.noBindNat i := by
  induction φ with
  | eq _ _ | le _ _ => trivial
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ =>
    simp [LForm.maxNat] at h; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | allReal _ _ ih | exReal _ _ ih => exact ih h
  | allNat k _ ih | exNat k _ ih =>
    simp [LForm.maxNat] at h; exact ⟨by omega, ih h.2⟩
/-- Negate a prenex formula while flipping `IsSigmaForm k` and `IsPiForm k`. -/
def LForm.negPrenex : LForm → LForm
  | .exReal j φ => .allReal j φ.negPrenex
  | .allReal j φ => .exReal j φ.negPrenex
  | φ => .not φ
lemma isSigma_negPrenex : ∀ k φ, IsPiForm k φ → IsSigmaForm k φ.negPrenex
  | 0, φ, h => by
    cases φ <;> simp [LForm.negPrenex, IsSigmaForm, IsPiForm, LForm.isArith] at h ⊢ <;> exact h
  | k + 1, .allReal j φ, h => isPi_negPrenex k φ h
  | _ + 1, .eq _ _, h | _ + 1, .le _ _, h | _ + 1, .not _, h | _ + 1, .and _ _, h
  | _ + 1, .allNat _ _, h | _ + 1, .exNat _ _, h | _ + 1, .exReal _ _, h => h.elim
where
  isPi_negPrenex : ∀ k φ, IsSigmaForm k φ → IsPiForm k φ.negPrenex
    | 0, φ, h => by
      cases φ <;> simp [LForm.negPrenex, IsSigmaForm, IsPiForm, LForm.isArith] at h ⊢ <;> exact h
    | k + 1, .exReal j φ, h => isSigma_negPrenex k φ h
    | _ + 1, .eq _ _, h | _ + 1, .le _ _, h | _ + 1, .not _, h | _ + 1, .and _ _, h
    | _ + 1, .allNat _ _, h | _ + 1, .exNat _ _, h | _ + 1, .allReal _ _, h => h.elim
lemma lsat_negPrenex (φ : LForm) : ∀ v r, LSat v r φ.negPrenex ↔ ¬ LSat v r φ := by
  induction φ with
  | exReal j φ ih =>
    intro v r; simp [LForm.negPrenex, LSat, ih]
  | allReal j φ ih =>
    intro v r; simp [LForm.negPrenex, LSat, ih]
  | _ => intro v r; rfl
lemma LSigma.not {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (hP : LSigma k P) :
    LPi k (fun v r => ¬ P v r) := by
  rcases hP with ⟨φ, hφ, hsat⟩
  exact ⟨φ.negPrenex, isSigma_negPrenex.isPi_negPrenex k φ hφ,
    fun v r => (not_congr (hsat v r)).trans (lsat_negPrenex φ v r).symm⟩
lemma LPi.not {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (hP : LPi k P) :
    LSigma k (fun v r => ¬ P v r) := by
  rcases hP with ⟨φ, hφ, hsat⟩
  exact ⟨φ.negPrenex, isSigma_negPrenex k φ hφ,
    fun v r => (not_congr (hsat v r)).trans (lsat_negPrenex φ v r).symm⟩
lemma LSigma.exReal {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (j : ℕ) (hP : LPi k P) :
    LSigma (k + 1) (fun v r => ∃ y : Baire, P v (update r j y)) := by
  rcases hP with ⟨φ, hφ, hsat⟩; exact ⟨.exReal j φ, hφ, fun v r => exists_congr fun y => hsat v _⟩
lemma LPi.allReal {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (j : ℕ) (hP : LSigma k P) :
    LPi (k + 1) (fun v r => ∀ y : Baire, P v (update r j y)) := by
  rcases hP with ⟨φ, hφ, hsat⟩
  exact ⟨.allReal j φ, hφ, fun v r => forall_congr' fun y => hsat v _⟩
lemma LSigma.lift_pi {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (hP : LSigma k P) :
    LPi (k + 1) P := by
  rcases hP with ⟨φ, hφ, hsat⟩; let j := φ.maxReal
  refine ⟨.allReal j φ, hφ, fun v r => (hsat v r).trans ?_⟩; simp only [LSat]; constructor
  · intro h y
    exact (lsat_congr (fun _ _ => rfl) (fun j' hj' =>
      (uNe (ne_of_lt hj') y r).symm)).mp h
  · intro h
    exact (lsat_congr (fun _ _ => rfl) (fun j' hj' =>
      (uNe (ne_of_lt hj') (r j) r).symm)).mpr (h (r j))
lemma LPi.lift_sigma {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (hP : LPi k P) :
    LSigma (k + 1) P := by
  rcases hP with ⟨φ, hφ, hsat⟩; let j := φ.maxReal
  refine ⟨.exReal j φ, hφ, fun v r => (hsat v r).trans ?_⟩; simp only [LSat]; constructor
  · intro h
    exact ⟨r j, (lsat_congr (fun _ _ => rfl) (fun j' hj' =>
      (uNe (ne_of_lt hj') (r j) r).symm)).mp h⟩
  · rintro ⟨y, hy⟩
    exact (lsat_congr (fun _ _ => rfl) (fun j' hj' =>
      (uNe (ne_of_lt hj') y r).symm)).mpr hy
mutual
lemma LSigma.mono_succ : ∀ {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop},
    LSigma k P → LSigma (k + 1) P
  | 0, _, h => LPi.lift_sigma h
  | k + 1, _, ⟨.exReal j ψ, hψ, hsat⟩ =>
    (LSigma.exReal j (LPi.mono_succ (k := k) ⟨ψ, hψ, fun _ _ => Iff.rfl⟩)).iff_ext
      fun v r => (hsat v r).symm
  | _ + 1, _, ⟨.eq _ _, h, _⟩ | _ + 1, _, ⟨.le _ _, h, _⟩ | _ + 1, _, ⟨.not _, h, _⟩
  | _ + 1, _, ⟨.and _ _, h, _⟩ | _ + 1, _, ⟨.allNat _ _, h, _⟩ | _ + 1, _, ⟨.exNat _ _, h, _⟩
  | _ + 1, _, ⟨.allReal _ _, h, _⟩ => h.elim
lemma LPi.mono_succ : ∀ {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop},
    LPi k P → LPi (k + 1) P
  | 0, _, h => LSigma.lift_pi h
  | k + 1, _, ⟨.allReal j ψ, hψ, hsat⟩ =>
    (LPi.allReal j (LSigma.mono_succ (k := k) ⟨ψ, hψ, fun _ _ => Iff.rfl⟩)).iff_ext
      fun v r => (hsat v r).symm
  | _ + 1, _, ⟨.eq _ _, h, _⟩ | _ + 1, _, ⟨.le _ _, h, _⟩ | _ + 1, _, ⟨.not _, h, _⟩
  | _ + 1, _, ⟨.and _ _, h, _⟩ | _ + 1, _, ⟨.allNat _ _, h, _⟩ | _ + 1, _, ⟨.exNat _ _, h, _⟩
  | _ + 1, _, ⟨.exReal _ _, h, _⟩ => h.elim
end
lemma LSigma.mono {k m : ℕ} (hkm : k ≤ m) {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LSigma k P) : LSigma m P := by
  induction hkm with
  | refl => exact hP
  | step _ ih => exact LSigma.mono_succ ih
lemma LPi.mono {k m : ℕ} (hkm : k ≤ m) {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LPi k P) : LPi m P := by
  induction hkm with
  | refl => exact hP
  | step _ ih => exact LPi.mono_succ ih
mutual
lemma isSigma_mapApp : ∀ {k : ℕ} {φ : LForm}, IsSigmaForm k φ →
    ∀ j j' f, IsSigmaForm k (φ.mapApp j j' f)
  | 0, _, h, j, j', f => LForm.isArith_mapApp h j j' f
  | k + 1, .exReal m ψ, h, j, j', f => by
    simp only [LForm.mapApp]
    split_ifs
    · exact h
    · exact isPi_mapApp h j j' f
  | _ + 1, .eq _ _, h, _, _, _ | _ + 1, .le _ _, h, _, _, _ | _ + 1, .not _, h, _, _, _
  | _ + 1, .and _ _, h, _, _, _ | _ + 1, .allNat _ _, h, _, _, _ | _ + 1, .exNat _ _, h, _, _, _
  | _ + 1, .allReal _ _, h, _, _, _ => h.elim
lemma isPi_mapApp : ∀ {k : ℕ} {φ : LForm}, IsPiForm k φ →
    ∀ j j' f, IsPiForm k (φ.mapApp j j' f)
  | 0, _, h, j, j', f => LForm.isArith_mapApp h j j' f
  | k + 1, .allReal m ψ, h, j, j', f => by
    simp only [LForm.mapApp]
    split_ifs
    · exact h
    · exact isSigma_mapApp h j j' f
  | _ + 1, .eq _ _, h, _, _, _ | _ + 1, .le _ _, h, _, _, _ | _ + 1, .not _, h, _, _, _
  | _ + 1, .and _ _, h, _, _, _ | _ + 1, .allNat _ _, h, _, _, _ | _ + 1, .exNat _ _, h, _, _, _
  | _ + 1, .exReal _ _, h, _, _, _ => h.elim
end
lemma LForm.noBindReal_mapApp {φ : LForm} {j j' k : ℕ} {f : LTerm → LTerm}
    (h : φ.noBindReal k) : (φ.mapApp j j' f).noBindReal k := by
  induction φ with
  | eq _ _ | le _ _ => trivial
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | allNat _ _ ih | exNat _ _ ih => exact ih h
  | allReal m _ ih | exReal m _ ih =>
    simp only [LForm.mapApp]
    split_ifs
    · exact h
    · exact ⟨h.1, ih h.2⟩
/-- Contract two consecutive `∃` real quantifiers into one via `evenB` / `oddB`! -/
lemma LSigma.contract_exReal {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (j₁ _j₂ : ℕ) (hP : LSigma (k + 1) P) :
    LSigma (k + 1) (fun v r => ∃ y : Baire, P v (update r j₁ y)) := by
  rcases hP with ⟨φ, hφ, hsat⟩
  cases φ with
  | exReal j ψ =>
    let jNew := max (max j₁ j) ψ.maxReal + 1; let fEven : LTerm → LTerm := fun t => .add t t
    let fOdd : LTerm → LTerm := fun t => .add (.add t t) (.const 1)
    by_cases hjj : j = j₁
    · subst hjj; refine ⟨.exReal j ψ, hφ, fun v r => ?_⟩; simp only [LSat]; constructor
      · rintro ⟨y, hy⟩; rcases (hsat v _).mp hy with ⟨z, hz⟩
        exact ⟨z, by simpa [update_idem] using hz⟩
      · rintro ⟨z, hz⟩; exact ⟨z, (hsat v _).mpr ⟨z, by simpa [update_idem] using hz⟩⟩
    · let ψ₁ := ψ.mapApp j jNew fOdd; let ψ₂ := ψ₁.mapApp j₁ jNew fEven
      have hnb1 : ψ.noBindReal jNew := noBindReal_of_le (by omega)
      have hnb2 : ψ₁.noBindReal jNew := LForm.noBindReal_mapApp hnb1
      refine ⟨.exReal jNew ψ₂, isPi_mapApp (isPi_mapApp hφ _ _ _) _ _ _, fun v r => ?_⟩
      simp only [LSat]
      have heval : ∀ w : Baire, LSat v (update r jNew w) ψ₂ ↔
          LSat v (update (update r j₁ (evenB w)) j (oddB w)) ψ := by
        intro w
        rw [lsat_mapApp_gen j₁ jNew fEven (fun n => 2 * n) hnb2
              (fun _ _ _ => by simp [fEven, LEval]; omega)]
        rw [lsat_mapApp_gen j jNew fOdd (fun n => 2 * n + 1) hnb1
              (fun _ _ _ => by simp [fOdd, LEval]; omega)]
        apply lsat_congr (fun _ _ => rfl); intro m hm; have hmNew : m ≠ jNew := by omega
        by_cases hmj : m = j
        · subst hmj; have hj1New : jNew ≠ j₁ := by omega
          funext n
          simp [uNe hj1New, oddB]
        · by_cases hmj1 : m = j₁
          · subst hmj1; simp only [uNe hmj, update_self]; rfl
          · simp [uNe hmj, uNe hmj1, uNe hmNew]
      constructor
      · rintro ⟨y, hy⟩; rcases (hsat v _).mp hy with ⟨z, hz⟩
        refine ⟨interleave y z, (heval (interleave y z)).mpr ?_⟩
        rwa [evenB_interleave, oddB_interleave]
      · rintro ⟨w, hw⟩; exact ⟨evenB w, (hsat v _).mpr ⟨oddB w, (heval w).mp hw⟩⟩
  | _ => exact hφ.elim
lemma LPi.contract_allReal {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (j₁ : ℕ) (hP : LPi (k + 1) P) :
    LPi (k + 1) (fun v r => ∀ y : Baire, P v (update r j₁ y)) := by
  have h := (LSigma.contract_exReal j₁ 0 hP.not).not; exact h.iff_ext fun v r => by simp
mutual
lemma LSigma.and : ∀ {k : ℕ} {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop},
    LSigma k P → LSigma k Q → LSigma k (fun v r => P v r ∧ Q v r)
  | 0, _, _, ⟨φ, hφ, hs1⟩, ⟨ψ, hψ, hs2⟩ =>
    ⟨.and φ ψ, ⟨hφ, hψ⟩, fun v r => and_congr (hs1 v r) (hs2 v r)⟩
  | k + 1, _, _, ⟨.exReal j₁ φ, hφ, hs1⟩, ⟨.exReal j₂ ψ, hψ, hs2⟩ => by
    let m₁ := max φ.maxReal ψ.maxReal + 1; let m₂ := m₁ + 1
    let φ' := φ.mapApp j₁ m₁ id; let ψ' := ψ.mapApp j₂ m₂ id
    have hnb1 : φ.noBindReal m₁ := noBindReal_of_le (by omega)
    have hnb2 : ψ.noBindReal m₂ := noBindReal_of_le (by omega)
    have hP' : LPi k (fun v r => LSat v r φ') := ⟨φ', isPi_mapApp hφ _ _ _, fun _ _ => Iff.rfl⟩
    have hQ' : LPi k (fun v r => LSat v r ψ') := ⟨ψ', isPi_mapApp hψ _ _ _, fun _ _ => Iff.rfl⟩
    have hboth := LPi.and hP' hQ'; have hex1 := LSigma.exReal m₂ hboth
    have hex2 := LSigma.contract_exReal m₁ 0 hex1; refine hex2.iff_ext fun v r => ?_; constructor
    · rintro ⟨y₁, y₂, h1, h2⟩
      have ha : LSat v (update r j₁ y₁) φ := by
        rw [lsat_mapApp_gen j₁ m₁ id id hnb1 (fun _ _ _ => rfl)] at h1
        refine (lsat_congr (fun _ _ => rfl) fun m hm => ?_).mp h1
        by_cases h : m = j₁
        · subst h; simp [uNe (by omega : m₁ ≠ m₂)]
        · simp [uNe h, uNe (by omega : m ≠ m₁), uNe (by omega : m ≠ m₂)]
      have hb : LSat v (update r j₂ y₂) ψ := by
        rw [lsat_mapApp_gen j₂ m₂ id id hnb2 (fun _ _ _ => rfl)] at h2
        refine (lsat_congr (fun _ _ => rfl) fun m hm => ?_).mp h2
        by_cases h : m = j₂
        · subst h; simp
        · simp [uNe h, uNe (by omega : m ≠ m₁), uNe (by omega : m ≠ m₂)]
      exact ⟨(hs1 v r).mpr ⟨y₁, ha⟩, (hs2 v r).mpr ⟨y₂, hb⟩⟩
    · rintro ⟨h1, h2⟩; rcases (hs1 v r).mp h1 with ⟨y₁, hy₁⟩
      rcases (hs2 v r).mp h2 with ⟨y₂, hy₂⟩; refine ⟨y₁, y₂, ?_, ?_⟩
      · rw [lsat_mapApp_gen j₁ m₁ id id hnb1 (fun _ _ _ => rfl)]
        refine (lsat_congr (fun _ _ => rfl) fun m hm => ?_).mpr hy₁
        by_cases h : m = j₁
        · subst h; simp [uNe (by omega : m₁ ≠ m₂)]
        · simp [uNe h, uNe (by omega : m ≠ m₁), uNe (by omega : m ≠ m₂)]
      · rw [lsat_mapApp_gen j₂ m₂ id id hnb2 (fun _ _ _ => rfl)]
        refine (lsat_congr (fun _ _ => rfl) fun m hm => ?_).mpr hy₂
        by_cases h : m = j₂
        · subst h; simp
        · simp [uNe h, uNe (by omega : m ≠ m₁), uNe (by omega : m ≠ m₂)]
  | _ + 1, _, _, ⟨.eq _ _, h, _⟩, _ | _ + 1, _, _, ⟨.le _ _, h, _⟩, _
  | _ + 1, _, _, ⟨.not _, h, _⟩, _ | _ + 1, _, _, ⟨.and _ _, h, _⟩, _
  | _ + 1, _, _, ⟨.allNat _ _, h, _⟩, _ | _ + 1, _, _, ⟨.exNat _ _, h, _⟩, _
  | _ + 1, _, _, ⟨.allReal _ _, h, _⟩, _ => h.elim
  | _ + 1, _, _, ⟨.exReal _ _, _, _⟩, ⟨.eq _ _, h, _⟩
  | _ + 1, _, _, ⟨.exReal _ _, _, _⟩, ⟨.le _ _, h, _⟩
  | _ + 1, _, _, ⟨.exReal _ _, _, _⟩, ⟨.not _, h, _⟩
  | _ + 1, _, _, ⟨.exReal _ _, _, _⟩, ⟨.and _ _, h, _⟩
  | _ + 1, _, _, ⟨.exReal _ _, _, _⟩, ⟨.allNat _ _, h, _⟩
  | _ + 1, _, _, ⟨.exReal _ _, _, _⟩, ⟨.exNat _ _, h, _⟩
  | _ + 1, _, _, ⟨.exReal _ _, _, _⟩, ⟨.allReal _ _, h, _⟩ => h.elim
lemma LPi.and : ∀ {k : ℕ} {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop},
    LPi k P → LPi k Q → LPi k (fun v r => P v r ∧ Q v r)
  | 0, _, _, ⟨φ, hφ, hs1⟩, ⟨ψ, hψ, hs2⟩ =>
    ⟨.and φ ψ, ⟨hφ, hψ⟩, fun v r => and_congr (hs1 v r) (hs2 v r)⟩
  | k + 1, _, _, ⟨.allReal j₁ φ, hφ, hs1⟩, ⟨.allReal j₂ ψ, hψ, hs2⟩ => by
    let m₁ := max φ.maxReal ψ.maxReal + 1; let φ' := φ.mapApp j₁ m₁ id
    let ψ' := ψ.mapApp j₂ m₁ id; have hnb1 : φ.noBindReal m₁ := noBindReal_of_le (by omega)
    have hnb2 : ψ.noBindReal m₁ := noBindReal_of_le (by omega)
    have hP' : LSigma k (fun v r => LSat v r φ') := ⟨φ', isSigma_mapApp hφ _ _ _,
      fun _ _ => Iff.rfl⟩
    have hQ' : LSigma k (fun v r => LSat v r ψ') := ⟨ψ', isSigma_mapApp hψ _ _ _,
      fun _ _ => Iff.rfl⟩
    have hboth := LPi.allReal m₁ (LSigma.and hP' hQ'); refine hboth.iff_ext fun v r => ?_
    constructor
    · intro h; refine ⟨(hs1 v r).mpr fun y => ?_, (hs2 v r).mpr fun y => ?_⟩
      · have h1 := (h y).1; rw [lsat_mapApp_gen j₁ m₁ id id hnb1 (fun _ _ _ => rfl)] at h1
        refine (lsat_congr (fun _ _ => rfl) fun m hm => ?_).mp h1
        by_cases hm1 : m = j₁
        · subst hm1; simp
        · simp [uNe hm1, uNe (by omega : m ≠ m₁)]
      · have h2 := (h y).2; rw [lsat_mapApp_gen j₂ m₁ id id hnb2 (fun _ _ _ => rfl)] at h2
        refine (lsat_congr (fun _ _ => rfl) fun m hm => ?_).mp h2
        by_cases hm2 : m = j₂
        · subst hm2; simp
        · simp [uNe hm2, uNe (by omega : m ≠ m₁)]
    · rintro ⟨h1, h2⟩ y; refine ⟨?_, ?_⟩
      · rw [lsat_mapApp_gen j₁ m₁ id id hnb1 (fun _ _ _ => rfl)]
        refine (lsat_congr (fun _ _ => rfl) fun m hm => ?_).mpr ((hs1 v r).mp h1 y)
        by_cases hm1 : m = j₁
        · subst hm1; simp
        · simp [uNe hm1, uNe (by omega : m ≠ m₁)]
      · rw [lsat_mapApp_gen j₂ m₁ id id hnb2 (fun _ _ _ => rfl)]
        refine (lsat_congr (fun _ _ => rfl) fun m hm => ?_).mpr ((hs2 v r).mp h2 y)
        by_cases hm2 : m = j₂
        · subst hm2; simp
        · simp [uNe hm2, uNe (by omega : m ≠ m₁)]
  | _ + 1, _, _, ⟨.eq _ _, h, _⟩, _ | _ + 1, _, _, ⟨.le _ _, h, _⟩, _
  | _ + 1, _, _, ⟨.not _, h, _⟩, _ | _ + 1, _, _, ⟨.and _ _, h, _⟩, _
  | _ + 1, _, _, ⟨.allNat _ _, h, _⟩, _ | _ + 1, _, _, ⟨.exNat _ _, h, _⟩, _
  | _ + 1, _, _, ⟨.exReal _ _, h, _⟩, _ => h.elim
  | _ + 1, _, _, ⟨.allReal _ _, _, _⟩, ⟨.eq _ _, h, _⟩
  | _ + 1, _, _, ⟨.allReal _ _, _, _⟩, ⟨.le _ _, h, _⟩
  | _ + 1, _, _, ⟨.allReal _ _, _, _⟩, ⟨.not _, h, _⟩
  | _ + 1, _, _, ⟨.allReal _ _, _, _⟩, ⟨.and _ _, h, _⟩
  | _ + 1, _, _, ⟨.allReal _ _, _, _⟩, ⟨.allNat _ _, h, _⟩
  | _ + 1, _, _, ⟨.allReal _ _, _, _⟩, ⟨.exNat _ _, h, _⟩
  | _ + 1, _, _, ⟨.allReal _ _, _, _⟩, ⟨.exReal _ _, h, _⟩ => h.elim
end
lemma LSigma.or {k : ℕ} {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LSigma k P) (hQ : LSigma k Q) : LSigma k (fun v r => P v r ∨ Q v r) :=
  (LPi.and hP.not hQ.not).not.iff_ext fun v r => by tauto
lemma LPi.or {k : ℕ} {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LPi k P) (hQ : LPi k Q) : LPi k (fun v r => P v r ∨ Q v r) :=
  (LSigma.and hP.not hQ.not).not.iff_ext fun v r => by tauto
def LTerm.substNat (t : LTerm) (i : ℕ) (s : LTerm) : LTerm :=
  match t with
  | .const c => .const c
  | .nvar k => if k = i then s else .nvar k
  | .add t₁ t₂ => .add (t₁.substNat i s) (t₂.substNat i s)
  | .mul t₁ t₂ => .mul (t₁.substNat i s) (t₂.substNat i s)
  | .app j t' => .app j (t'.substNat i s)
def LForm.substNat (φ : LForm) (i : ℕ) (s : LTerm) : LForm :=
  match φ with
  | .eq t₁ t₂ => .eq (t₁.substNat i s) (t₂.substNat i s)
  | .le t₁ t₂ => .le (t₁.substNat i s) (t₂.substNat i s)
  | .not ψ => .not (ψ.substNat i s)
  | .and ψ₁ ψ₂ => .and (ψ₁.substNat i s) (ψ₂.substNat i s)
  | .allNat k ψ => if k = i then .allNat k ψ else .allNat k (ψ.substNat i s)
  | .exNat k ψ => if k = i then .exNat k ψ else .exNat k (ψ.substNat i s)
  | .allReal j ψ => .allReal j (ψ.substNat i s)
  | .exReal j ψ => .exReal j (ψ.substNat i s)
lemma LForm.noBindNat_substNat {φ : LForm} {i k : ℕ} {s : LTerm} (h : φ.noBindNat k) :
    (φ.substNat i s).noBindNat k := by
  induction φ with
  | eq _ _ | le _ _ => trivial
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | allReal _ _ ih | exReal _ _ ih => exact ih h
  | allNat m _ ih | exNat m _ ih =>
    simp only [LForm.substNat]
    split_ifs
    · exact h
    · exact ⟨h.1, ih h.2⟩
lemma LForm.noBindReal_substNat {φ : LForm} {i k : ℕ} {s : LTerm} (h : φ.noBindReal k) :
    (φ.substNat i s).noBindReal k := by
  induction φ with
  | eq _ _ | le _ _ => trivial
  | not _ ih => exact ih h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | allNat _ _ ih | exNat _ _ ih =>
    simp only [LForm.substNat]
    split_ifs <;> [exact h; exact ih h]
  | allReal _ _ ih | exReal _ _ ih => exact ⟨h.1, ih h.2⟩
lemma leval_substNat (t : LTerm) (i i' : ℕ) (v : ℕ → ℕ) (r : ℕ → Baire) :
    LEval v r (t.substNat i (.nvar i')) = LEval (update v i (v i')) r t := by
  induction t with
  | const _ => rfl
  | nvar k =>
    simp only [LTerm.substNat, LEval]
    split_ifs with h
    · subst h; simp [LEval]
    · simp [LEval, uNe h]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [LTerm.substNat, LEval, ih₁, ih₂]
  | app _ _ ih => simp [LTerm.substNat, LEval, ih]
lemma lsat_substNat {φ : LForm} (i i' : ℕ) (hnb : φ.noBindNat i') :
    ∀ v r, LSat v r (φ.substNat i (.nvar i')) ↔ LSat (update v i (v i')) r φ := by
  induction φ with
  | eq _ _ | le _ _ => intro v r; simp [LForm.substNat, LSat, leval_substNat]
  | not _ ih => intro v r; exact not_congr (ih hnb v r)
  | and _ _ ih₁ ih₂ => intro v r; exact and_congr (ih₁ hnb.1 v r) (ih₂ hnb.2 v r)
  | allReal _ _ ih => intro v r; exact forall_congr' fun y => ih hnb v _
  | exReal _ _ ih => intro v r; exact exists_congr fun y => ih hnb v _
  | allNat k φ ih =>
    intro v r; simp only [LForm.substNat]
    split_ifs with hk
    · subst hk; exact forall_congr' fun n => by simp [update_idem]
    · refine forall_congr' fun n => ?_; rw [ih hnb.2 (update v k n) r]
      rw [uNe hnb.1.symm, update_comm hk]
  | exNat k φ ih =>
    intro v r; simp only [LForm.substNat]
    split_ifs with hk
    · subst hk; exact exists_congr fun n => by simp [update_idem]
    · refine exists_congr fun n => ?_; rw [ih hnb.2 (update v k n) r]
      rw [uNe hnb.1.symm, update_comm hk]
mutual
lemma isSigma_substNat : ∀ {k : ℕ} {φ : LForm}, IsSigmaForm k φ →
    ∀ i s, IsSigmaForm k (φ.substNat i s)
  | 0, φ, h, i, s => by
    induction φ with
    | eq _ _ | le _ _ => trivial
    | not _ ih => exact ih h
    | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
    | allNat k _ ih | exNat k _ ih =>
      simp only [LForm.substNat]; split_ifs <;> [exact h; exact ih h]
    | allReal _ _ | exReal _ _ => exact h.elim
  | k + 1, .exReal _ _, h, i, s => isPi_substNat h i s
  | _ + 1, .eq _ _, h, _, _ | _ + 1, .le _ _, h, _, _ | _ + 1, .not _, h, _, _
  | _ + 1, .and _ _, h, _, _ | _ + 1, .allNat _ _, h, _, _ | _ + 1, .exNat _ _, h, _, _
  | _ + 1, .allReal _ _, h, _, _ => h.elim
lemma isPi_substNat : ∀ {k : ℕ} {φ : LForm}, IsPiForm k φ →
    ∀ i s, IsPiForm k (φ.substNat i s)
  | 0, φ, h, i, s => isSigma_substNat (k := 0) h i s
  | k + 1, .allReal _ _, h, i, s => isSigma_substNat h i s
  | _ + 1, .eq _ _, h, _, _ | _ + 1, .le _ _, h, _, _ | _ + 1, .not _, h, _, _
  | _ + 1, .and _ _, h, _, _ | _ + 1, .allNat _ _, h, _, _ | _ + 1, .exNat _ _, h, _, _
  | _ + 1, .exReal _ _, h, _, _ => h.elim
end
mutual
lemma LSigma.allNat : ∀ {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop},
    (i : ℕ) → LSigma k P → LSigma k (fun v r => ∀ n : ℕ, P (update v i n) r)
  | 0, _, i, ⟨φ, hφ, hsat⟩ =>
    ⟨.allNat i φ, hφ, fun v r => forall_congr' fun n => hsat _ r⟩
  | k + 1, _, i, ⟨.exReal j φ, hφ, hsat⟩ => by
    let iNew := max i φ.maxNat + 1; let jNew := max j φ.maxReal + 1
    have hnbN : φ.noBindNat iNew := noBindNat_of_le (by omega)
    let φ₁ := φ.substNat i (.nvar iNew)
    have hnbN1 : φ₁.noBindNat iNew := LForm.noBindNat_substNat hnbN
    have hnbR1 : φ₁.noBindReal jNew := LForm.noBindReal_substNat (noBindReal_of_le (by omega))
    let φ₂ := φ₁.mapApp j jNew (injPairTerm (.nvar iNew))
    have hP2 : LPi k (fun v r => LSat v r φ₂) :=
      ⟨φ₂, isPi_mapApp (isPi_substNat hφ i (.nvar iNew)) _ _ _, fun _ _ => Iff.rfl⟩
    have hall := LPi.allNat iNew hP2; have hex := LSigma.exReal jNew hall
    refine hex.iff_ext fun v r => ?_
    have hstep : ∀ (w : Baire) (n : ℕ), LSat (update v iNew n) (update r jNew w) φ₂ ↔
        LSat (update v i n) (update r j (fun t => w (injPair n t))) φ := by
      intro w n; rw [lsat_mapApp_injPair j jNew iNew hnbR1 hnbN1]
      rw [lsat_substNat i iNew hnbN]; simp only [update_self]; apply lsat_congr
      · intro m hm
        by_cases hmi : m = i
        · subst hmi; simp
        · simp [uNe hmi, uNe (by omega : m ≠ iNew)]
      · intro m hm
        by_cases hmj : m = j
        · subst hmj; simp
        · simp [uNe hmj, uNe (by omega : m ≠ jNew)]
    constructor
    · rintro ⟨w, hw⟩ n; exact (hsat _ r).mpr ⟨fun t => w (injPair n t), (hstep w n).mp (hw n)⟩
    · intro h
      have hch : ∀ n, ∃ y : Baire, LSat (update v i n) (update r j y) φ :=
        fun n => (hsat _ r).mp (h n)
      choose Y hY using hch
      let w : Baire := fun z =>
        if hex : ∃ p : ℕ × ℕ, injPair p.1 p.2 = z then
          Y (Classical.choose hex).1 (Classical.choose hex).2
        else 0
      refine ⟨w, fun n => (hstep w n).mpr ?_⟩
      have hw_eq : (fun t => w (injPair n t)) = Y n := by
        funext t
        have hex : ∃ p : ℕ × ℕ, injPair p.1 p.2 = injPair n t := ⟨(n, t), rfl⟩
        simp only [w, dif_pos hex]; have hinj := injPair_inj (Classical.choose_spec hex)
        rw [hinj.1, hinj.2]
      rw [hw_eq]; exact hY n
  | _ + 1, _, _, ⟨.eq _ _, h, _⟩ | _ + 1, _, _, ⟨.le _ _, h, _⟩ | _ + 1, _, _, ⟨.not _, h, _⟩
  | _ + 1, _, _, ⟨.and _ _, h, _⟩ | _ + 1, _, _, ⟨.allNat _ _, h, _⟩ | _ + 1, _, _, ⟨.exNat _ _, h,
    _⟩
  | _ + 1, _, _, ⟨.allReal _ _, h, _⟩ => h.elim
lemma LPi.allNat : ∀ {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop},
    (i : ℕ) → LPi k P → LPi k (fun v r => ∀ n : ℕ, P (update v i n) r)
  | 0, _, i, ⟨φ, hφ, hsat⟩ =>
    ⟨.allNat i φ, hφ, fun v r => forall_congr' fun n => hsat _ r⟩
  | k + 1, _, i, ⟨.allReal j φ, hφ, hsat⟩ => by
    have h1 := LSigma.allNat i (k := k) ⟨φ, hφ, fun _ _ => Iff.rfl⟩; have h2 := LPi.allReal j h1
    refine h2.iff_ext fun v r => ?_; constructor
    · intro h n; exact (hsat _ r).mpr fun y => h y n
    · intro h y n; exact (hsat _ r).mp (h n) y
  | _ + 1, _, _, ⟨.eq _ _, h, _⟩ | _ + 1, _, _, ⟨.le _ _, h, _⟩ | _ + 1, _, _, ⟨.not _, h, _⟩
  | _ + 1, _, _, ⟨.and _ _, h, _⟩ | _ + 1, _, _, ⟨.allNat _ _, h, _⟩ | _ + 1, _, _, ⟨.exNat _ _, h,
    _⟩
  | _ + 1, _, _, ⟨.exReal _ _, h, _⟩ => h.elim
end
lemma LSigma.exNat {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (i : ℕ) (hP : LSigma k P) :
    LSigma k (fun v r => ∃ n : ℕ, P (update v i n) r) :=
  (LPi.allNat i hP.not).not.iff_ext fun v r => by simp
lemma LPi.exNat {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (i : ℕ) (hP : LPi k P) :
    LPi k (fun v r => ∃ n : ℕ, P (update v i n) r) :=
  (LSigma.allNat i hP.not).not.iff_ext fun v r => by simp
lemma LForm.exists_lsigma (φ : LForm) : ∃ k, LSigma k (fun v r => LSat v r φ) := by
  induction φ with
  | eq t₁ t₂ => exact ⟨0, .eq t₁ t₂, trivial, fun _ _ => Iff.rfl⟩
  | le t₁ t₂ => exact ⟨0, .le t₁ t₂, trivial, fun _ _ => Iff.rfl⟩
  | not φ ih =>
    rcases ih with ⟨k, hk⟩; exact ⟨k + 1, LPi.lift_sigma hk.not⟩
  | and φ ψ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, h1⟩; rcases ih₂ with ⟨k₂, h2⟩
    exact ⟨max k₁ k₂, LSigma.and (h1.mono (le_max_left _ _)) (h2.mono (le_max_right _ _))⟩
  | allNat i φ ih =>
    rcases ih with ⟨k, hk⟩; exact ⟨k, LSigma.allNat i hk⟩
  | exNat i φ ih =>
    rcases ih with ⟨k, hk⟩; exact ⟨k, LSigma.exNat i hk⟩
  | allReal j φ ih =>
    rcases ih with ⟨k, hk⟩; exact ⟨k + 2, LPi.lift_sigma (LPi.allReal j hk)⟩
  | exReal j φ ih =>
    rcases ih with ⟨k, hk⟩; exact ⟨k + 2, LSigma.exReal j (LSigma.lift_pi hk)⟩
lemma LSigma.imp {k : ℕ} {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LPi k P) (hQ : LSigma k Q) : LSigma k (fun v r => P v r → Q v r) :=
  (LSigma.or hP.not hQ).iff_ext fun v r => by tauto
lemma LPi.imp {k : ℕ} {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LSigma k P) (hQ : LPi k Q) : LPi k (fun v r => P v r → Q v r) :=
  (LPi.or hP.not hQ).iff_ext fun v r => by tauto
lemma LSigma.comp_update_real {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LSigma k P) (j j' : ℕ) :
    LSigma k (fun v r => P v (update r j (r j'))) := by
  by_cases hjj : j = j'
  · subst hjj; exact hP.iff_ext fun v r => by simp
  · cases k with
    | zero =>
      rcases hP with ⟨φ, hφ, hsat⟩
      have hnb : φ.noBindReal j' := by
        clear hsat
        induction φ with
        | eq _ _ | le _ _ => trivial
        | not _ ih => exact ih hφ
        | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
        | allNat _ _ ih | exNat _ _ ih => exact ih hφ
        | allReal _ _ | exReal _ _ => exact hφ.elim
      refine ⟨φ.mapApp j j' id, isSigma_mapApp hφ j j' id, fun v r => ?_⟩; dsimp only
      rw [hsat, lsat_mapApp_gen j j' id id hnb (fun _ _ _ => rfl)]; rfl
    | succ k =>
      have heqR : LSigma (k + 1) (fun v r => ∀ n, r j n = r j' n) :=
        (show LSigma 0 (fun v r => ∀ n, r j n = r j' n) from
          ⟨.allNat 0 (.eq (.app j (.nvar 0)) (.app j' (.nvar 0))), trivial,
            fun v r => by simp [LSat, LEval]⟩).mono (Nat.zero_le _)
      have h2 := LSigma.contract_exReal j 0 (LSigma.and heqR hP); refine h2.iff_ext fun v r => ?_
      constructor
      · rintro ⟨y, hy, hPy⟩
        have : y = r j' := funext fun n => by
          simpa [uNe (Ne.symm hjj)] using hy n
        rwa [this] at hPy
      · intro h; exact ⟨r j', fun n => by simp [uNe (Ne.symm hjj)], h⟩
lemma LPi.comp_update_real {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LPi k P) (j j' : ℕ) :
    LPi k (fun v r => P v (update r j (r j'))) :=
  (LSigma.comp_update_real hP.not j j').not.iff_ext fun v r => by simp
lemma LSigma.comp_update_nat {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LSigma k P) (i i' : ℕ) :
    LSigma k (fun v r => P (update v i (v i')) r) := by
  by_cases hii : i = i'
  · subst hii; exact hP.iff_ext fun v r => by simp
  · have heqN : LSigma k (fun v r => v i = v i') :=
      (show LSigma 0 (fun v r => v i = v i') from
        ⟨.eq (.nvar i) (.nvar i'), trivial, fun _ _ => Iff.rfl⟩).mono (Nat.zero_le _)
    have h2 := LSigma.exNat i (LSigma.and heqN hP); refine h2.iff_ext fun v r => ?_; constructor
    · rintro ⟨n, hn, hPn⟩; have : n = v i' := by simpa [uNe (Ne.symm hii)] using hn
      rwa [this] at hPn
    · intro h; exact ⟨v i', by simp [uNe (Ne.symm hii)], h⟩
lemma LPi.comp_update_nat {k : ℕ} {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LPi k P) (i i' : ℕ) :
    LPi k (fun v r => P (update v i (v i')) r) :=
  (LSigma.comp_update_nat hP.not i i').not.iff_ext fun v r => by simp

/-! ### Section 3: Δ¹₁ Coding, Kleene Normal Form, and Kleene--Brouwer Π¹₁ Scale -/
def USigma (k : ℕ) (P : Baire → Prop) : Prop := LSigma k (fun _ r => P (r 0))
def UPi (k : ℕ) (P : Baire → Prop) : Prop := LPi k (fun _ r => P (r 0))
def RSigma (k : ℕ) (R : ℕ → Baire → Baire → Prop) : Prop :=
  LSigma k (fun v r => R (v 0) (r 0) (r 1))
def RPi (k : ℕ) (R : ℕ → Baire → Baire → Prop) : Prop :=
  LPi k (fun v r => R (v 0) (r 0) (r 1))
def LDelta1 (P : (ℕ → ℕ) → (ℕ → Baire) → Prop) : Prop := LSigma 1 P ∧ LPi 1 P
lemma LDelta1.iff_ext {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LDelta1 P) (h : ∀ v r, P v r ↔ Q v r) : LDelta1 Q :=
  ⟨hP.1.iff_ext h, hP.2.iff_ext h⟩
lemma LDelta1.of_arith {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (hP : LSigma 0 P) : LDelta1 P :=
  ⟨hP.mono (Nat.zero_le 1), hP.lift_pi⟩
lemma LDelta1.not {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (hP : LDelta1 P) :
    LDelta1 (fun v r => ¬ P v r) := ⟨hP.2.not, hP.1.not⟩
lemma LDelta1.and {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop} (hP : LDelta1 P) (hQ : LDelta1 Q) :
    LDelta1 (fun v r => P v r ∧ Q v r) := ⟨hP.1.and hQ.1, hP.2.and hQ.2⟩
lemma LDelta1.or {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop} (hP : LDelta1 P) (hQ : LDelta1 Q) :
    LDelta1 (fun v r => P v r ∨ Q v r) := ⟨hP.1.or hQ.1, hP.2.or hQ.2⟩
lemma LDelta1.imp {P Q : (ℕ → ℕ) → (ℕ → Baire) → Prop} (hP : LDelta1 P) (hQ : LDelta1 Q) :
    LDelta1 (fun v r => P v r → Q v r) := ⟨LSigma.imp hP.2 hQ.1, LPi.imp hP.1 hQ.2⟩
lemma LDelta1.allNat {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (i : ℕ) (hP : LDelta1 P) :
    LDelta1 (fun v r => ∀ n : ℕ, P (update v i n) r) :=
  ⟨hP.1.allNat i, hP.2.allNat i⟩
lemma LDelta1.exNat {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (i : ℕ) (hP : LDelta1 P) :
    LDelta1 (fun v r => ∃ n : ℕ, P (update v i n) r) :=
  ⟨hP.1.exNat i, hP.2.exNat i⟩
lemma LDelta1.to_sigma {k : ℕ} (hk : 1 ≤ k) {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LDelta1 P) : LSigma k P := hP.1.mono hk
lemma LDelta1.to_pi {k : ℕ} (hk : 1 ≤ k) {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LDelta1 P) : LPi k P := hP.2.mono hk
def cPF (ta tb tz : LTerm) : LForm :=
  .eq (.add tz tz)
    (.add (.mul (.add ta tb) (.add (.add ta tb) (.const 1))) (.add ta ta))
lemma lsat_cPF (v r ta tb tz) :
    LSat v r (cPF ta tb tz) ↔ cPair (LEval v r ta) (LEval v r tb) = LEval v r tz := by
  rw [cPair_eq_iff]; simp only [cPF, LSat, LEval]; omega
lemma ar_cPF (ta tb tz : LTerm) : (cPF ta tb tz).isArith := trivial
lemma ldelta1_eq_nat (i₁ i₂ : ℕ) : LDelta1 (fun v _ => v i₁ = v i₂) :=
  LDelta1.of_arith ⟨.eq (.nvar i₁) (.nvar i₂), trivial, fun _ _ => Iff.rfl⟩
lemma ldelta1_lt_nat (i₁ i₂ : ℕ) : LDelta1 (fun v _ => v i₁ < v i₂) :=
  LDelta1.of_arith ⟨LForm.lt (.nvar i₁) (.nvar i₂), trivial, fun v r => by simp [LEval]⟩
lemma ldelta1_le_nat (i₁ i₂ : ℕ) : LDelta1 (fun v _ => v i₁ ≤ v i₂) :=
  LDelta1.of_arith ⟨.le (.nvar i₁) (.nvar i₂), trivial, fun _ _ => Iff.rfl⟩

/-! #### Δ¹₁ list decoding via unique trace real -/
def listSteps (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => if listSteps m i = 0 then 0 else (cUnp (listSteps m i - 1)).2
def IsListTrace (m : ℕ) (w : Baire) : Prop :=
  w 0 = m ∧ ∀ i : ℕ,
    (w i = 0 → w (i + 1) = 0) ∧
    (0 < w i → ∃ a b : ℕ, w i = cPair a b + 1 ∧ w (i + 1) = b)
lemma listSteps_isListTrace (m : ℕ) : IsListTrace m (listSteps m) := by
  refine ⟨rfl, fun i => ⟨fun h0 => by simp [listSteps, h0], fun hpos => ?_⟩⟩
  have hne : listSteps m i ≠ 0 := Nat.ne_of_gt hpos
  refine ⟨(cUnp (listSteps m i - 1)).1, (cUnp (listSteps m i - 1)).2, ?_, ?_⟩
  · rw [cP_cUnp]; omega
  · simp [listSteps, hne]
lemma isListTrace_iff (m : ℕ) (w : Baire) : IsListTrace m w ↔ w = listSteps m := by
  constructor
  · rintro ⟨h0, hstep⟩
    funext i
    induction i with
    | zero => exact h0
    | succ i ih =>
      rcases Nat.eq_zero_or_pos (w i) with hz | hpos
      · rw [(hstep i).1 hz]; have hz' : listSteps m i = 0 := ih ▸ hz; simp [listSteps, hz']
      · rcases (hstep i).2 hpos with ⟨a, b, hab, hnext⟩
        have hne : listSteps m i ≠ 0 := by rw [← ih]; omega
        have hsub : listSteps m i - 1 = cPair a b := by rw [← ih]; omega
        simp [listSteps, hne, hsub, cUnp_cP, hnext]
  · rintro rfl; exact listSteps_isListTrace m
lemma listSteps_succ_eq (a b : ℕ) (i : ℕ) :
    listSteps (cPair a b + 1) (i + 1) = listSteps b i := by
  induction i with
  | zero => simp [listSteps, cUnp_cP]
  | succ i ih =>
    conv_lhs => rw [listSteps]
    conv_rhs => rw [listSteps]
    rw [ih]
lemma listSteps_length_iff (m len : ℕ) :
    (decL m).length = len ↔ (∀ i < len, 0 < listSteps m i) ∧ listSteps m len = 0 := by
  induction m using Nat.strong_induction_on generalizing len with
  | h m ih =>
    cases m with
    | zero =>
      simp only [decL, List.length_nil]; constructor
      · rintro rfl; refine ⟨fun i hi => (Nat.not_lt_zero i hi).elim, rfl⟩
      · rintro ⟨h1, _⟩
        by_contra hne
        have hpos : 0 < len := Nat.pos_of_ne_zero (Ne.symm hne); have := h1 0 hpos
        simp [listSteps] at this
    | succ n =>
      have hlt : (cUnp n).2 < n + 1 := Nat.lt_succ_of_le (cUnpair_snd_le n)
      have hdec : decL (n + 1) = (cUnp n).1 :: decL (cUnp n).2 := by simp [decL]
      rw [hdec, List.length_cons]
      have hpair : n + 1 = cPair (cUnp n).1 (cUnp n).2 + 1 := by rw [cP_cUnp]
      cases len with
      | zero =>
        simp [listSteps]
      | succ l =>
        rw [Nat.succ_inj, ih _ hlt l]; constructor
        · rintro ⟨h1, h2⟩; refine ⟨fun i hi => ?_, ?_⟩
          · cases i with
            | zero => simp [listSteps]
            | succ i =>
              rw [hpair, listSteps_succ_eq]; exact h1 i (Nat.lt_of_succ_lt_succ hi)
          · rw [hpair, listSteps_succ_eq]; exact h2
        · rintro ⟨h1, h2⟩; refine ⟨fun i hi => ?_, ?_⟩
          · have := h1 (i + 1) (succ_lt_succ hi); rwa [hpair, listSteps_succ_eq] at this
          · rwa [hpair, listSteps_succ_eq] at h2
lemma listSteps_getElem_iff (m idx a : ℕ) :
    (∃ h : idx < (decL m).length, (decL m)[idx] = a) ↔
    ∃ b : ℕ, listSteps m idx = cPair a b + 1 := by
  induction m using Nat.strong_induction_on generalizing idx with
  | h m ih =>
    cases m with
    | zero =>
      have h0 : listSteps 0 idx = 0 := by
        induction idx with
        | zero => rfl
        | succ k ihk => simp [listSteps, ihk]
      simp [decL, h0]
    | succ n =>
      have hlt : (cUnp n).2 < n + 1 := Nat.lt_succ_of_le (cUnpair_snd_le n)
      have hdec : decL (n + 1) = (cUnp n).1 :: decL (cUnp n).2 := by simp [decL]
      have hpair : n + 1 = cPair (cUnp n).1 (cUnp n).2 + 1 := by rw [cP_cUnp]
      rw [hdec]
      cases idx with
      | zero =>
        simp only [List.length_cons, zero_lt_succ, exists_true_left, List.getElem_cons_zero,
          listSteps]
        constructor
        · rintro rfl; exact ⟨(cUnp n).2, hpair⟩
        · rintro ⟨b, hb⟩; have h1 : cPair (cUnp n).1 (cUnp n).2 = cPair a b := by omega
          exact (cPair_inj h1).1
      | succ k =>
        rw [hpair, listSteps_succ_eq, ← ih _ hlt k]
        simp only [List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
lemma isListTrace_arith (im jw : ℕ) :
    LSigma 0 (fun v r => IsListTrace (v im) (r jw)) := by
  let ii := im + 1; let ia := im + 2; let ib := im + 3
  let φ : LForm :=
    .and (.eq (.app jw (.const 0)) (.nvar im))
      (.allNat ii
        (.and
          (LForm.imp (.eq (.app jw (.nvar ii)) (.const 0))
            (.eq (.app jw (.add (.nvar ii) (.const 1))) (.const 0)))
          (LForm.imp (LForm.lt (.const 0) (.app jw (.nvar ii)))
            (.exNat ia (.exNat ib
              (.and
                (.exNat (im + 4)
                  (.and (cPF (.nvar ia) (.nvar ib) (.nvar (im + 4)))
                    (.eq (.app jw (.nvar ii)) (.add (.nvar (im + 4)) (.const 1)))))
                (.eq (.app jw (.add (.nvar ii) (.const 1))) (.nvar ib))))))))
  refine ⟨φ, by simp [φ, IsSigmaForm, LForm.isArith, LForm.imp, LForm.or, LForm.lt, ar_cPF],
    fun v r => ?_⟩
  simp only [φ, IsListTrace, LSat, LSat_imp, LSat_lt, LEval, lsat_cPF]
  have h1 : im ≠ ii := by omega
  have h2 : ii ≠ ia := by omega
  have h3 : ii ≠ ib := by omega
  have h4 : ia ≠ ib := by omega
  have h5 : ii ≠ im + 4 := by omega
  have h6 : ia ≠ im + 4 := by omega
  have h7 : ib ≠ im + 4 := by omega
  refine and_congr Iff.rfl (forall_congr' fun i => and_congr ?_ ?_)
  · simp [update_self]
  · simp only [update_self]
    refine imp_congr Iff.rfl (exists_congr fun a => exists_congr fun b => ?_)
    simp only [uNe h5, uNe h6, uNe h7, uNe h2, uNe h3, uNe h4, update_self]; constructor
    · rintro ⟨hab, hnext⟩; exact ⟨⟨cPair a b, rfl, hab⟩, hnext⟩
    · rintro ⟨⟨z, hz1, hz2⟩, hnext⟩; exact ⟨by rw [hz2, hz1], hnext⟩
lemma ldelta1_of_listTrace {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (im jw : ℕ)
    (hQ : LSigma 0 (fun v r => P v r))
    (_hspec : ∀ v r, P v (update r jw (listSteps (v im))) ↔
      P v (update r jw (listSteps (v im)))) :
    LDelta1 (fun v r => P v (update r jw (listSteps (v im)))) := by
  have hT := isListTrace_arith im jw
  have hTpi : LPi 0 (fun v r => IsListTrace (v im) (r jw)) := hT
  have hAnd : LPi 0 (fun v r => IsListTrace (v im) (r jw) ∧ P v r) := hT.and hQ
  have hImp : LSigma 0 (fun v r => IsListTrace (v im) (r jw) → P v r) := LSigma.imp hTpi hQ
  have hS : LSigma 1 (fun v r => ∃ w : Baire,
      IsListTrace (v im) w ∧ P v (update r jw w)) :=
    (LSigma.exReal jw hAnd).iff_ext fun v r => by simp
  have hP : LPi 1 (fun v r => ∀ w : Baire,
      IsListTrace (v im) w → P v (update r jw w)) :=
    (LPi.allReal jw hImp).iff_ext fun v r => by simp
  refine ⟨hS.iff_ext fun v r => ?_, hP.iff_ext fun v r => ?_⟩
  · constructor
    · rintro ⟨w, hw, hPw⟩; rw [(isListTrace_iff _ _).mp hw] at hPw; exact hPw
    · intro h; exact ⟨listSteps (v im), listSteps_isListTrace _, h⟩
  · constructor
    · intro h; exact h _ (listSteps_isListTrace _)
    · intro h w hw; rw [(isListTrace_iff _ _).mp hw]; exact h
lemma ldelta1_listLen (im ilen : ℕ) :
    LDelta1 (fun v _ => (decL (v im)).length = v ilen) := by
  let jw := 0; let ii := max im ilen + 1
  have hA : LSigma 0 (fun v r =>
      (∀ i < v ilen, 0 < r jw i) ∧ r jw (v ilen) = 0) := by
    let φ : LForm :=
      .and (.allNat ii (LForm.imp (LForm.lt (.nvar ii) (.nvar ilen))
        (LForm.lt (.const 0) (.app jw (.nvar ii)))))
        (.eq (.app jw (.nvar ilen)) (.const 0))
    refine ⟨φ, by simp [φ, IsSigmaForm, LForm.isArith, LForm.imp, LForm.or, LForm.lt],
      fun v r => ?_⟩
    have hne : ilen ≠ ii := by omega
    simp [φ, LSat, LSat_imp, LSat_lt, LEval, uNe hne]
  exact (ldelta1_of_listTrace im jw hA (fun _ _ => Iff.rfl)).iff_ext fun v r => by
    simp [listSteps_length_iff]
lemma ldelta1_listGet (im iidx ia : ℕ) :
    LDelta1 (fun v _ => ∃ h : v iidx < (decL (v im)).length,
      (decL (v im))[v iidx] = v ia) := by
  let jw := 0; let ib := max (max im iidx) ia + 1; let iz := ib + 1
  have hA : LSigma 0 (fun v r => ∃ b : ℕ, r jw (v iidx) = cPair (v ia) b + 1) := by
    let φ : LForm :=
      .exNat ib (.exNat iz (.and (cPF (.nvar ia) (.nvar ib) (.nvar iz))
        (.eq (.app jw (.nvar iidx)) (.add (.nvar iz) (.const 1)))))
    refine ⟨φ, by simp [φ, IsSigmaForm, LForm.isArith, ar_cPF], fun v r => ?_⟩
    have h1 : iidx ≠ ib := by omega
    have h2 : ia ≠ ib := by omega
    have h3 : iidx ≠ iz := by omega
    have h4 : ia ≠ iz := by omega
    have h5 : ib ≠ iz := by omega
    simp only [φ, LSat, LEval, lsat_cPF, uNe h1, uNe h2, uNe h3, uNe h4, uNe h5, update_self]
    constructor
    · rintro ⟨b, hb⟩; exact ⟨b, cPair (v ia) b, rfl, hb⟩
    · rintro ⟨b, z, hz1, hz2⟩; exact ⟨b, hz1 ▸ hz2⟩
  exact (ldelta1_of_listTrace im jw hA (fun _ _ => Iff.rfl)).iff_ext fun v r => by
    simp [listSteps_getElem_iff]

/-! #### Kleene--Brouwer ordering `<_KB` on `List ℕ` -/
def kbLt (s t : List ℕ) : Prop :=
  (∃ (hl : t.length < s.length), ∀ (i : ℕ) (h : i < t.length), s[i]'(lt_trans h hl) = t[i]) ∨
  (∃ (i : ℕ) (hs : i < s.length) (ht : i < t.length),
    (∀ (j : ℕ) (hj : j < i), s[j]'(lt_trans hj hs) = t[j]'(lt_trans hj ht)) ∧ s[i] < t[i])
lemma kbLt_irrefl (s : List ℕ) : ¬ kbLt s s := by
  rintro (⟨hlt, _⟩ | ⟨i, _, _, _, hlt⟩) <;> exact lt_irrefl _ hlt
lemma kbLt_trans {s t u : List ℕ} (h1 : kbLt s t) (h2 : kbLt t u) : kbLt s u := by
  rcases h1 with ⟨hl1, hp1⟩ | ⟨i, his, hit, hpi, hlti⟩ <;>
    rcases h2 with ⟨hl2, hp2⟩ | ⟨j, hjt, hju, hpj, hltj⟩
  · left; exact ⟨lt_trans hl2 hl1, fun k hk => (hp1 k (lt_trans hk hl2)).trans (hp2 k hk)⟩
  · right; refine ⟨j, lt_trans hjt hl1, hju, fun k hk => ?_, ?_⟩
    · exact (hp1 k (lt_trans hk hjt)).trans (hpj k hk)
    · rw [hp1 j hjt]; exact hltj
  · by_cases hiu : i < u.length
    · right; refine ⟨i, his, hiu, fun k hk => (hpi k hk).trans (hp2 k (lt_trans hk hiu)), ?_⟩
      rw [← hp2 i hiu]; exact hlti
    · left; refine ⟨lt_of_le_of_lt (not_lt.mp hiu) his, fun k hk => ?_⟩
      exact (hpi k (lt_of_lt_of_le hk (not_lt.mp hiu))).trans (hp2 k hk)
  · rcases lt_trichotomy i j with hij | rfl | hji
    · right
      refine ⟨i, his, lt_trans hij hju, fun k hk => (hpi k hk).trans (hpj k (lt_trans hk hij)), ?_⟩
      rw [← hpj i hij]; exact hlti
    · right; refine ⟨i, his, hju, fun k hk => (hpi k hk).trans (hpj k hk), lt_trans hlti hltj⟩
    · right
      refine ⟨j, lt_trans hji his, hju, fun k hk => (hpi k (lt_trans hk hji)).trans (hpj k hk), ?_⟩
      rw [hpi j hji]; exact hltj
lemma kbLt_trichot (s t : List ℕ) : kbLt s t ∨ s = t ∨ kbLt t s := by
  by_cases hdiff : ∃ i, ∃ (hs : i < s.length) (ht : i < t.length), s[i] ≠ t[i]
  · let i := Nat.find hdiff; rcases Nat.find_spec hdiff with ⟨hs, ht, hne⟩
    have hmin : ∀ j (hj : j < i), s[j]'(lt_trans hj hs) = t[j]'(lt_trans hj ht) := by
      intro j hj
      by_contra hnej
      exact Nat.find_min hdiff hj ⟨lt_trans hj hs, lt_trans hj ht, hnej⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Or.inr ⟨i, hs, ht, hmin, hlt⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨i, ht, hs, fun j hj => (hmin j hj).symm, hgt⟩))
  · have hsame : ∀ i (hs : i < s.length) (ht : i < t.length), s[i] = t[i] := by
      intro i hs ht
      by_contra hne
      exact hdiff ⟨i, hs, ht, hne⟩
    rcases lt_trichotomy s.length t.length with hlt | heq | hgt
    · exact Or.inr (Or.inr (Or.inl ⟨hlt, fun i hi => (hsame i hi (lt_trans hi hlt)).symm⟩))
    · exact Or.inr (Or.inl (ext_getElem heq fun i hi1 hi2 => hsame i hi1 hi2))
    · exact Or.inl (Or.inl ⟨hgt, fun i hi => hsame i (lt_trans hi hgt) hi⟩)
lemma kbLt_of_strict_prefix {s t : List ℕ} (hp : s <+: t) (hlen : s.length < t.length) :
    kbLt t s := by
  left; rcases hp with ⟨u, rfl⟩
  exact ⟨hlen, fun i hi => getElem_append_left hi⟩
lemma ldelta1_kbLt (i₁ i₂ : ℕ) :
    LDelta1 (fun v _ => kbLt (decL (v i₁)) (decL (v i₂))) := by
  let l₁ := max i₁ i₂ + 1; let l₂ := l₁ + 1; let ii := l₂ + 1; let ij := ii + 1
  let ia := ij + 1; let ib := ia + 1
  have hget1_i := ldelta1_listGet i₁ ii ia; have hget2_i := ldelta1_listGet i₂ ii ia
  have hget2_ib := ldelta1_listGet i₂ ii ib; have hget1_j := ldelta1_listGet i₁ ij ia
  have hget2_j := ldelta1_listGet i₂ ij ia
  have hcase1_body : LDelta1 (fun v _ =>
      (decL (v i₁)).length = v l₁ ∧ (decL (v i₂)).length = v l₂ ∧
      v l₂ < v l₁ ∧ ∀ i, i < v l₂ →
        ∃ a, (∃ h : i < (decL (v i₁)).length, (decL (v i₁))[i] = a) ∧
             (∃ h : i < (decL (v i₂)).length, (decL (v i₂))[i] = a)) := by
    have hinner := LDelta1.exNat ia (hget1_i.and hget2_i)
    have hall := LDelta1.allNat ii ((ldelta1_lt_nat ii l₂).imp hinner)
    have h1 := (ldelta1_listLen i₁ l₁).and ((ldelta1_listLen i₂ l₂).and
      ((ldelta1_lt_nat l₂ l₁).and hall))
    refine h1.iff_ext fun v r => ?_
    simp [uNe (by omega : i₁ ≠ ii), uNe (by omega : i₂ ≠ ii), uNe (by omega : l₂ ≠ ii),
          uNe (by omega : i₁ ≠ ia), uNe (by omega : i₂ ≠ ia), uNe (by omega : ii ≠ ia)]
  have hcase1 : LDelta1 (fun v _ =>
      ∃ (hl : (decL (v i₂)).length < (decL (v i₁)).length),
        ∀ (i : ℕ) (h : i < (decL (v i₂)).length),
          (decL (v i₁))[i]'(lt_trans h hl) = (decL (v i₂))[i]) :=
    (LDelta1.exNat l₁ (LDelta1.exNat l₂ hcase1_body)).iff_ext fun v _ => by
      simp only [uNe (by omega : i₁ ≠ l₂), uNe (by omega : i₂ ≠ l₂), uNe (by omega : i₁ ≠ l₁),
                 uNe (by omega : i₂ ≠ l₁), uNe (by omega : l₁ ≠ l₂), update_self]
      constructor
      · rintro ⟨a, b, rfl, rfl, hlt, hall⟩; refine ⟨hlt, fun i hi => ?_⟩
        rcases hall i hi with ⟨c, ⟨_, hc1⟩, ⟨_, hc2⟩⟩; exact hc1.trans hc2.symm
      · rintro ⟨hlt, hall⟩
        refine ⟨(decL (v i₁)).length, (decL (v i₂)).length, rfl, rfl, hlt,
          fun i hi => ⟨(decL (v i₂))[i], ⟨lt_trans hi hlt, hall i hi⟩, ⟨hi, rfl⟩⟩⟩
  have hcase2_body : LDelta1 (fun v _ =>
      (∃ a, (∃ h : v ii < (decL (v i₁)).length, (decL (v i₁))[v ii] = a) ∧
       ∃ b, (∃ h : v ii < (decL (v i₂)).length, (decL (v i₂))[v ii] = b) ∧ a < b) ∧
      (∀ j, j < v ii →
        ∃ a, (∃ h : j < (decL (v i₁)).length, (decL (v i₁))[j] = a) ∧
             (∃ h : j < (decL (v i₂)).length, (decL (v i₂))[j] = a))) := by
    have hlt_ab :=
      LDelta1.exNat ia (hget1_i.and (LDelta1.exNat ib (hget2_ib.and (ldelta1_lt_nat ia ib))))
    have hpref :=
      LDelta1.allNat ij ((ldelta1_lt_nat ij ii).imp (LDelta1.exNat ia (hget1_j.and hget2_j)))
    refine (hlt_ab.and hpref).iff_ext fun v r => ?_
    simp [uNe (by omega : i₁ ≠ ia), uNe (by omega : i₂ ≠ ia), uNe (by omega : ii ≠ ia),
          uNe (by omega : i₂ ≠ ib), uNe (by omega : ii ≠ ib), uNe (by omega : ia ≠ ib),
          uNe (by omega : i₁ ≠ ij), uNe (by omega : i₂ ≠ ij), uNe (by omega : ii ≠ ij),
          uNe (by omega : ij ≠ ia)]
  have hcase2 : LDelta1 (fun v _ =>
      ∃ (i : ℕ) (hs : i < (decL (v i₁)).length) (ht : i < (decL (v i₂)).length),
        (∀ (j : ℕ) (hj : j < i), (decL (v i₁))[j]'(lt_trans hj hs) =
          (decL (v i₂))[j]'(lt_trans hj ht)) ∧
        (decL (v i₁))[i] < (decL (v i₂))[i]) :=
    (LDelta1.exNat ii hcase2_body).iff_ext fun v _ => by
      simp only [uNe (by omega : i₁ ≠ ii), uNe (by omega : i₂ ≠ ii), update_self]; constructor
      · rintro ⟨i, ⟨a, ⟨hs, ha⟩, b, ⟨ht, hb⟩, hab⟩, hpref⟩
        refine ⟨i, hs, ht, fun j hj => ?_, ha.symm ▸ hb.symm ▸ hab⟩
        rcases hpref j hj with ⟨c, ⟨_, hc1⟩, ⟨_, hc2⟩⟩; exact hc1.trans hc2.symm
      · rintro ⟨i, hs, ht, hpref, hlt⟩
        exact ⟨i, ⟨_, ⟨hs, rfl⟩, _, ⟨ht, rfl⟩, hlt⟩,
          fun j hj => ⟨_, ⟨lt_trans hj hs, hpref j hj⟩, ⟨lt_trans hj ht, rfl⟩⟩⟩
  exact (hcase1.or hcase2).iff_ext fun _ _ => Iff.rfl
def IsTree (T : Set (List ℕ)) : Prop := ∀ s t : List ℕ, s <+: t → t ∈ T → s ∈ T
lemma wf_of_no_desc {α : Type} {r : α → α → Prop}
    (h : ¬ ∃ seq : ℕ → α, ∀ n, r (seq (n + 1)) (seq n)) : WellFounded r := by
  by_contra hwf
  have hna : ∃ a : α, ¬ Acc r a := by
    by_contra hall
    rw [not_exists] at hall; exact hwf ⟨fun a => not_not.mp (hall a)⟩
  have hstep : ∀ a, ¬ Acc r a → ∃ b, r b a ∧ ¬ Acc r b := by
    intro a ha
    by_contra hno
    apply ha; refine Acc.intro a fun b hb => ?_
    by_contra hnb
    exact hno ⟨b, hb, hnb⟩
  let next : {a // ¬ Acc r a} → {a // ¬ Acc r a} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).2⟩
  let seq : ℕ → {a // ¬ Acc r a} := Nat.rec ⟨Classical.choose hna, Classical.choose_spec hna⟩
    (fun _ prev => next prev)
  exact h ⟨fun n => (seq n).1, fun n => (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1⟩
lemma wf_kbLt_iff_no_branch {T : Set (List ℕ)} (hT : IsTree T) :
    WellFounded (fun u v : {w // w ∈ T} => kbLt u.1 v.1) ↔
    ¬ ∃ z : Baire, ∀ n, takeP z n ∈ T := by
  constructor
  · rintro hwf ⟨z, hz⟩; let f : ℕ → {w // w ∈ T} := fun n => ⟨takeP z n, hz n⟩
    have hdec : ∀ n, kbLt (f (n + 1)).1 (f n).1 := by
      intro n; apply kbLt_of_strict_prefix
      · refine ⟨[z n], ?_⟩; apply ext_getElem
        · simp [f]
        · intro i hi1 hi2; dsimp [f]; rw [takePrefix_getElem]
          by_cases h : i < n
          · have hi' : i < (takeP z n).length := by rw [takePrefix_length]; exact h
            rw [getElem_append_left hi', takePrefix_getElem]
          · have heq : i = n := by simp [f] at hi2; omega
            subst heq; have hle : (takeP z i).length ≤ i := by rw [takePrefix_length]
            rw [getElem_append_right hle]; simp [takePrefix_length]
      · simp [f]
    have hnot : ∀ x : {w // w ∈ T}, ∀ n, f n ≠ x := by
      intro x
      induction x using hwf.induction with
      | h x ih =>
        intro n hn; exact ih (f (n + 1)) (hn ▸ hdec n) (n + 1) rfl
    exact hnot (f 0) 0 rfl
  · intro hno; apply wf_of_no_desc; rintro ⟨seq, hdec⟩
    have hdec_lt : ∀ {m n}, m < n → kbLt (seq n).1 (seq m).1 := by
      intro m n hmn
      induction hmn with
      | refl => exact hdec m
      | step _ ih => exact kbLt_trans (hdec _) ih
    have hstab : ∀ k : ℕ, ∃ (s : List ℕ) (N : ℕ), s.length = k ∧
        ∀ n ≥ N, s <+: (seq n).1 := by
      intro k
      induction k with
      | zero => exact ⟨[], 0, rfl, fun _ _ => List.nil_prefix⟩
      | succ k ih =>
        rcases ih with ⟨s, N, hslen, hpref⟩
        have hlen_gt : ∀ n ≥ N + 1, k < (seq n).1.length := by
          intro n hn; have hlt := hdec_lt (show N < n by omega)
          have hpn := hpref n (by omega); have hpN := hpref N (le_refl N)
          have hle : k ≤ (seq n).1.length := hslen ▸ hpn.length_le
          by_contra hng
          have hlen_eq : (seq n).1.length = k := by omega
          have heq_s : (seq n).1 = s := by
            rcases hpn with ⟨u, hu⟩
            have hu0 : u.length = 0 := by
              have := congrArg List.length hu; rw [length_append, hslen, hlen_eq] at this; omega
            rw [List.eq_nil_of_length_eq_zero hu0, List.append_nil] at hu; exact hu.symm
          rw [heq_s] at hlt; rcases hpN with ⟨v, hv⟩
          rcases hlt with ⟨hl, _⟩ | ⟨i, his, hiN, _, hlti⟩
          · have := congrArg List.length hv; rw [length_append] at this; omega
          · have hget : (seq N).1[i]'hiN = s[i]'his := by
              simp [← hv, getElem_append_left his]
            rw [hget] at hlti; exact lt_irrefl _ hlti
        have hmono : ∀ (n : ℕ) (hn : n ≥ N + 1),
            (seq (n + 1)).1[k]'(hlen_gt (n + 1) (by omega)) ≤
            (seq n).1[k]'(hlen_gt n hn) := by
          intro n hn; have hlt := hdec n
          have hp1 := hpref (n + 1) (by omega); have hp2 := hpref n (by omega)
          rcases hlt with ⟨hl, hpeq⟩ | ⟨i, hi1, hi2, hpeq, hlti⟩
          · rw [hpeq k (hlen_gt n hn)]
          · rcases lt_trichotomy i k with hik | rfl | hki
            · rcases hp1 with ⟨u₁, hu₁⟩; rcases hp2 with ⟨u₂, hu₂⟩
              have his : i < s.length := by omega
              have h1 : (seq (n + 1)).1[i]'hi1 = s[i]'his := by
                simp [← hu₁, getElem_append_left his]
              have h2 : (seq n).1[i]'hi2 = s[i]'his := by simp [← hu₂, getElem_append_left his]
              rw [h1, h2] at hlti; exact (lt_irrefl _ hlti).elim
            · exact le_of_lt hlti
            · rw [hpeq k hki]
        have hmono_le : ∀ {m n} (hm : N + 1 ≤ m) (hmn : m ≤ n),
            (seq n).1[k]'(hlen_gt n (le_trans hm hmn)) ≤
            (seq m).1[k]'(hlen_gt m hm) := by
          intro m n hm hmn
          induction hmn with
          | refl => exact le_refl _
          | step hle ih => exact le_trans (hmono _ (le_trans hm hle)) ih
        have hex : ∃ a : ℕ, ∃ (n : ℕ) (hn : n ≥ N + 1), (seq n).1[k]'(hlen_gt n hn) = a :=
          ⟨(seq (N + 1)).1[k]'(hlen_gt (N + 1) (le_refl _)), N + 1, le_refl _, rfl⟩
        let a := Nat.find hex; rcases Nat.find_spec hex with ⟨M, hM, hMa⟩
        refine ⟨s ++ [a], M, by simp [hslen], fun n hn => ?_⟩
        have hval : (seq n).1[k]'(hlen_gt n (le_trans hM hn)) = a := by
          have hle1 : (seq n).1[k]'(hlen_gt n (le_trans hM hn)) ≤ a := by
            dsimp [a]; rw [← hMa]; exact hmono_le hM hn
          have hge1 : a ≤ (seq n).1[k]'(hlen_gt n (le_trans hM hn)) :=
            Nat.find_min' hex ⟨n, le_trans hM hn, rfl⟩
          omega
        rcases hpref n (by omega) with ⟨u, hu⟩
        cases u with
        | nil =>
          have := congrArg List.length hu; simp [hslen] at this
          have := hlen_gt n (le_trans hM hn); omega
        | cons b u' =>
          have hba : b = a := by
            have h1 : (seq n).1[k]'(hlen_gt n (le_trans hM hn)) = b := by
              simp [← hu, getElem_append_right (by omega : s.length ≤ k), hslen]
            exact h1.symm.trans hval
          subst hba; exact ⟨u', by simpa [append_assoc] using hu⟩
    choose sseq Nseq hslen hspref using hstab
    have hcompat : ∀ k₁ k₂, k₁ ≤ k₂ → sseq k₁ <+: sseq k₂ := by
      intro k₁ k₂ hk; let M := max (Nseq k₁) (Nseq k₂)
      have h1 := hspref k₁ M (le_max_left _ _); have h2 := hspref k₂ M (le_max_right _ _)
      refine ⟨(sseq k₂).drop k₁, ?_⟩; apply ext_getElem
      · simp [hslen k₁, hslen k₂]; omega
      · intro i hi1 hi2
        by_cases h : i < k₁
        · have hi1' : i < (sseq k₁).length := by rw [hslen]; exact h
          rw [getElem_append_left hi1']; rcases h1 with ⟨u₁, hu₁⟩; rcases h2 with ⟨u₂, hu₂⟩
          have h1' : (seq M).1[i]'(by rw [← hu₁]; simp; omega) = (sseq k₁)[i]'hi1' := by
            simp [← hu₁, getElem_append_left hi1']
          have h2' : (seq M).1[i]'(by rw [← hu₂]; simp; omega) = (sseq k₂)[i]'hi2 := by
            simp [← hu₂, getElem_append_left hi2]
          exact h1'.symm.trans h2'
        · have hle : (sseq k₁).length ≤ i := by rw [hslen]; omega
          rw [getElem_append_right hle, List.getElem_drop]
          congr 1; rw [hslen]; omega
    let z : Baire := fun i => (sseq (i + 1)).getD i 0; apply hno; refine ⟨z, fun k => ?_⟩
    have htp_eq : takeP z k = sseq k := by
      apply ext_getElem
      · simp [hslen k]
      · intro i hi1 hi2; rw [takePrefix_getElem]
        dsimp [z]; have hi_lt : i < (sseq (i + 1)).length := by rw [hslen]; omega
        rw [getD_eq_getElem _ _ hi_lt]; have hcomp := hcompat (i + 1) k (by simp at hi1; omega)
        rcases hcomp with ⟨u, hu⟩; simp [← hu, getElem_append_left hi_lt]
    rw [htp_eq]
    exact hT (sseq k) (seq (Nseq k)).1 (hspref k (Nseq k) (le_refl _)) (seq (Nseq k)).2

/-! #### Elementary Well-Order Embedding Theory (no `Ordinal` dependency) -/
structure StrictLinOrder {α : Type} (lt : α → α → Prop) : Prop where
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  trichot : ∀ a b, lt a b ∨ a = b ∨ lt b a
def WOEmbed {α β : Type} (ltA : α → α → Prop) (ltB : β → β → Prop) : Prop :=
  ∃ f : α → β, ∀ x y, ltA x y → ltB (f x) (f y)
def WOStrictEmbed {α β : Type} (ltA : α → α → Prop) (ltB : β → β → Prop) : Prop :=
  ∃ (b : β) (f : α → β), (∀ x, ltB (f x) b) ∧ ∀ x y, ltA x y → ltB (f x) (f y)
lemma wo_self_le {α : Type} {lt : α → α → Prop} (hwf : WellFounded lt)
    {f : α → α} (hf : ∀ x y, lt x y → lt (f x) (f y)) : ∀ a, ¬ lt (f a) a := by
  intro a
  induction a using hwf.induction with
  | h a ih =>
    intro hlt; exact ih (f a) hlt (hf _ _ hlt)
lemma wo_strict_not_embed {α β : Type} {ltA : α → α → Prop} {ltB : β → β → Prop}
    (hwfB : WellFounded ltB) (hS : WOStrictEmbed ltA ltB) : ¬ WOEmbed ltB ltA := by
  rintro ⟨g, hg⟩; rcases hS with ⟨b, f, hfb, hf⟩
  exact wo_self_le hwfB (fun x y hxy => hf _ _ (hg _ _ hxy)) b (hfb (g b))
lemma wo_embed_or_strict {α β : Type} {ltA : α → α → Prop} {ltB : β → β → Prop}
    (hA : StrictLinOrder ltA) (hwfA : WellFounded ltA)
    (hB : StrictLinOrder ltB) (hwfB : WellFounded ltB) :
    WOEmbed ltA ltB ∨ WOStrictEmbed ltB ltA := by
  let mapA : α → Option β := hwfA.fix fun a rec =>
    let S : Set β := {b | ∀ a' (ha' : ltA a' a), ∀ b', rec a' ha' = some b' → ltB b' b}
    if hne : S.Nonempty then some (hwfB.min S hne) else none
  have hmap_eq : ∀ a, mapA a =
      let S : Set β := {b | ∀ a', ltA a' a → ∀ b', mapA a' = some b' → ltB b' b}
      if hne : S.Nonempty then some (hwfB.min S hne) else none := fun a => by
    simp only [mapA]; rw [WellFounded.fix_eq]
  have hmap_mono : ∀ a₁ a₂ b₁ b₂, ltA a₁ a₂ → mapA a₁ = some b₁ → mapA a₂ = some b₂ →
      ltB b₁ b₂ := by
    intro a₁ a₂ b₁ b₂ hlt h1 h2; rw [hmap_eq a₂] at h2; dsimp only at h2
    split_ifs at h2 with hne
    · have hb2 : b₂ = hwfB.min _ hne := Option.some.inj h2.symm; rw [hb2]
      exact hwfB.min_mem _ hne a₁ hlt b₁ h1
  by_cases hall : ∀ a, (mapA a).isSome
  · left; let f : α → β := fun a => (mapA a).get (hall a)
    refine ⟨f, fun x y hxy => hmap_mono x y (f x) (f y) hxy ?_ ?_⟩
    · exact (Option.some_get (hall x)).symm
    · exact (Option.some_get (hall y)).symm
  · right
    have hnone : ∃ a, mapA a = none := by
      rw [not_forall] at hall; rcases hall with ⟨a, ha⟩
      cases h : mapA a with
      | none => exact ⟨a, h⟩
      | some b => exact (ha (by simp [h])).elim
    let a₀ := hwfA.min {a | mapA a = none} hnone
    have ha₀_none : mapA a₀ = none := hwfA.min_mem {a | mapA a = none} hnone
    have hlt_some : ∀ a', ltA a' a₀ → (mapA a').isSome := by
      intro a' ha'
      cases h : mapA a' with
      | some _ => rfl
      | none => exact (hwfA.not_lt_min {a | mapA a = none} h ha').elim
    have hS_empty : ∀ b : β, ∃ a', ltA a' a₀ ∧ ∀ b', mapA a' = some b' → ¬ ltB b' b := by
      intro b
      by_contra h
      rw [not_exists] at h
      have hb : b ∈ {b | ∀ a', ltA a' a₀ → ∀ b', mapA a' = some b' → ltB b' b} := by
        intro a' ha' b' hb'; have h' := h a'; rw [Classical.not_and_iff_not_or_not] at h'
        rcases h' with hna | hnb
        · exact (hna ha').elim
        · rw [not_forall] at hnb; rcases hnb with ⟨b'', hb''⟩
          rw [Classical.not_imp, not_not] at hb''
          have heq : b'' = b' := Option.some.inj (hb''.1.symm.trans hb'); exact heq ▸ hb''.2
      rw [hmap_eq a₀] at ha₀_none; dsimp only at ha₀_none; rw [dif_pos ⟨b, hb⟩] at ha₀_none
      cases ha₀_none
    have hg_ex : ∀ b : β, ∃ a' : α, ltA a' a₀ ∧
        ∃ b', mapA a' = some b' ∧ ¬ ltB b' b := by
      intro b; rcases hS_empty b with ⟨a', ha', hnb⟩; let b' := (mapA a').get (hlt_some a' ha')
      have hb' : mapA a' = some b' := (Option.some_get (hlt_some a' ha')).symm
      exact ⟨a', ha', b', hb', hnb b' hb'⟩
    let g : β → α := fun b =>
      hwfA.min {a' | ltA a' a₀ ∧ ∃ b', mapA a' = some b' ∧ ¬ ltB b' b} (hg_ex b)
    have hg_lt : ∀ b, ltA (g b) a₀ := fun b =>
      (hwfA.min_mem _ (hg_ex b)).1
    have hg_eq : ∀ b, mapA (g b) = some b := by
      intro b; rcases (hwfA.min_mem _ (hg_ex b)).2 with ⟨b', hb', hnb⟩
      have hb_in : b ∈ {x | ∀ a'', ltA a'' (g b) → ∀ y, mapA a'' = some y → ltB y x} := by
        intro a'' ha'' y hy
        by_contra hny
        have ha''_lt : ltA a'' a₀ := hA.trans ha'' (hg_lt b)
        exact hwfA.not_lt_min {a' | ltA a' a₀ ∧ ∃ b', mapA a' = some b' ∧ ¬ ltB b' b}
          ⟨ha''_lt, y, hy, hny⟩ ha''
      change mapA (g b) = some b' at hb'; rw [hmap_eq (g b)] at hb'
      dsimp only at hb'; rw [dif_pos ⟨b, hb_in⟩] at hb'
      have hb'_min : b' = hwfB.min _ ⟨b, hb_in⟩ := Option.some.inj hb'.symm
      have hnb2 : ¬ ltB b b' := by
        rw [hb'_min]; exact hwfB.not_lt_min _ hb_in
      rcases hB.trichot b' b with h1 | heq | h2
      · exact (hnb h1).elim
      · rw [hmap_eq (g b)]; dsimp only; rw [dif_pos ⟨b, hb_in⟩]; exact hb'.trans (congrArg some heq)
      · exact (hnb2 h2).elim
    refine ⟨a₀, g, hg_lt, fun b₁ b₂ hlt => ?_⟩
    rcases hA.trichot (g b₁) (g b₂) with h1 | heq | h2
    · exact h1
    · have : some b₁ = some b₂ := (hg_eq b₁).symm.trans (heq ▸ hg_eq b₂)
      exact (hB.irrefl b₁ (Option.some.inj this ▸ hlt)).elim
    · exact (hB.irrefl b₁ (hB.trans hlt (hmap_mono _ _ _ _ h2 (hg_eq b₂) (hg_eq b₁)))).elim
lemma wo_iso_of_embed_both {α β : Type} {ltA : α → α → Prop} {ltB : β → β → Prop}
    (hA : StrictLinOrder ltA) (hwfA : WellFounded ltA)
    (hB : StrictLinOrder ltB) (hwfB : WellFounded ltB)
    (hAB : WOEmbed ltA ltB) (hBA : WOEmbed ltB ltA) :
    ∃ e : α ≃ β, ∀ x y, ltA x y ↔ ltB (e x) (e y) := by
  let mapA : α → Option β := hwfA.fix fun a rec =>
    let S : Set β := {b | ∀ a' (ha' : ltA a' a), ∀ b', rec a' ha' = some b' → ltB b' b}
    if hne : S.Nonempty then some (hwfB.min S hne) else none
  have hmap_eq : ∀ a, mapA a =
      let S : Set β := {b | ∀ a', ltA a' a → ∀ b', mapA a' = some b' → ltB b' b}
      if hne : S.Nonempty then some (hwfB.min S hne) else none := fun a => by
    simp only [mapA]; rw [WellFounded.fix_eq]
  have hmap_mono : ∀ a₁ a₂ b₁ b₂, ltA a₁ a₂ → mapA a₁ = some b₁ → mapA a₂ = some b₂ →
      ltB b₁ b₂ := by
    intro a₁ a₂ b₁ b₂ hlt h1 h2; rw [hmap_eq a₂] at h2; dsimp only at h2
    split_ifs at h2 with hne
    · rw [Option.some.inj h2.symm]; exact hwfB.min_mem _ hne a₁ hlt b₁ h1
  have hall : ∀ a, (mapA a).isSome := by
    by_contra hnot
    have hnone : ∃ a, mapA a = none := by
      rw [not_forall] at hnot; rcases hnot with ⟨a, ha⟩
      cases h : mapA a with
      | none => exact ⟨a, h⟩
      | some _ => exact (ha (by simp [h])).elim
    let a₀ := hwfA.min {a | mapA a = none} hnone
    have ha₀ : mapA a₀ = none := hwfA.min_mem _ hnone
    have hlt_some : ∀ a', ltA a' a₀ → (mapA a').isSome := fun a' ha' => by
      cases h : mapA a' with
      | some _ => rfl
      | none => exact (hwfA.not_lt_min _ h ha').elim
    have hg_ex : ∀ b : β, ∃ a', ltA a' a₀ ∧ ∃ b', mapA a' = some b' ∧ ¬ ltB b' b := by
      intro b
      by_contra h
      have hb : b ∈ {x | ∀ a', ltA a' a₀ → ∀ y, mapA a' = some y → ltB y x} := by
        intro a' ha' y hy
        by_contra hny
        exact h ⟨a', ha', y, hy, hny⟩
      rw [hmap_eq a₀] at ha₀; dsimp only at ha₀; rw [dif_pos ⟨b, hb⟩] at ha₀; cases ha₀
    let g : β → α := fun b => hwfA.min _ (hg_ex b)
    have hg_lt : ∀ b, ltA (g b) a₀ := fun b => (hwfA.min_mem _ (hg_ex b)).1
    have hg_eq : ∀ b, mapA (g b) = some b := by
      intro b; rcases (hwfA.min_mem _ (hg_ex b)).2 with ⟨b', hb', hnb⟩
      have hb_in : b ∈ {x | ∀ a'', ltA a'' (g b) → ∀ y, mapA a'' = some y → ltB y x} := by
        intro a'' ha'' y hy; by_contra hny
        exact hwfA.not_lt_min {a' | ltA a' a₀ ∧ ∃ b', mapA a' = some b' ∧ ¬ ltB b' b}
          ⟨hA.trans ha'' (hg_lt b), y, hy, hny⟩ ha''
      change mapA (g b) = some b' at hb'
      rw [hmap_eq (g b)] at hb'; dsimp only at hb'; rw [dif_pos ⟨b, hb_in⟩] at hb'
      have hnb2 : ¬ ltB b b' := by rw [Option.some.inj hb'.symm]; exact hwfB.not_lt_min _ hb_in
      rcases hB.trichot b' b with h1 | heq | h2
      · exact (hnb h1).elim
      · rw [hmap_eq (g b)]; dsimp only; rw [dif_pos ⟨b, hb_in⟩]; exact hb'.trans (congrArg some heq)
      · exact (hnb2 h2).elim
    have hstrict : WOStrictEmbed ltB ltA := ⟨a₀, g, hg_lt, fun b₁ b₂ hlt => by
      rcases hA.trichot (g b₁) (g b₂) with h1 | heq | h2
      · exact h1
      · exact (hB.irrefl b₁ (Option.some.inj ((hg_eq b₁).symm.trans (heq ▸ hg_eq b₂)) ▸ hlt)).elim
      · exact (hB.irrefl b₁ (hB.trans hlt (hmap_mono _ _ _ _ h2 (hg_eq b₂) (hg_eq b₁)))).elim⟩
    exact wo_strict_not_embed hwfA hstrict hAB
  let f : α → β := fun a => (mapA a).get (hall a)
  have hf_eq : ∀ a, mapA a = some (f a) := fun a => (Option.some_get (hall a)).symm
  have hf_mono : ∀ x y, ltA x y → ltB (f x) (f y) :=
    fun x y hxy => hmap_mono x y (f x) (f y) hxy (hf_eq x) (hf_eq y)
  have hf_inj : Function.Injective f := fun x y hxy => by
    rcases hA.trichot x y with h1 | heq | h2
    · exact (hB.irrefl _ (hxy ▸ hf_mono x y h1)).elim
    · exact heq
    · exact (hB.irrefl _ (hxy ▸ hf_mono y x h2)).elim
  have hf_surj : Function.Surjective f := by
    by_contra hns
    have hmiss : ∃ b : β, ∀ a, f a ≠ b := by
      rw [Function.Surjective, not_forall] at hns; rcases hns with ⟨b, hb⟩
      exact ⟨b, fun a h => hb ⟨a, h⟩⟩
    let b₀ := hwfB.min {b | ∀ a, f a ≠ b} hmiss
    have hb₀ : ∀ a, f a ≠ b₀ := hwfB.min_mem _ hmiss
    have hall_lt : ∀ a, ltB (f a) b₀ := by
      intro a
      induction a using hwfA.induction with
      | h a ih =>
        have hb₀_in : b₀ ∈ {b | ∀ a', ltA a' a → ∀ y, mapA a' = some y → ltB y b} := by
          intro a' ha' y hy; have hy' : y = f a' := Option.some.inj (hy.symm.trans (hf_eq a'))
          exact hy' ▸ ih a' ha'
        have hfa := hf_eq a
        rw [hmap_eq a] at hfa; dsimp only at hfa; rw [dif_pos ⟨b₀, hb₀_in⟩] at hfa
        have hnotgt : ¬ ltB b₀ (f a) := by
          rw [Option.some.inj hfa.symm]; exact hwfB.not_lt_min _ hb₀_in
        rcases hB.trichot (f a) b₀ with h1 | heq | h2
        · exact h1
        · exact (hb₀ a heq).elim
        · exact (hnotgt h2).elim
    exact wo_strict_not_embed hwfB ⟨b₀, f, hall_lt, hf_mono⟩ hBA
  refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun x y => ⟨hf_mono x y, fun hlt => ?_⟩⟩
  rcases hA.trichot x y with h1 | rfl | h2
  · exact h1
  · exact (hB.irrefl _ hlt).elim
  · exact (hB.irrefl _ (hB.trans hlt (hf_mono y x h2))).elim
lemma wo_wf_family {ι : Type} (A : ι → Type) (lt : ∀ i, A i → A i → Prop)
    (hLin : ∀ i, StrictLinOrder (lt i)) (hWF : ∀ i, WellFounded (lt i)) :
    WellFounded (fun i j : ι => WOEmbed (lt i) (lt j) ∧ ¬ WOEmbed (lt j) (lt i)) := by
  apply wf_of_no_desc; rintro ⟨seq, hdec_seq⟩
  have hstrict : ∀ n, WOStrictEmbed (lt (seq (n + 1))) (lt (seq n)) := fun n => by
    have hlt := hdec_seq n
    rcases wo_embed_or_strict (hLin (seq n)) (hWF (seq n))
      (hLin (seq (n + 1))) (hWF (seq (n + 1))) with he | hs
    · exact (hlt.2 he).elim
    · exact hs
  choose b f hfb hf using hstrict
  let comp : ∀ n, A (seq n) → A (seq 0) :=
    Nat.rec id (fun n prev x => prev (f n x))
  have hcomp_mono : ∀ n x y, lt (seq n) x y → lt (seq 0) (comp n x) (comp n y) := by
    intro n
    induction n with
    | zero => intro x y h; exact h
    | succ n ih => intro x y h; exact ih _ _ (hf n x y h)
  have hdec : ∀ n, lt (seq 0) (comp (n + 1) (b (n + 1))) (comp n (b n)) := fun n =>
    hcomp_mono n _ _ (hfb n (b (n + 1)))
  have hnot : ¬ ∀ n, lt (seq 0) (comp (n + 1) (b (n + 1))) (comp n (b n)) := by
    intro hd
    have : ∀ x : A (seq 0), ∀ n, comp n (b n) ≠ x := by
      intro x
      induction x using (hWF (seq 0)).induction with
      | h x ih =>
        intro n hn; exact ih (comp (n + 1) (b (n + 1))) (hn ▸ hd n) (n + 1) rfl
    exact this (comp 0 (b 0)) 0 rfl
  exact hnot hdec

/-! #### Coded `LCode T s` linear order on `ℕ` (represents `T ⊕ {u ∈ T | s ∈ T ∧ u <_KB s}`) -/
def LCode (T : Set (List ℕ)) (s : List ℕ) : Set ℕ :=
  {a : ℕ | (a % 2 = 0 ∧ decL (a / 2) ∈ T) ∨
           (a % 2 = 1 ∧ s ∈ T ∧ decL (a / 2) ∈ T ∧ kbLt (decL (a / 2)) s)}
def ltLCode (a b : ℕ) : Prop :=
  (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = b % 2 ∧ kbLt (decL (a / 2)) (decL (b / 2)))
lemma strictLinOrder_ltLCode : StrictLinOrder ltLCode where
  irrefl a := by
    rintro (⟨h0, h1⟩ | ⟨_, hkb⟩)
    · omega
    · exact kbLt_irrefl _ hkb
  trans {a b c} h1 h2 := by
    rcases h1 with ⟨ha0, hb1⟩ | ⟨hab, hkb1⟩ <;> rcases h2 with ⟨hb0, hc1⟩ | ⟨hbc, hkb2⟩
    · omega
    · left; exact ⟨ha0, by omega⟩
    · left; exact ⟨by omega, hc1⟩
    · right; exact ⟨hab.trans hbc, kbLt_trans hkb1 hkb2⟩
  trichot a b := by
    by_cases hmod : a % 2 = b % 2
    · rcases kbLt_trichot (decL (a / 2)) (decL (b / 2)) with h1 | heq | h2
      · exact Or.inl (Or.inr ⟨hmod, h1⟩)
      · right; left
        have hdiv : a / 2 = b / 2 := by
          have := congrArg encL heq; rwa [encL_decL, encL_decL] at this
        omega
      · exact Or.inr (Or.inr (Or.inr ⟨hmod.symm, h2⟩))
    · by_cases ha : a % 2 = 0
      · exact Or.inl (Or.inl ⟨ha, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
lemma wf_ltLCode_iff {T : Set (List ℕ)} (s : List ℕ) :
    WellFounded (fun a b : {n // n ∈ LCode T s} => ltLCode a.1 b.1) ↔
    WellFounded (fun u v : {w // w ∈ T} => kbLt u.1 v.1) := by
  constructor
  · intro hwf
    let emb : {w // w ∈ T} → {n // n ∈ LCode T s} := fun u =>
      ⟨2 * encL u.1, Or.inl ⟨by omega, by simp [decL_encL, u.2]⟩⟩
    have hemb : ∀ u v, kbLt u.1 v.1 → ltLCode (emb u).1 (emb v).1 := fun u v h => by
      right; refine ⟨by simp [emb], ?_⟩
      simpa [emb, decL_encL] using h
    exact Subrelation.wf (fun {u v} h => hemb u v h) (InvImage.wf emb hwf)
  · intro hwf
    let proj : {n // n ∈ LCode T s} → ℕ × {w // w ∈ T} := fun a =>
      (a.1 % 2, ⟨decL (a.1 / 2), by rcases a.2 with ⟨_, h⟩ | ⟨_, _, h, _⟩ <;> exact h⟩)
    have hwf_prod : WellFounded (Prod.Lex ((· < ·) : ℕ → ℕ → Prop)
        (fun u v : {w // w ∈ T} => kbLt u.1 v.1)) :=
      WellFounded.prod_lex wellFounded_lt hwf
    have hsub : ∀ a b : {n // n ∈ LCode T s}, ltLCode a.1 b.1 →
        Prod.Lex (· < ·) (fun u v : {w // w ∈ T} => kbLt u.1 v.1) (proj a) (proj b) := by
      rintro a b (⟨h0, h1⟩ | ⟨heq, hkb⟩)
      · exact Prod.Lex.left _ _ (show a.1 % 2 < b.1 % 2 by omega)
      · have hpeq : proj a = (b.1 % 2, (proj a).2) := Prod.ext heq rfl; rw [hpeq]
        exact Prod.Lex.right _ hkb
    exact Subrelation.wf (fun {a b} h => hsub a b h) (InvImage.wf proj hwf_prod)
lemma mem_LCode_even {T : Set (List ℕ)} {s w : List ℕ} (hw : w ∈ T) :
    2 * encL w ∈ LCode T s :=
  Or.inl ⟨by omega, by simp [decL_encL, hw]⟩
lemma lcode_iso_cancel {T₁ T₂ : Set (List ℕ)} {s : List ℕ}
    (hwf₁ : WellFounded (fun u v : {w // w ∈ T₁} => kbLt u.1 v.1))
    (_hwf₂ : WellFounded (fun u v : {w // w ∈ T₂} => kbLt u.1 v.1))
    (e₀ : {w // w ∈ T₁} ≃ {w // w ∈ T₂})
    (he₀ : ∀ u v, kbLt u.1 v.1 ↔ kbLt (e₀ u).1 (e₀ v).1)
    (e : {n // n ∈ LCode T₁ s} ≃ {n // n ∈ LCode T₂ s})
    (he : ∀ a b, ltLCode a.1 b.1 ↔ ltLCode (e a).1 (e b).1) :
    ∀ u : {w // w ∈ T₁},
      (e ⟨2 * encL u.1, mem_LCode_even u.2⟩).1 =
      2 * encL (e₀ u).1 := by
  have hlinL := strictLinOrder_ltLCode; intro u
  induction u using hwf₁.induction with
  | h u ih =>
    let a : {n // n ∈ LCode T₁ s} :=
      ⟨2 * encL u.1, Or.inl ⟨by omega, by simp [decL_encL, u.2]⟩⟩
    let b : {n // n ∈ LCode T₂ s} :=
      ⟨2 * encL (e₀ u).1, Or.inl ⟨by omega, by simp [decL_encL, (e₀ u).2]⟩⟩
    change (e a).1 = b.1
    rcases hlinL.trichot (e a).1 b.1 with hlt | heq | hgt
    ·
      have hea_even : (e a).1 % 2 = 0 := by
        rcases hlt with ⟨h0, _⟩ | ⟨heq, _⟩
        · exact h0
        · simp [b] at heq; exact heq
      have hv_mem : decL ((e a).1 / 2) ∈ T₂ := by
        rcases (e a).2 with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · omega
      let v : {w // w ∈ T₂} := ⟨decL ((e a).1 / 2), hv_mem⟩
      have hv_lt : kbLt v.1 (e₀ u).1 := by
        rcases hlt with ⟨_, h1⟩ | ⟨_, hkb⟩
        · simp [b] at h1
        · simpa [b, v, decL_encL] using hkb
      let u' := e₀.symm v
      have hu'_lt : kbLt u'.1 u.1 := (he₀ u' u).mpr (by simpa [u'] using hv_lt)
      have hih := ih u' hu'_lt
      let a' : {n // n ∈ LCode T₁ s} :=
        ⟨2 * encL u'.1, Or.inl ⟨by omega, by simp [decL_encL, u'.2]⟩⟩
      have hea'_eq : (e a').1 = (e a).1 := by
        have : e₀ u' = v := e₀.apply_symm_apply v; rw [hih, this]
        dsimp [v]; rw [encL_decL]; omega
      have ha'_eq : a' = a := e.injective (Subtype.ext hea'_eq)
      have hu'_eq : u' = u := Subtype.ext (by
        have := congrArg (fun x : {n // n ∈ LCode T₁ s} => decL (x.1 / 2)) ha'_eq
        simpa [a', a, decL_encL] using this)
      exact (kbLt_irrefl _ (hu'_eq ▸ hu'_lt)).elim
    · exact heq
    ·
      have hsym_lt : ltLCode (e.symm b).1 a.1 := (he _ _).mpr (by simpa using hgt)
      have hsym_even : (e.symm b).1 % 2 = 0 := by
        rcases hsym_lt with ⟨h0, _⟩ | ⟨heq, _⟩
        · exact h0
        · simp [a] at heq; exact heq
      have hu'_mem : decL ((e.symm b).1 / 2) ∈ T₁ := by
        rcases (e.symm b).2 with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · omega
      let u' : {w // w ∈ T₁} := ⟨decL ((e.symm b).1 / 2), hu'_mem⟩
      have hu'_lt : kbLt u'.1 u.1 := by
        rcases hsym_lt with ⟨_, h1⟩ | ⟨_, hkb⟩
        · simp [a] at h1
        · simpa [a, u', decL_encL] using hkb
      have hih := ih u' hu'_lt
      have hsym_eq : (e.symm b).1 = 2 * encL u'.1 := by dsimp [u']; rw [encL_decL]; omega
      have hb_eq : b.1 = 2 * encL (e₀ u').1 := by
        have h1 : e (e.symm b) = b := e.apply_symm_apply b; rw [← h1]
        have h2 : e.symm b = ⟨2 * encL u'.1,
            Or.inl ⟨by omega, by simp [decL_encL, u'.2]⟩⟩ := Subtype.ext hsym_eq
        rw [h2]; exact hih
      have hv_eq : e₀ u' = e₀ u := Subtype.ext (by
        have := congrArg (fun n => decL (n / 2)) hb_eq
        simpa [b, decL_encL] using this.symm)
      exact (kbLt_irrefl _ (e₀.injective hv_eq ▸ hu'_lt)).elim

/-! #### Bounded formulas (`BForm`) and Kleene Normal Form for `UPi 1` -/
inductive BForm : Type where
  | eq (t₁ t₂ : LTerm) : BForm
  | le (t₁ t₂ : LTerm) : BForm
  | not (b : BForm) : BForm
  | and (b₁ b₂ : BForm) : BForm
  | bAll (i : ℕ) (bound : LTerm) (b : BForm) : BForm
  | bEx (i : ℕ) (bound : LTerm) (b : BForm) : BForm
def BForm.or (b₁ b₂ : BForm) : BForm := .not (.and (.not b₁) (.not b₂))
def BForm.maxNat : BForm → ℕ
  | .eq t₁ t₂ | .le t₁ t₂ => max t₁.maxNat t₂.maxNat
  | .not b => b.maxNat
  | .and b₁ b₂ => max b₁.maxNat b₂.maxNat
  | .bAll i t b | .bEx i t b => max (max (i + 1) t.maxNat) b.maxNat
def BSat (v : ℕ → ℕ) (r : ℕ → Baire) : BForm → Prop
  | .eq t₁ t₂ => LEval v r t₁ = LEval v r t₂
  | .le t₁ t₂ => LEval v r t₁ ≤ LEval v r t₂
  | .not b => ¬ BSat v r b
  | .and b₁ b₂ => BSat v r b₁ ∧ BSat v r b₂
  | .bAll i t b => ∀ k < LEval v r t, BSat (update v i k) r b
  | .bEx i t b => ∃ k < LEval v r t, BSat (update v i k) r b
lemma bsat_congr {b : BForm} :
    ∀ {v₁ v₂ : ℕ → ℕ} {r₁ r₂ : ℕ → Baire},
      (∀ i < b.maxNat, v₁ i = v₂ i) → (∀ j, r₁ j = r₂ j) →
      (BSat v₁ r₁ b ↔ BSat v₂ r₂ b) := by
  induction b with
  | eq t₁ t₂ | le t₁ t₂ =>
    intro v₁ v₂ r₁ r₂ hv hr
    simp only [BSat, BForm.maxNat] at *
    rw [leval_congr (fun i hi => hv i (lt_of_lt_of_le hi (le_max_left _ _))) (fun j _ => hr j),
        leval_congr (fun i hi => hv i (lt_of_lt_of_le hi (le_max_right _ _))) (fun j _ => hr j)]
  | not _ ih => intro v₁ v₂ r₁ r₂ hv hr; exact not_congr (ih hv hr)
  | and _ _ ih₁ ih₂ =>
    intro v₁ v₂ r₁ r₂ hv hr; simp only [BForm.maxNat] at hv
    exact and_congr
      (ih₁ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_left _ _))) hr)
      (ih₂ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_right _ _))) hr)
  | bAll i t _ ih =>
    intro v₁ v₂ r₁ r₂ hv hr
    simp only [BSat, BForm.maxNat] at *
    rw [leval_congr (fun k hk => hv k (lt_of_lt_of_le hk
          (le_trans (le_max_right _ _) (le_max_left _ _)))) (fun j _ => hr j)]
    refine forall_congr' fun k => imp_congr Iff.rfl (ih (fun m hm => ?_) hr)
    by_cases h : m = i
    · subst h; simp
    · simp only [uNe h]; exact hv m (lt_of_lt_of_le hm (le_max_right _ _))
  | bEx i t _ ih =>
    intro v₁ v₂ r₁ r₂ hv hr
    simp only [BSat, BForm.maxNat] at *
    rw [leval_congr (fun k hk => hv k (lt_of_lt_of_le hk
          (le_trans (le_max_right _ _) (le_max_left _ _)))) (fun j _ => hr j)]
    refine exists_congr fun k => and_congr Iff.rfl (ih (fun m hm => ?_) hr)
    by_cases h : m = i
    · subst h; simp
    · simp only [uNe h]; exact hv m (lt_of_lt_of_le hm (le_max_right _ _))
def BForm.mapApp (b : BForm) (j j' : ℕ) (f : LTerm → LTerm) : BForm :=
  match b with
  | .eq t₁ t₂ => .eq (t₁.mapApp j j' f) (t₂.mapApp j j' f)
  | .le t₁ t₂ => .le (t₁.mapApp j j' f) (t₂.mapApp j j' f)
  | .not b' => .not (b'.mapApp j j' f)
  | .and b₁ b₂ => .and (b₁.mapApp j j' f) (b₂.mapApp j j' f)
  | .bAll i t b' => .bAll i (t.mapApp j j' f) (b'.mapApp j j' f)
  | .bEx i t b' => .bEx i (t.mapApp j j' f) (b'.mapApp j j' f)
lemma bsat_mapApp {b : BForm} (j j' : ℕ) (f : LTerm → LTerm) (g : ℕ → ℕ)
    (hf : ∀ v r s, LEval v r (f s) = g (LEval v r s)) :
    ∀ v r, BSat v r (b.mapApp j j' f) ↔
      BSat v (update r j (fun n => r j' (g n))) b := by
  induction b with
  | eq _ _ | le _ _ =>
    intro v r; simp [BForm.mapApp, BSat, leval_mapApp _ j j' f g v r (hf v r)]
  | not _ ih => intro v r; exact not_congr (ih v r)
  | and _ _ ih₁ ih₂ => intro v r; exact and_congr (ih₁ v r) (ih₂ v r)
  | bAll i t _ ih =>
    intro v r; simp only [BForm.mapApp, BSat, leval_mapApp _ j j' f g v r (hf v r)]
    exact forall_congr' fun k => imp_congr Iff.rfl (ih _ r)
  | bEx i t _ ih =>
    intro v r; simp only [BForm.mapApp, BSat, leval_mapApp _ j j' f g v r (hf v r)]
    exact exists_congr fun k => and_congr Iff.rfl (ih _ r)
def BForm.substNat (b : BForm) (i : ℕ) (s : LTerm) : BForm :=
  match b with
  | .eq t₁ t₂ => .eq (t₁.substNat i s) (t₂.substNat i s)
  | .le t₁ t₂ => .le (t₁.substNat i s) (t₂.substNat i s)
  | .not b' => .not (b'.substNat i s)
  | .and b₁ b₂ => .and (b₁.substNat i s) (b₂.substNat i s)
  | .bAll k t b' =>
    if k = i then .bAll k (t.substNat i s) b' else .bAll k (t.substNat i s) (b'.substNat i s)
  | .bEx k t b' =>
    if k = i then .bEx k (t.substNat i s) b' else .bEx k (t.substNat i s) (b'.substNat i s)
lemma leval_substNat_gen (t : LTerm) (i : ℕ) (s : LTerm) (v : ℕ → ℕ) (r : ℕ → Baire) :
    LEval v r (t.substNat i s) = LEval (update v i (LEval v r s)) r t := by
  induction t with
  | const _ => rfl
  | nvar k =>
    simp only [LTerm.substNat, LEval]
    split_ifs with h
    · subst h; simp
    · simp [LEval, uNe h]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [LTerm.substNat, LEval, ih₁, ih₂]
  | app _ _ ih => simp [LTerm.substNat, LEval, ih]
lemma bsat_substNat_closed {b : BForm} (i : ℕ) (s : LTerm) (hs : s.maxNat = 0) :
    ∀ v r, BSat v r (b.substNat i s) ↔ BSat (update v i (LEval v r s)) r b := by
  have hs_indep : ∀ v₁ v₂ r, LEval v₁ r s = LEval v₂ r s := fun v₁ v₂ r =>
    leval_congr (fun k hk => by omega) (fun _ _ => rfl)
  induction b with
  | eq _ _ | le _ _ => intro v r; simp [BForm.substNat, BSat, leval_substNat_gen]
  | not _ ih => intro v r; exact not_congr (ih v r)
  | and _ _ ih₁ ih₂ => intro v r; exact and_congr (ih₁ v r) (ih₂ v r)
  | bAll k t _ ih =>
    intro v r; simp only [BForm.substNat]
    split_ifs with hk
    · subst hk; simp only [BSat, leval_substNat_gen]
      exact forall_congr' fun m => imp_congr Iff.rfl (by simp [update_idem])
    · simp only [BSat, leval_substNat_gen]; refine forall_congr' fun m => imp_congr Iff.rfl ?_
      rw [ih (update v k m) r, hs_indep _ v r, update_comm hk]
  | bEx k t _ ih =>
    intro v r; simp only [BForm.substNat]
    split_ifs with hk
    · subst hk; simp only [BSat, leval_substNat_gen]
      exact exists_congr fun m => and_congr Iff.rfl (by simp [update_idem])
    · simp only [BSat, leval_substNat_gen]; refine exists_congr fun m => and_congr Iff.rfl ?_
      rw [ih (update v k m) r, hs_indep _ v r, update_comm hk]
lemma bsat_mapApp_injPair {b : BForm} (j j' i₀ : ℕ) (hnb : b.maxNat ≤ i₀) :
    ∀ v r, BSat v r (b.mapApp j j' (injPairTerm (.nvar i₀))) ↔
      BSat v (update r j (fun t => r j' (injPair (v i₀) t))) b := by
  induction b with
  | eq t₁ t₂ | le t₁ t₂ =>
    intro v r
    have hf : ∀ s, LEval v r (injPairTerm (.nvar i₀) s) = injPair (v i₀) (LEval v r s) :=
      fun s => by rw [leval_injPairTerm]; rfl
    simp [BForm.mapApp, BSat, leval_mapApp _ j j' _ _ v r hf]
  | not _ ih => intro v r; exact not_congr (ih hnb v r)
  | and _ _ ih₁ ih₂ =>
    intro v r; simp [BForm.maxNat] at hnb; exact and_congr (ih₁ hnb.1 v r) (ih₂ hnb.2 v r)
  | bAll k t _ ih =>
    intro v r; simp only [BForm.maxNat] at hnb; have hki : k ≠ i₀ := by omega
    have hf : ∀ s, LEval v r (injPairTerm (.nvar i₀) s) = injPair (v i₀) (LEval v r s) :=
      fun s => by rw [leval_injPairTerm]; rfl
    simp only [BForm.mapApp, BSat, leval_mapApp _ j j' _ _ v r hf]
    refine forall_congr' fun m => imp_congr Iff.rfl ?_
    rw [ih (by omega) (update v k m) r, uNe hki.symm]
  | bEx k t _ ih =>
    intro v r; simp only [BForm.maxNat] at hnb; have hki : k ≠ i₀ := by omega
    have hf : ∀ s, LEval v r (injPairTerm (.nvar i₀) s) = injPair (v i₀) (LEval v r s) :=
      fun s => by rw [leval_injPairTerm]; rfl
    simp only [BForm.mapApp, BSat, leval_mapApp _ j j' _ _ v r hf]
    refine exists_congr fun m => and_congr Iff.rfl ?_
    rw [ih (by omega) (update v k m) r, uNe hki.symm]
lemma bsat_substNat_var {b : BForm} (i i' : ℕ) (hnb : b.maxNat ≤ i') :
    ∀ v r, BSat v r (b.substNat i (.nvar i')) ↔ BSat (update v i (v i')) r b := by
  induction b with
  | eq _ _ | le _ _ => intro v r; simp [BForm.substNat, BSat, leval_substNat]
  | not _ ih => intro v r; exact not_congr (ih hnb v r)
  | and _ _ ih₁ ih₂ =>
    intro v r; simp [BForm.maxNat] at hnb; exact and_congr (ih₁ hnb.1 v r) (ih₂ hnb.2 v r)
  | bAll k t _ ih =>
    intro v r; simp only [BForm.maxNat] at hnb; simp only [BForm.substNat]
    split_ifs with hk
    · subst hk; simp only [BSat, leval_substNat]
      exact forall_congr' fun m => imp_congr Iff.rfl (by simp [update_idem])
    · simp only [BSat, leval_substNat]; refine forall_congr' fun m => imp_congr Iff.rfl ?_
      rw [ih (by omega) (update v k m) r, uNe (by omega : i' ≠ k), update_comm hk]
  | bEx k t _ ih =>
    intro v r; simp only [BForm.maxNat] at hnb; simp only [BForm.substNat]
    split_ifs with hk
    · subst hk; simp only [BSat, leval_substNat]
      exact exists_congr fun m => and_congr Iff.rfl (by simp [update_idem])
    · simp only [BSat, leval_substNat]; refine exists_congr fun m => and_congr Iff.rfl ?_
      rw [ih (by omega) (update v k m) r, uNe (by omega : i' ≠ k), update_comm hk]

/-! #### Bounded evaluation on finite prefixes `(xp, zp : List ℕ)` -/
def evTB (v : ℕ → ℕ) (xp zp : List ℕ) : LTerm → Option ℕ
  | .const c => some c
  | .nvar i => some (v i)
  | .add t₁ t₂ => (evTB v xp zp t₁).bind fun a => (evTB v xp zp t₂).map (a + ·)
  | .mul t₁ t₂ => (evTB v xp zp t₁).bind fun a => (evTB v xp zp t₂).map (a * ·)
  | .app j t => (evTB v xp zp t).bind fun k =>
      if j = 0 then xp[k]? else if j = 1 then zp[k]? else some 0
def evalBFormAll (f : ℕ → Option Bool) : ℕ → Option Bool
  | 0 => some true
  | n + 1 => (evalBFormAll f n).bind fun b1 => (f n).map (b1 && ·)
def evalBFormEx (f : ℕ → Option Bool) : ℕ → Option Bool
  | 0 => some false
  | n + 1 => (evalBFormEx f n).bind fun b1 => (f n).map (b1 || ·)
def evBF (v : ℕ → ℕ) (xp zp : List ℕ) : BForm → Option Bool
  | .eq t₁ t₂ => (evTB v xp zp t₁).bind fun a => (evTB v xp zp t₂).map fun c => decide (a = c)
  | .le t₁ t₂ => (evTB v xp zp t₁).bind fun a => (evTB v xp zp t₂).map fun c => decide (a ≤ c)
  | .not b => (evBF v xp zp b).map (!·)
  | .and b₁ b₂ => (evBF v xp zp b₁).bind fun a => (evBF v xp zp b₂).map (a && ·)
  | .bAll i t b => (evTB v xp zp t).bind fun bound =>
      evalBFormAll (fun k => evBF (update v i k) xp zp b) bound
  | .bEx i t b => (evTB v xp zp t).bind fun bound =>
      evalBFormEx (fun k => evBF (update v i k) xp zp b) bound
def pairEnv (x z : Baire) : ℕ →
    Baire := fun j => if j = 0 then x else if j = 1 then z else fun _ => 0
lemma evTB_mono {t : LTerm} {v : ℕ → ℕ} {xp xp' zp zp' : List ℕ}
    (hx : xp <+: xp') (hz : zp <+: zp') {val : ℕ}
    (h : evTB v xp zp t = some val) : evTB v xp' zp' t = some val := by
  induction t generalizing val with
  | const _ | nvar _ => exact h
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [evTB, bind_eq_some_iff, map_eq_some_iff] at h ⊢; rcases h with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ih₁ ha, b, ih₂ hb, rfl⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [evTB, bind_eq_some_iff, map_eq_some_iff] at h ⊢; rcases h with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ih₁ ha, b, ih₂ hb, rfl⟩
  | app j t ih =>
    simp only [evTB, bind_eq_some_iff] at h ⊢; rcases h with ⟨k, hk, hval⟩; refine ⟨k, ih hk, ?_⟩
    split_ifs at hval ⊢
    · rcases hx with ⟨u, rfl⟩; rw [List.getElem?_eq_some_iff] at hval ⊢
      rcases hval with ⟨hkl, rfl⟩; exact ⟨by simp; omega, getElem_append_left hkl⟩
    · rcases hz with ⟨u, rfl⟩; rw [List.getElem?_eq_some_iff] at hval ⊢
      rcases hval with ⟨hkl, rfl⟩; exact ⟨by simp; omega, getElem_append_left hkl⟩
    · exact hval
lemma evBF_mono {b : BForm} :
    ∀ {v : ℕ → ℕ} {xp xp' zp zp' : List ℕ},
      xp <+: xp' → zp <+: zp' → ∀ {res : Bool},
      evBF v xp zp b = some res → evBF v xp' zp' b = some res := by
  induction b with
  | eq t₁ t₂ | le t₁ t₂ =>
    intro v xp xp' zp zp' hx hz res h; simp only [evBF, bind_eq_some_iff, map_eq_some_iff] at h ⊢
    rcases h with ⟨a, ha, c, hc, rfl⟩; exact ⟨a, evTB_mono hx hz ha, c, evTB_mono hx hz hc, rfl⟩
  | not _ ih =>
    intro v xp xp' zp zp' hx hz res h; simp only [evBF, map_eq_some_iff] at h ⊢
    rcases h with ⟨a, ha, rfl⟩; exact ⟨a, ih hx hz ha, rfl⟩
  | and _ _ ih₁ ih₂ =>
    intro v xp xp' zp zp' hx hz res h; simp only [evBF, bind_eq_some_iff, map_eq_some_iff] at h ⊢
    rcases h with ⟨a, ha, c, hc, rfl⟩; exact ⟨a, ih₁ hx hz ha, c, ih₂ hx hz hc, rfl⟩
  | bAll i t _ ih =>
    intro v xp xp' zp zp' hx hz res h; simp only [evBF, bind_eq_some_iff] at h ⊢
    rcases h with ⟨bound, hb, hall⟩; refine ⟨bound, evTB_mono hx hz hb, ?_⟩; clear hb
    induction bound generalizing res with
    | zero => exact hall
    | succ n ihn =>
      simp only [evalBFormAll, bind_eq_some_iff, map_eq_some_iff] at hall ⊢
      rcases hall with ⟨b1, hb1, b2, hb2, rfl⟩; exact ⟨b1, ihn hb1, b2, ih hx hz hb2, rfl⟩
  | bEx i t _ ih =>
    intro v xp xp' zp zp' hx hz res h; simp only [evBF, bind_eq_some_iff] at h ⊢
    rcases h with ⟨bound, hb, hex⟩; refine ⟨bound, evTB_mono hx hz hb, ?_⟩; clear hb
    induction bound generalizing res with
    | zero => exact hex
    | succ n ihn =>
      simp only [evalBFormEx, bind_eq_some_iff, map_eq_some_iff] at hex ⊢
      rcases hex with ⟨b1, hb1, b2, hb2, rfl⟩; exact ⟨b1, ihn hb1, b2, ih hx hz hb2, rfl⟩
lemma evalTermB_sound {t : LTerm} {v : ℕ → ℕ} {x z : Baire} {L val : ℕ}
    (h : evTB v (takeP x L) (takeP z L) t = some val) :
    LEval v (pairEnv x z) t = val := by
  induction t generalizing val with
  | const _ | nvar _ => exact Option.some.inj h
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [evTB, bind_eq_some_iff, map_eq_some_iff] at h; rcases h with ⟨a, ha, b, hb, rfl⟩
    simp [LEval, ih₁ ha, ih₂ hb]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [evTB, bind_eq_some_iff, map_eq_some_iff] at h; rcases h with ⟨a, ha, b, hb, rfl⟩
    simp [LEval, ih₁ ha, ih₂ hb]
  | app j t ih =>
    simp only [evTB, bind_eq_some_iff] at h; rcases h with ⟨k, hk, hval⟩
    simp only [LEval, pairEnv, ih hk]
    split_ifs at hval ⊢
    · rw [List.getElem?_eq_some_iff] at hval
      rcases hval with ⟨hkl, rfl⟩; simp [takePrefix_getElem]
    · rw [List.getElem?_eq_some_iff] at hval
      rcases hval with ⟨hkl, rfl⟩; simp [takePrefix_getElem]
    · exact Option.some.inj hval
lemma evalTermB_complete (t : LTerm) (v : ℕ → ℕ) (x z : Baire) :
    ∃ L, evTB v (takeP x L) (takeP z L) t = some (LEval v (pairEnv x z) t) := by
  have htp_pref : ∀ (w : Baire) {m n}, m ≤ n → takeP w m <+: takeP w n := by
    intro w m n hmn; refine ⟨(takeP w n).drop m, ?_⟩; apply ext_getElem
    · simp; omega
    · intro i hi1 hi2
      by_cases h : i < m
      · have hm : i < (takeP w m).length := by rw [takePrefix_length]; exact h
        rw [getElem_append_left hm, takePrefix_getElem, takePrefix_getElem]
      · have hm : (takeP w m).length ≤ i := by rw [takePrefix_length]; omega
        rw [getElem_append_right hm, List.getElem_drop]
        congr 1; rw [takePrefix_length]; omega
  induction t with
  | const _ | nvar _ => exact ⟨0, rfl⟩
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, h1⟩; rcases ih₂ with ⟨L₂, h2⟩; refine ⟨max L₁ L₂, ?_⟩
    have h1' := evTB_mono (htp_pref x (le_max_left L₁ L₂)) (htp_pref z (le_max_left L₁ L₂)) h1
    have h2' := evTB_mono (htp_pref x (le_max_right L₁ L₂)) (htp_pref z (le_max_right L₁ L₂)) h2
    dsimp only [evTB, LEval]; rw [h1', h2']; rfl
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, h1⟩; rcases ih₂ with ⟨L₂, h2⟩; refine ⟨max L₁ L₂, ?_⟩
    have h1' := evTB_mono (htp_pref x (le_max_left L₁ L₂)) (htp_pref z (le_max_left L₁ L₂)) h1
    have h2' := evTB_mono (htp_pref x (le_max_right L₁ L₂)) (htp_pref z (le_max_right L₁ L₂)) h2
    dsimp only [evTB, LEval]; rw [h1', h2']; rfl
  | app j t ih =>
    rcases ih with ⟨L₀, h0⟩; let k := LEval v (pairEnv x z) t; refine ⟨max L₀ (k + 1), ?_⟩
    have h0' := evTB_mono (htp_pref x (le_max_left L₀ (k + 1)))
      (htp_pref z (le_max_left L₀ (k + 1))) h0
    dsimp only [evTB, LEval, pairEnv]; rw [h0', Option.bind_some]
    have hkL : k < max L₀ (k + 1) := lt_of_lt_of_le (lt_succ_self k) (le_max_right _ _)
    split_ifs
    · rw [List.getElem?_eq_some_iff]
      exact ⟨by rw [takePrefix_length]; exact hkL, by rw [takePrefix_getElem]⟩
    · rw [List.getElem?_eq_some_iff]
      exact ⟨by rw [takePrefix_length]; exact hkL, by rw [takePrefix_getElem]⟩
    · rfl
lemma evBF_snd {b : BForm} :
    ∀ {v : ℕ → ℕ} {x z : Baire} {L : ℕ} {res : Bool},
      evBF v (takeP x L) (takeP z L) b = some res →
      (res = true ↔ BSat v (pairEnv x z) b) := by
  induction b with
  | eq t₁ t₂ =>
    intro v x z L res h; simp only [evBF, bind_eq_some_iff, map_eq_some_iff] at h
    rcases h with ⟨a, ha, c, hc, rfl⟩; simp [BSat, evalTermB_sound ha, evalTermB_sound hc]
  | le t₁ t₂ =>
    intro v x z L res h; simp only [evBF, bind_eq_some_iff, map_eq_some_iff] at h
    rcases h with ⟨a, ha, c, hc, rfl⟩; simp [BSat, evalTermB_sound ha, evalTermB_sound hc]
  | not _ ih =>
    intro v x z L res h; simp only [evBF, map_eq_some_iff] at h
    rcases h with ⟨a, ha, rfl⟩; simp [BSat, ← ih ha]
  | and _ _ ih₁ ih₂ =>
    intro v x z L res h; simp only [evBF, bind_eq_some_iff, map_eq_some_iff] at h
    rcases h with ⟨a, ha, c, hc, rfl⟩; simp [BSat, ih₁ ha, ih₂ hc]
  | bAll i t _ ih =>
    intro v x z L res h; simp only [evBF, bind_eq_some_iff] at h
    rcases h with ⟨bound, hb, hall⟩; simp only [BSat, evalTermB_sound hb]; clear hb
    induction bound generalizing res with
    | zero =>
      have : res = true := (Option.some.inj hall).symm; simp [this]
    | succ n ihn =>
      simp only [evalBFormAll, bind_eq_some_iff, map_eq_some_iff] at hall
      rcases hall with ⟨b1, hb1, b2, hb2, rfl⟩; simp only [Bool.and_eq_true, ihn hb1, ih hb2]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        rcases lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact h1 k hlt
        · exact h2
      · intro h; exact ⟨fun k hk => h k (lt_succ_of_lt hk), h n (lt_succ_self n)⟩
  | bEx i t _ ih =>
    intro v x z L res h; simp only [evBF, bind_eq_some_iff] at h
    rcases h with ⟨bound, hb, hex⟩; simp only [BSat, evalTermB_sound hb]; clear hb
    induction bound generalizing res with
    | zero =>
      have : res = false := (Option.some.inj hex).symm; simp [this]
    | succ n ihn =>
      simp only [evalBFormEx, bind_eq_some_iff, map_eq_some_iff] at hex
      rcases hex with ⟨b1, hb1, b2, hb2, rfl⟩; simp only [Bool.or_eq_true, ihn hb1, ih hb2]
      constructor
      · rintro (⟨k, hk, h⟩ | h)
        · exact ⟨k, lt_succ_of_lt hk, h⟩
        · exact ⟨n, lt_succ_self n, h⟩
      · rintro ⟨k, hk, h⟩
        rcases lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inl ⟨k, hlt, h⟩
        · exact Or.inr h
lemma evBF_comp (b : BForm) :
    ∀ (v : ℕ → ℕ) (x z : Baire),
      ∃ L res, evBF v (takeP x L) (takeP z L) b = some res := by
  have htp_pref : ∀ (w : Baire) {m n}, m ≤ n → takeP w m <+: takeP w n := by
    intro w m n hmn; refine ⟨(takeP w n).drop m, ?_⟩; apply ext_getElem
    · simp; omega
    · intro i hi1 hi2
      by_cases h : i < m
      · have hm : i < (takeP w m).length := by rw [takePrefix_length]; exact h
        rw [getElem_append_left hm, takePrefix_getElem, takePrefix_getElem]
      · have hm : (takeP w m).length ≤ i := by rw [takePrefix_length]; omega
        rw [getElem_append_right hm, List.getElem_drop]
        congr 1; rw [takePrefix_length]; omega
  induction b with
  | eq t₁ t₂ =>
    intro v x z; rcases evalTermB_complete t₁ v x z with ⟨L₁, h1⟩
    rcases evalTermB_complete t₂ v x z with ⟨L₂, h2⟩
    have h1' := evTB_mono (htp_pref x (le_max_left L₁ L₂)) (htp_pref z (le_max_left L₁ L₂)) h1
    have h2' := evTB_mono (htp_pref x (le_max_right L₁ L₂)) (htp_pref z (le_max_right L₁ L₂)) h2
    refine ⟨max L₁ L₂, decide (LEval v (pairEnv x z) t₁ = LEval v (pairEnv x z) t₂), ?_⟩
    dsimp only [evBF]; rw [h1', h2']; rfl
  | le t₁ t₂ =>
    intro v x z; rcases evalTermB_complete t₁ v x z with ⟨L₁, h1⟩
    rcases evalTermB_complete t₂ v x z with ⟨L₂, h2⟩
    have h1' := evTB_mono (htp_pref x (le_max_left L₁ L₂)) (htp_pref z (le_max_left L₁ L₂)) h1
    have h2' := evTB_mono (htp_pref x (le_max_right L₁ L₂)) (htp_pref z (le_max_right L₁ L₂)) h2
    refine ⟨max L₁ L₂, decide (LEval v (pairEnv x z) t₁ ≤ LEval v (pairEnv x z) t₂), ?_⟩
    dsimp only [evBF]; rw [h1', h2']; rfl
  | not _ ih =>
    intro v x z; rcases ih v x z with ⟨L, res, h⟩; exact ⟨L, !res, by simp [evBF, h]⟩
  | and _ _ ih₁ ih₂ =>
    intro v x z; rcases ih₁ v x z with ⟨L₁, r₁, h1⟩; rcases ih₂ v x z with ⟨L₂, r₂, h2⟩
    have h1' := evBF_mono (htp_pref x (le_max_left L₁ L₂)) (htp_pref z (le_max_left L₁ L₂)) h1
    have h2' := evBF_mono (htp_pref x (le_max_right L₁ L₂)) (htp_pref z (le_max_right L₁ L₂)) h2
    exact ⟨max L₁ L₂, r₁ && r₂, by simp [evBF, h1', h2']⟩
  | bAll i t b' ih =>
    intro v x z; rcases evalTermB_complete t v x z with ⟨L₀, h0⟩
    let bound := LEval v (pairEnv x z) t
    have hstep : ∀ n, ∃ L r, evalBFormAll (fun k =>
        evBF (update v i k) (takeP x L) (takeP z L) b') n = some r := by
      intro n
      induction n with
      | zero => exact ⟨0, true, rfl⟩
      | succ n ihn =>
        rcases ihn with ⟨L₁, r₁, h1⟩; rcases ih (update v i n) x z with ⟨L₂, r₂, h2⟩
        let L := max L₁ L₂
        have h1' : evalBFormAll (fun k =>
            evBF (update v i k) (takeP x L) (takeP z L) b') n = some r₁ := by
          have hmono_all : ∀ m, ∀ {res},
              evalBFormAll (fun k =>
                evBF (update v i k) (takeP x L₁) (takeP z L₁) b') m = some res →
              evalBFormAll (fun k =>
                evBF (update v i k) (takeP x L) (takeP z L) b') m = some res := by
            intro m
            induction m with
            | zero => intro res hr; exact hr
            | succ m ihm =>
              intro res hr; simp only [evalBFormAll, bind_eq_some_iff, map_eq_some_iff] at hr ⊢
              rcases hr with ⟨a, ha, c, hc, rfl⟩
              exact ⟨a, ihm ha, c,
                evBF_mono (htp_pref x (le_max_left _ _)) (htp_pref z (le_max_left _ _)) hc, rfl⟩
          exact hmono_all n h1
        have h2' : evBF (update v i n) (takeP x L) (takeP z L) b' = some r₂ :=
          evBF_mono (htp_pref x (le_max_right L₁ L₂)) (htp_pref z (le_max_right L₁ L₂)) h2
        exact ⟨L, r₁ && r₂, by simp [evalBFormAll, h1', h2']⟩
    rcases hstep bound with ⟨L₁, r₁, h1⟩; let L := max L₀ L₁
    have h0' : evTB v (takeP x L) (takeP z L) t = some (LEval v (pairEnv x z) t) :=
      evTB_mono (htp_pref x (le_max_left L₀ L₁)) (htp_pref z (le_max_left L₀ L₁)) h0
    have h1' : evalBFormAll (fun k =>
        evBF (update v i k) (takeP x L) (takeP z L) b') bound = some r₁ := by
      have hmono : ∀ m {res},
          evalBFormAll (fun k =>
            evBF (update v i k) (takeP x L₁) (takeP z L₁) b') m = some res →
          evalBFormAll (fun k =>
            evBF (update v i k) (takeP x L) (takeP z L) b') m = some res := by
        intro m; induction m with
        | zero => intro res hr; exact hr
        | succ m ihm =>
          intro res hr; simp only [evalBFormAll, bind_eq_some_iff, map_eq_some_iff] at hr ⊢
          rcases hr with ⟨a, ha, c, hc, rfl⟩
          exact ⟨a, ihm ha, c,
            evBF_mono (htp_pref x (le_max_right L₀ L₁)) (htp_pref z (le_max_right L₀ L₁)) hc, rfl⟩
      exact hmono bound h1
    dsimp [bound] at h1'; exact ⟨L, r₁, by simp [evBF, h0', h1']⟩
  | bEx i t b' ih =>
    intro v x z; rcases evalTermB_complete t v x z with ⟨L₀, h0⟩
    let bound := LEval v (pairEnv x z) t
    have hstep : ∀ n, ∃ L r, evalBFormEx (fun k =>
        evBF (update v i k) (takeP x L) (takeP z L) b') n = some r := by
      intro n
      induction n with
      | zero => exact ⟨0, false, rfl⟩
      | succ n ihn =>
        rcases ihn with ⟨L₁, r₁, h1⟩; rcases ih (update v i n) x z with ⟨L₂, r₂, h2⟩
        let L := max L₁ L₂
        have h1' : evalBFormEx (fun k =>
            evBF (update v i k) (takeP x L) (takeP z L) b') n = some r₁ := by
          have hmono_ex : ∀ m, ∀ {res},
              evalBFormEx (fun k =>
                evBF (update v i k) (takeP x L₁) (takeP z L₁) b') m = some res →
              evalBFormEx (fun k =>
                evBF (update v i k) (takeP x L) (takeP z L) b') m = some res := by
            intro m
            induction m with
            | zero => intro res hr; exact hr
            | succ m ihm =>
              intro res hr; simp only [evalBFormEx, bind_eq_some_iff, map_eq_some_iff] at hr ⊢
              rcases hr with ⟨a, ha, c, hc, rfl⟩
              exact ⟨a, ihm ha, c,
                evBF_mono (htp_pref x (le_max_left _ _)) (htp_pref z (le_max_left _ _)) hc, rfl⟩
          exact hmono_ex n h1
        have h2' : evBF (update v i n) (takeP x L) (takeP z L) b' = some r₂ :=
          evBF_mono (htp_pref x (le_max_right L₁ L₂)) (htp_pref z (le_max_right L₁ L₂)) h2
        exact ⟨L, r₁ || r₂, by simp [evalBFormEx, h1', h2']⟩
    rcases hstep bound with ⟨L₁, r₁, h1⟩; let L := max L₀ L₁
    have h0' : evTB v (takeP x L) (takeP z L) t = some (LEval v (pairEnv x z) t) :=
      evTB_mono (htp_pref x (le_max_left L₀ L₁)) (htp_pref z (le_max_left L₀ L₁)) h0
    have h1' : evalBFormEx (fun k =>
        evBF (update v i k) (takeP x L) (takeP z L) b') bound = some r₁ := by
      have hmono : ∀ m {res},
          evalBFormEx (fun k =>
            evBF (update v i k) (takeP x L₁) (takeP z L₁) b') m = some res →
          evalBFormEx (fun k =>
            evBF (update v i k) (takeP x L) (takeP z L) b') m = some res := by
        intro m; induction m with
        | zero => intro res hr; exact hr
        | succ m ihm =>
          intro res hr; simp only [evalBFormEx, bind_eq_some_iff, map_eq_some_iff] at hr ⊢
          rcases hr with ⟨a, ha, c, hc, rfl⟩
          exact ⟨a, ihm ha, c,
            evBF_mono (htp_pref x (le_max_right L₀ L₁)) (htp_pref z (le_max_right L₀ L₁)) hc, rfl⟩
      exact hmono bound h1
    dsimp [bound] at h1'; exact ⟨L, r₁, by simp [evBF, h0', h1']⟩

/-! #### Δ¹₁ definability of `evTB` and `evBF` on `(takeP (r 0) len, decL m)` -/
lemma evalTermB_congr {t : LTerm} {v₁ v₂ : ℕ → ℕ} {xp zp : List ℕ}
    (hv : ∀ i < t.maxNat, v₁ i = v₂ i) :
    evTB v₁ xp zp t = evTB v₂ xp zp t := by
  induction t with
  | const _ => rfl
  | nvar i => simp [evTB, hv i (by simp [LTerm.maxNat])]
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ =>
    simp only [LTerm.maxNat] at hv
    simp [evTB,
      ih₁ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_left _ _))),
      ih₂ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_right _ _)))]
  | app _ _ ih => simp [evTB, ih hv]
lemma evalBForm_congr {b : BForm} :
    ∀ {v₁ v₂ : ℕ → ℕ} {xp zp : List ℕ},
      (∀ i < b.maxNat, v₁ i = v₂ i) →
      evBF v₁ xp zp b = evBF v₂ xp zp b := by
  induction b with
  | eq t₁ t₂ | le t₁ t₂ =>
    intro v₁ v₂ xp zp hv; simp only [BForm.maxNat] at hv
    simp [evBF,
      evalTermB_congr (fun i hi => hv i (lt_of_lt_of_le hi (le_max_left _ _))),
      evalTermB_congr (fun i hi => hv i (lt_of_lt_of_le hi (le_max_right _ _)))]
  | not _ ih => intro v₁ v₂ xp zp hv; simp [evBF, ih hv]
  | and _ _ ih₁ ih₂ =>
    intro v₁ v₂ xp zp hv; simp only [BForm.maxNat] at hv
    simp [evBF,
      ih₁ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_left _ _))),
      ih₂ (fun i hi => hv i (lt_of_lt_of_le hi (le_max_right _ _)))]
  | bAll i t b' ih =>
    intro v₁ v₂ xp zp hv; simp only [BForm.maxNat] at hv
    have ht := evalTermB_congr (xp := xp) (zp := zp) (t := t)
      (fun m hm => hv m (lt_of_lt_of_le hm (le_trans (le_max_right _ _) (le_max_left _ _))))
    simp only [evBF, ht]
    congr 1; funext bound
    have hfun : (fun k => evBF (update v₁ i k) xp zp b') =
        (fun k => evBF (update v₂ i k) xp zp b') := by
      funext k
      apply ih; intro m hm
      by_cases h : m = i
      · subst h; simp
      · simp [uNe h, hv m (lt_of_lt_of_le hm (le_max_right _ _))]
    rw [hfun]
  | bEx i t b' ih =>
    intro v₁ v₂ xp zp hv; simp only [BForm.maxNat] at hv
    have ht := evalTermB_congr (xp := xp) (zp := zp) (t := t)
      (fun m hm => hv m (lt_of_lt_of_le hm (le_trans (le_max_right _ _) (le_max_left _ _))))
    simp only [evBF, ht]
    congr 1; funext bound
    have hfun : (fun k => evBF (update v₁ i k) xp zp b') =
        (fun k => evBF (update v₂ i k) xp zp b') := by
      funext k
      apply ih; intro m hm
      by_cases h : m = i
      · subst h; simp
      · simp [uNe h, hv m (lt_of_lt_of_le hm (le_max_right _ _))]
    rw [hfun]
lemma ld1_evTB (t : LTerm) :
    ∀ (im ilen ival : ℕ), t.maxNat ≤ im → im < ilen → ilen < ival →
      LDelta1 (fun v r =>
        evTB v (takeP (r 0) (v ilen)) (decL (v im)) t = some (v ival)) := by
  induction t with
  | const c =>
    intro im ilen ival _ _ _
    exact LDelta1.of_arith ⟨.eq (.const c) (.nvar ival), trivial, fun v r => by
      simp [evTB, LSat, LEval]⟩
  | nvar i =>
    intro im ilen ival _ _ _; exact (ldelta1_eq_nat i ival).iff_ext fun v r => by simp [evTB]
  | add t₁ t₂ ih₁ ih₂ =>
    intro im ilen ival h1 h2 h3; simp only [LTerm.maxNat] at h1
    let ia := ival + 1; let ib := ival + 2
    have hA := ih₁ im ilen ia (le_trans (le_max_left _ _) h1) h2 (by omega)
    have hB := ih₂ im ilen ib (le_trans (le_max_right _ _) h1) h2 (by omega)
    have hsum : LDelta1 (fun v _ => v ia + v ib = v ival) :=
      LDelta1.of_arith ⟨.eq (.add (.nvar ia) (.nvar ib)) (.nvar ival), trivial, fun _ _ => Iff.rfl⟩
    have hex := LDelta1.exNat ia (LDelta1.exNat ib (hA.and (hB.and hsum)))
    refine hex.iff_ext fun v r => ?_
    simp only [evTB, bind_eq_some_iff, map_eq_some_iff,
      uNe (by omega : ilen ≠ ib), uNe (by omega : im ≠ ib),
      uNe (by omega : ilen ≠ ia), uNe (by omega : im ≠ ia),
      uNe (by omega : ival ≠ ib), uNe (by omega : ival ≠ ia),
      uNe (by omega : ia ≠ ib), update_self]
    have hc1 : ∀ a b, evTB (update (update v ia a) ib b)
        (takeP (r 0) (v ilen)) (decL (v im)) t₁ =
        evTB v (takeP (r 0) (v ilen)) (decL (v im)) t₁ := fun a b =>
      evalTermB_congr fun i hi => by
        simp [uNe (by omega : i ≠ ib), uNe (by omega : i ≠ ia)]
    have hc2 : ∀ a b, evTB (update (update v ia a) ib b)
        (takeP (r 0) (v ilen)) (decL (v im)) t₂ =
        evTB v (takeP (r 0) (v ilen)) (decL (v im)) t₂ := fun a b =>
      evalTermB_congr fun i hi => by
        simp [uNe (by omega : i ≠ ib), uNe (by omega : i ≠ ia)]
    simp only [hc1, hc2]
    exact ⟨fun ⟨a, b, ha, hb, hab⟩ => ⟨a, ha, b, hb, hab⟩,
           fun ⟨a, ha, b, hb, hab⟩ => ⟨a, b, ha, hb, hab⟩⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    intro im ilen ival h1 h2 h3; simp only [LTerm.maxNat] at h1
    let ia := ival + 1; let ib := ival + 2
    have hA := ih₁ im ilen ia (le_trans (le_max_left _ _) h1) h2 (by omega)
    have hB := ih₂ im ilen ib (le_trans (le_max_right _ _) h1) h2 (by omega)
    have hmul : LDelta1 (fun v _ => v ia * v ib = v ival) :=
      LDelta1.of_arith ⟨.eq (.mul (.nvar ia) (.nvar ib)) (.nvar ival), trivial, fun _ _ => Iff.rfl⟩
    have hex := LDelta1.exNat ia (LDelta1.exNat ib (hA.and (hB.and hmul)))
    refine hex.iff_ext fun v r => ?_
    simp only [evTB, bind_eq_some_iff, map_eq_some_iff,
      uNe (by omega : ilen ≠ ib), uNe (by omega : im ≠ ib),
      uNe (by omega : ilen ≠ ia), uNe (by omega : im ≠ ia),
      uNe (by omega : ival ≠ ib), uNe (by omega : ival ≠ ia),
      uNe (by omega : ia ≠ ib), update_self]
    have hc1 : ∀ a b, evTB (update (update v ia a) ib b)
        (takeP (r 0) (v ilen)) (decL (v im)) t₁ =
        evTB v (takeP (r 0) (v ilen)) (decL (v im)) t₁ := fun a b =>
      evalTermB_congr fun i hi => by
        simp [uNe (by omega : i ≠ ib), uNe (by omega : i ≠ ia)]
    have hc2 : ∀ a b, evTB (update (update v ia a) ib b)
        (takeP (r 0) (v ilen)) (decL (v im)) t₂ =
        evTB v (takeP (r 0) (v ilen)) (decL (v im)) t₂ := fun a b =>
      evalTermB_congr fun i hi => by
        simp [uNe (by omega : i ≠ ib), uNe (by omega : i ≠ ia)]
    simp only [hc1, hc2]
    exact ⟨fun ⟨a, b, ha, hb, hab⟩ => ⟨a, ha, b, hb, hab⟩,
           fun ⟨a, ha, b, hb, hab⟩ => ⟨a, b, ha, hb, hab⟩⟩
  | app j t ih =>
    intro im ilen ival h1 h2 h3; let ik := ival + 1; have hT := ih im ilen ik h1 h2 (by omega)
    have hlookup : LDelta1 (fun v r =>
        (if j = 0 then (takeP (r 0) (v ilen))[v ik]?
         else if j = 1 then (decL (v im))[v ik]? else some 0) = some (v ival)) := by
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : LDelta1 (fun v r => v ik < v ilen ∧ r 0 (v ik) = v ival) :=
          (ldelta1_lt_nat ik ilen).and (LDelta1.of_arith ⟨.eq (.app 0 (.nvar ik)) (.nvar ival),
            trivial, fun _ _ => Iff.rfl⟩)
        refine h0.iff_ext fun v r => ?_; simp [List.getElem?_eq_some_iff]
      · by_cases hj1 : j = 1
        · subst hj1; refine (ldelta1_listGet im ik ival).iff_ext fun v r => ?_
          simp [List.getElem?_eq_some_iff]
        · have h0 : LDelta1 (fun v _ => 0 = v ival) :=
            LDelta1.of_arith ⟨.eq (.const 0) (.nvar ival), trivial, fun _ _ => Iff.rfl⟩
          refine h0.iff_ext fun v r => ?_; simp [hj0, hj1]
    have hex := LDelta1.exNat ik (hT.and hlookup); refine hex.iff_ext fun v r => ?_
    simp only [evTB, bind_eq_some_iff, uNe (by omega : ilen ≠ ik), uNe (by omega : im ≠ ik),
      uNe (by omega : ival ≠ ik), update_self]
    have hc : ∀ k, evTB (update v ik k)
        (takeP (r 0) (v ilen)) (decL (v im)) t =
        evTB v (takeP (r 0) (v ilen)) (decL (v im)) t := fun k => by
      simp only [LTerm.maxNat] at h1
      exact evalTermB_congr fun i hi => by simp [uNe (by omega : i ≠ ik)]
    simp only [hc]
lemma evalBFormAll_eq_some_true (f : ℕ → Option Bool) (n : ℕ) :
    evalBFormAll f n = some true ↔ ∀ k < n, f k = some true := by
  induction n with
  | zero => simp [evalBFormAll]
  | succ n ih =>
    simp only [evalBFormAll, bind_eq_some_iff, map_eq_some_iff,
      Bool.and_eq_true]
    constructor
    · rintro ⟨b1, hb1, b2, hb2, rfl, rfl⟩ k hk
      rcases lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (ih.mp hb1) k hlt
      · exact hb2
    · intro h
      exact ⟨true, ih.mpr fun k hk => h k (lt_succ_of_lt hk),
             true, h n (lt_succ_self n), ⟨rfl, rfl⟩⟩
lemma evalBFormAll_eq_some_false (f : ℕ → Option Bool) (n : ℕ) :
    evalBFormAll f n = some false ↔
    (∀ k < n, (f k = some true ∨ f k = some false)) ∧ ∃ k < n, f k = some false := by
  induction n with
  | zero => simp [evalBFormAll]
  | succ n ih =>
    simp only [evalBFormAll, bind_eq_some_iff, map_eq_some_iff]; constructor
    · rintro ⟨b1, hb1, b2, hb2, heq⟩
      cases b1 <;> cases b2 <;> simp at heq
      · rcases ih.mp hb1 with ⟨hall, k, hk, hkf⟩
        refine ⟨fun m hm => ?_, k, lt_succ_of_lt hk, hkf⟩
        rcases lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hall m hlt
        · exact Or.inr hb2
      · rcases ih.mp hb1 with ⟨hall, k, hk, hkf⟩
        refine ⟨fun m hm => ?_, k, lt_succ_of_lt hk, hkf⟩
        rcases lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hall m hlt
        · exact Or.inl hb2
      · have hall := (evalBFormAll_eq_some_true f n).mp hb1
        refine ⟨fun m hm => ?_, n, lt_succ_self n, hb2⟩
        rcases lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact Or.inl (hall m hlt)
        · exact Or.inr hb2
    · rintro ⟨hall, k, hk, hkf⟩
      rcases lt_succ_iff_lt_or_eq.mp hk with hlt | hkeq
      · have hb1 : evalBFormAll f n = some false :=
          ih.mpr ⟨fun m hm => hall m (lt_succ_of_lt hm), k, hlt, hkf⟩
        rcases hall n (lt_succ_self n) with ht | hf
        · exact ⟨false, hb1, true, ht, rfl⟩
        · exact ⟨false, hb1, false, hf, rfl⟩
      · subst hkeq
        by_cases hall_n : ∀ m < k, f m = some true
        · exact ⟨true, (evalBFormAll_eq_some_true f k).mpr hall_n, false, hkf, rfl⟩
        · rw [not_forall] at hall_n; rcases hall_n with ⟨m, hm⟩; rw [Classical.not_imp] at hm
          have hmf : f m = some false := by
            rcases hall m (lt_succ_of_lt hm.1) with ht | hf
            · exact (hm.2 ht).elim
            · exact hf
          exact ⟨false, ih.mpr ⟨fun j hj => hall j (lt_succ_of_lt hj), m, hm.1, hmf⟩,
                 false, hkf, rfl⟩
lemma evalBFormEx_eq_some_false (f : ℕ → Option Bool) (n : ℕ) :
    evalBFormEx f n = some false ↔ ∀ k < n, f k = some false := by
  induction n with
  | zero => simp [evalBFormEx]
  | succ n ih =>
    simp only [evalBFormEx, bind_eq_some_iff, map_eq_some_iff]; constructor
    · rintro ⟨b1, hb1, b2, hb2, heq⟩
      cases b1 <;> cases b2 <;> simp at heq
      intro k hk
      rcases lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (ih.mp hb1) k hlt
      · exact hb2
    · intro h
      exact ⟨false, ih.mpr fun k hk => h k (lt_succ_of_lt hk),
             false, h n (lt_succ_self n), rfl⟩
lemma evalBFormEx_eq_some_true (f : ℕ → Option Bool) (n : ℕ) :
    evalBFormEx f n = some true ↔
    (∀ k < n, (f k = some true ∨ f k = some false)) ∧ ∃ k < n, f k = some true := by
  induction n with
  | zero => simp [evalBFormEx]
  | succ n ih =>
    simp only [evalBFormEx, bind_eq_some_iff, map_eq_some_iff]; constructor
    · rintro ⟨b1, hb1, b2, hb2, heq⟩
      cases b1 <;> cases b2 <;> simp at heq
      · have hall := (evalBFormEx_eq_some_false f n).mp hb1
        refine ⟨fun m hm => ?_, n, lt_succ_self n, hb2⟩
        rcases lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact Or.inr (hall m hlt)
        · exact Or.inl hb2
      · rcases ih.mp hb1 with ⟨hall, k, hk, hkt⟩
        refine ⟨fun m hm => ?_, k, lt_succ_of_lt hk, hkt⟩
        rcases lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hall m hlt
        · exact Or.inr hb2
      · rcases ih.mp hb1 with ⟨hall, k, hk, hkt⟩
        refine ⟨fun m hm => ?_, k, lt_succ_of_lt hk, hkt⟩
        rcases lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact hall m hlt
        · exact Or.inl hb2
    · rintro ⟨hall, k, hk, hkt⟩
      rcases lt_succ_iff_lt_or_eq.mp hk with hlt | hkeq
      · have hb1 : evalBFormEx f n = some true :=
          ih.mpr ⟨fun m hm => hall m (lt_succ_of_lt hm), k, hlt, hkt⟩
        rcases hall n (lt_succ_self n) with ht | hf
        · exact ⟨true, hb1, true, ht, rfl⟩
        · exact ⟨true, hb1, false, hf, rfl⟩
      · subst hkeq
        by_cases hall_n : ∀ m < k, f m = some false
        · exact ⟨false, (evalBFormEx_eq_some_false f k).mpr hall_n, true, hkt, rfl⟩
        · rw [not_forall] at hall_n; rcases hall_n with ⟨m, hm⟩; rw [Classical.not_imp] at hm
          have hmt : f m = some true := by
            rcases hall m (lt_succ_of_lt hm.1) with ht | hf
            · exact ht
            · exact (hm.2 hf).elim
          exact ⟨true, ih.mpr ⟨fun j hj => hall j (lt_succ_of_lt hj), m, hm.1, hmt⟩,
                 true, hkt, rfl⟩
lemma ld1_evBF (b : BForm) :
    ∀ (im ilen : ℕ), b.maxNat ≤ im → im < ilen →
      LDelta1 (fun v r =>
        evBF v (takeP (r 0) (v ilen)) (decL (v im)) b = some true) ∧
      LDelta1 (fun v r =>
        evBF v (takeP (r 0) (v ilen)) (decL (v im)) b = some false) := by
  induction b with
  | eq t₁ t₂ =>
    intro im ilen h1 h2; simp only [BForm.maxNat] at h1; let ia := ilen + 1; let ib := ilen + 2
    have hA := ld1_evTB t₁ im ilen ia (le_trans (le_max_left _ _) h1) h2 (by omega)
    have hB := ld1_evTB t₂ im ilen ib (le_trans (le_max_right _ _) h1) h2 (by omega)
    have hcongr : ∀ s : LTerm, s.maxNat ≤ im → ∀ (v : ℕ → ℕ) (r : ℕ → Baire) a c,
        evTB (update (update v ia a) ib c)
          (takeP (r 0) (v ilen)) (decL (v im)) s =
        evTB v (takeP (r 0) (v ilen)) (decL (v im)) s := fun s hs v r a c =>
      evalTermB_congr fun i hi => by
        simp [uNe (by omega : i ≠ ib), uNe (by omega : i ≠ ia)]
    constructor
    · refine (LDelta1.exNat ia (LDelta1.exNat ib (hA.and (hB.and (ldelta1_eq_nat ia ib))))).iff_ext
        fun v r => ?_
      simp only [evBF, bind_eq_some_iff, map_eq_some_iff, decide_eq_true_iff,
        uNe (by omega : ilen ≠ ib), uNe (by omega : im ≠ ib),
        uNe (by omega : ilen ≠ ia), uNe (by omega : im ≠ ia),
        uNe (by omega : ia ≠ ib), update_self,
        hcongr t₁ (le_trans (le_max_left _ _) h1), hcongr t₂ (le_trans (le_max_right _ _) h1)]
      exact ⟨fun ⟨a, c, ha, hc, h⟩ => ⟨a, ha, c, hc, h⟩, fun ⟨a, ha, c, hc, h⟩ => ⟨a, c, ha, hc, h⟩⟩
    · refine (LDelta1.exNat ia (LDelta1.exNat ib (hA.and (hB.and (ldelta1_eq_nat ia
      ib).not)))).iff_ext
        fun v r => ?_
      simp only [evBF, bind_eq_some_iff, map_eq_some_iff, decide_eq_false_iff_not,
        uNe (by omega : ilen ≠ ib), uNe (by omega : im ≠ ib),
        uNe (by omega : ilen ≠ ia), uNe (by omega : im ≠ ia),
        uNe (by omega : ia ≠ ib), update_self,
        hcongr t₁ (le_trans (le_max_left _ _) h1), hcongr t₂ (le_trans (le_max_right _ _) h1)]
      exact ⟨fun ⟨a, c, ha, hc, h⟩ => ⟨a, ha, c, hc, h⟩, fun ⟨a, ha, c, hc, h⟩ => ⟨a, c, ha, hc, h⟩⟩
  | le t₁ t₂ =>
    intro im ilen h1 h2; simp only [BForm.maxNat] at h1; let ia := ilen + 1; let ib := ilen + 2
    have hA := ld1_evTB t₁ im ilen ia (le_trans (le_max_left _ _) h1) h2 (by omega)
    have hB := ld1_evTB t₂ im ilen ib (le_trans (le_max_right _ _) h1) h2 (by omega)
    have hcongr : ∀ s : LTerm, s.maxNat ≤ im → ∀ (v : ℕ → ℕ) (r : ℕ → Baire) a c,
        evTB (update (update v ia a) ib c)
          (takeP (r 0) (v ilen)) (decL (v im)) s =
        evTB v (takeP (r 0) (v ilen)) (decL (v im)) s := fun s hs v r a c =>
      evalTermB_congr fun i hi => by
        simp [uNe (by omega : i ≠ ib), uNe (by omega : i ≠ ia)]
    constructor
    · refine (LDelta1.exNat ia (LDelta1.exNat ib (hA.and (hB.and (ldelta1_le_nat ia ib))))).iff_ext
        fun v r => ?_
      simp only [evBF, bind_eq_some_iff, map_eq_some_iff, decide_eq_true_iff,
        uNe (by omega : ilen ≠ ib), uNe (by omega : im ≠ ib),
        uNe (by omega : ilen ≠ ia), uNe (by omega : im ≠ ia),
        uNe (by omega : ia ≠ ib), update_self,
        hcongr t₁ (le_trans (le_max_left _ _) h1), hcongr t₂ (le_trans (le_max_right _ _) h1)]
      exact ⟨fun ⟨a, c, ha, hc, h⟩ => ⟨a, ha, c, hc, h⟩, fun ⟨a, ha, c, hc, h⟩ => ⟨a, c, ha, hc, h⟩⟩
    · refine (LDelta1.exNat ia (LDelta1.exNat ib (hA.and (hB.and (ldelta1_le_nat ia
      ib).not)))).iff_ext
        fun v r => ?_
      simp only [evBF, bind_eq_some_iff, map_eq_some_iff, decide_eq_false_iff_not,
        uNe (by omega : ilen ≠ ib), uNe (by omega : im ≠ ib),
        uNe (by omega : ilen ≠ ia), uNe (by omega : im ≠ ia),
        uNe (by omega : ia ≠ ib), update_self,
        hcongr t₁ (le_trans (le_max_left _ _) h1), hcongr t₂ (le_trans (le_max_right _ _) h1)]
      exact ⟨fun ⟨a, c, ha, hc, h⟩ => ⟨a, ha, c, hc, h⟩, fun ⟨a, ha, c, hc, h⟩ => ⟨a, c, ha, hc, h⟩⟩
  | not b ih =>
    intro im ilen h1 h2; rcases ih im ilen h1 h2 with ⟨ht, hf⟩; constructor
    · refine hf.iff_ext fun v r => ?_; simp only [evBF, map_eq_some_iff]
      exact ⟨fun h => ⟨false, h, rfl⟩, fun ⟨a, ha, h⟩ => by cases a <;> simp at h; exact ha⟩
    · refine ht.iff_ext fun v r => ?_; simp only [evBF, map_eq_some_iff]
      exact ⟨fun h => ⟨true, h, rfl⟩, fun ⟨a, ha, h⟩ => by cases a <;> simp at h; exact ha⟩
  | and b₁ b₂ ih₁ ih₂ =>
    intro im ilen h1 h2; simp only [BForm.maxNat] at h1
    rcases ih₁ im ilen (le_trans (le_max_left _ _) h1) h2 with ⟨ht1, hf1⟩
    rcases ih₂ im ilen (le_trans (le_max_right _ _) h1) h2 with ⟨ht2, hf2⟩; constructor
    · refine (ht1.and ht2).iff_ext fun v r => ?_
      simp only [evBF, bind_eq_some_iff, map_eq_some_iff, Bool.and_eq_true]
      exact ⟨fun ⟨h1, h2⟩ => ⟨true, h1, true, h2, ⟨rfl, rfl⟩⟩,
             fun ⟨a, ha, c, hc, h⟩ => by cases a <;> cases c <;> simp at h; exact ⟨ha, hc⟩⟩
    · refine ((hf1.and (ht2.or hf2)).or (ht1.and hf2)).iff_ext fun v r => ?_
      simp only [evBF, bind_eq_some_iff, map_eq_some_iff]; constructor
      · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩)
        · exact ⟨false, h1, true, h2, rfl⟩
        · exact ⟨false, h1, false, h2, rfl⟩
        · exact ⟨true, h1, false, h2, rfl⟩
      · rintro ⟨a, ha, c, hc, h⟩
        cases a <;> cases c <;> simp at h
        · exact Or.inl ⟨ha, Or.inr hc⟩
        · exact Or.inl ⟨ha, Or.inl hc⟩
        · exact Or.inr ⟨ha, hc⟩
  | bAll i t b ih =>
    intro im ilen h1 h2; simp only [BForm.maxNat] at h1; let ib := ilen + 1
    have hT := ld1_evTB t im ilen ib
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h1) h2 (by omega)
    rcases ih im ilen (le_trans (le_max_right _ _) h1) h2 with ⟨hbt, hbf⟩
    have hcb : ∀ (v : ℕ → ℕ) (r : ℕ → Baire) bound,
        evTB (update v ib bound) (takeP (r 0) (v ilen)) (decL (v im)) t =
        evTB v (takeP (r 0) (v ilen)) (decL (v im)) t := fun v r bound =>
      evalTermB_congr fun m hm => by simp [uNe (by omega : m ≠ ib)]
    have hcb2 : ∀ (v : ℕ → ℕ) (r : ℕ → Baire) bound k,
        evBF (update (update v ib bound) i k)
          (takeP (r 0) (v ilen)) (decL (v im)) b =
        evBF (update v i k)
          (takeP (r 0) (v ilen)) (decL (v im)) b := fun v r bound k =>
      evalBForm_congr fun m hm => by
        by_cases hmi : m = i
        · subst hmi; simp
        · simp [uNe hmi, uNe (by omega : m ≠ ib)]
    constructor
    · have hall := LDelta1.allNat i ((ldelta1_lt_nat i ib).imp hbt)
      refine (LDelta1.exNat ib (hT.and hall)).iff_ext fun v r => ?_
      simp only [evBF, bind_eq_some_iff, evalBFormAll_eq_some_true,
        uNe (by omega : ilen ≠ ib), uNe (by omega : im ≠ ib),
        uNe (by omega : ilen ≠ i), uNe (by omega : im ≠ i),
        uNe (by omega : ib ≠ i), update_self, hcb, hcb2]
    · have hdef := LDelta1.allNat i ((ldelta1_lt_nat i ib).imp (hbt.or hbf))
      have hbad := LDelta1.exNat i ((ldelta1_lt_nat i ib).and hbf)
      refine (LDelta1.exNat ib (hT.and (hdef.and hbad))).iff_ext fun v r => ?_
      simp only [evBF, bind_eq_some_iff, evalBFormAll_eq_some_false,
        uNe (by omega : ilen ≠ ib), uNe (by omega : im ≠ ib),
        uNe (by omega : ilen ≠ i), uNe (by omega : im ≠ i),
        uNe (by omega : ib ≠ i), update_self, hcb, hcb2]
  | bEx i t b ih =>
    intro im ilen h1 h2; simp only [BForm.maxNat] at h1; let ib := ilen + 1
    have hT := ld1_evTB t im ilen ib
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h1) h2 (by omega)
    rcases ih im ilen (le_trans (le_max_right _ _) h1) h2 with ⟨hbt, hbf⟩
    have hcb : ∀ (v : ℕ → ℕ) (r : ℕ → Baire) bound,
        evTB (update v ib bound) (takeP (r 0) (v ilen)) (decL (v im)) t =
        evTB v (takeP (r 0) (v ilen)) (decL (v im)) t := fun v r bound =>
      evalTermB_congr fun m hm => by simp [uNe (by omega : m ≠ ib)]
    have hcb2 : ∀ (v : ℕ → ℕ) (r : ℕ → Baire) bound k,
        evBF (update (update v ib bound) i k)
          (takeP (r 0) (v ilen)) (decL (v im)) b =
        evBF (update v i k)
          (takeP (r 0) (v ilen)) (decL (v im)) b := fun v r bound k =>
      evalBForm_congr fun m hm => by
        by_cases hmi : m = i
        · subst hmi; simp
        · simp [uNe hmi, uNe (by omega : m ≠ ib)]
    constructor
    · have hdef := LDelta1.allNat i ((ldelta1_lt_nat i ib).imp (hbt.or hbf))
      have hgood := LDelta1.exNat i ((ldelta1_lt_nat i ib).and hbt)
      refine (LDelta1.exNat ib (hT.and (hdef.and hgood))).iff_ext fun v r => ?_
      simp only [evBF, bind_eq_some_iff, evalBFormEx_eq_some_true,
        uNe (by omega : ilen ≠ ib), uNe (by omega : im ≠ ib),
        uNe (by omega : ilen ≠ i), uNe (by omega : im ≠ i),
        uNe (by omega : ib ≠ i), update_self, hcb, hcb2]
    · have hall := LDelta1.allNat i ((ldelta1_lt_nat i ib).imp hbf)
      refine (LDelta1.exNat ib (hT.and hall)).iff_ext fun v r => ?_
      simp only [evBF, bind_eq_some_iff, evalBFormEx_eq_some_false,
        uNe (by omega : ilen ≠ ib), uNe (by omega : im ≠ ib),
        uNe (by omega : ilen ≠ i), uNe (by omega : im ≠ i),
        uNe (by omega : ib ≠ i), update_self, hcb, hcb2]

/-! #### NNF Skolemization of `isArith` into `BForm` and Kleene Normal Form -/
inductive ArithNNF : Type where
  | eq (t₁ t₂ : LTerm) : ArithNNF
  | neq (t₁ t₂ : LTerm) : ArithNNF
  | le (t₁ t₂ : LTerm) : ArithNNF
  | gt (t₁ t₂ : LTerm) : ArithNNF
  | and (a₁ a₂ : ArithNNF) : ArithNNF
  | or (a₁ a₂ : ArithNNF) : ArithNNF
  | allNat (i : ℕ) (a : ArithNNF) : ArithNNF
  | exNat (i : ℕ) (a : ArithNNF) : ArithNNF
def NNFSat (v : ℕ → ℕ) (r : ℕ → Baire) : ArithNNF → Prop
  | .eq t₁ t₂ => LEval v r t₁ = LEval v r t₂
  | .neq t₁ t₂ => LEval v r t₁ ≠ LEval v r t₂
  | .le t₁ t₂ => LEval v r t₁ ≤ LEval v r t₂
  | .gt t₁ t₂ => LEval v r t₂ < LEval v r t₁
  | .and a₁ a₂ => NNFSat v r a₁ ∧ NNFSat v r a₂
  | .or a₁ a₂ => NNFSat v r a₁ ∨ NNFSat v r a₂
  | .allNat i a => ∀ n, NNFSat (update v i n) r a
  | .exNat i a => ∃ n, NNFSat (update v i n) r a
def ArithNNF.neg : ArithNNF → ArithNNF
  | .eq t₁ t₂ => .neq t₁ t₂
  | .neq t₁ t₂ => .eq t₁ t₂
  | .le t₁ t₂ => .gt t₁ t₂
  | .gt t₁ t₂ => .le t₁ t₂
  | .and a₁ a₂ => .or a₁.neg a₂.neg
  | .or a₁ a₂ => .and a₁.neg a₂.neg
  | .allNat i a => .exNat i a.neg
  | .exNat i a => .allNat i a.neg
lemma nnfSat_neg (a : ArithNNF) : ∀ v r, NNFSat v r a.neg ↔ ¬ NNFSat v r a := by
  induction a with
  | eq _ _ => intro v r; rfl
  | neq _ _ => intro v r; simp [ArithNNF.neg, NNFSat]
  | le _ _ => intro v r; simp [ArithNNF.neg, NNFSat]
  | gt _ _ => intro v r; simp [ArithNNF.neg, NNFSat]
  | and _ _ ih₁ ih₂ => intro v r; simp [ArithNNF.neg, NNFSat, ih₁, ih₂]; tauto
  | or _ _ ih₁ ih₂ => intro v r; simp [ArithNNF.neg, NNFSat, ih₁, ih₂]
  | allNat _ _ ih => intro v r; simp [ArithNNF.neg, NNFSat, ih]
  | exNat _ _ ih => intro v r; simp [ArithNNF.neg, NNFSat, ih]
def LForm.toNNF : LForm → ArithNNF
  | .eq t₁ t₂ => .eq t₁ t₂
  | .le t₁ t₂ => .le t₁ t₂
  | .not φ => φ.toNNF.neg
  | .and φ ψ => .and φ.toNNF ψ.toNNF
  | .allNat i φ => .allNat i φ.toNNF
  | .exNat i φ => .exNat i φ.toNNF
  | .allReal _ _ | .exReal _ _ => .eq (.const 0) (.const 0)
lemma nnfSat_toNNF {φ : LForm} (hφ : φ.isArith) :
    ∀ v r, NNFSat v r φ.toNNF ↔ LSat v r φ := by
  induction φ with
  | eq _ _ | le _ _ => intro v r; rfl
  | not _ ih => intro v r; simp [LForm.toNNF, nnfSat_neg, ih hφ, LSat]
  | and _ _ ih₁ ih₂ => intro v r; exact and_congr (ih₁ hφ.1 v r) (ih₂ hφ.2 v r)
  | allNat _ _ ih => intro v r; exact forall_congr' fun n => ih hφ _ r
  | exNat _ _ ih => intro v r; exact exists_congr fun n => ih hφ _ r
  | allReal _ _ | exReal _ _ => exact hφ.elim
def LTerm.keepOnly (j₁ : ℕ) : LTerm → LTerm
  | .const c => .const c
  | .nvar i => .nvar i
  | .add t₁ t₂ => .add (t₁.keepOnly j₁) (t₂.keepOnly j₁)
  | .mul t₁ t₂ => .mul (t₁.keepOnly j₁) (t₂.keepOnly j₁)
  | .app j t =>
    let t' := t.keepOnly j₁
    if j = 0 then .app 0 t' else if j = j₁ then .app 1 t' else .const 0
def ArithNNF.keepOnly (j₁ : ℕ) : ArithNNF → ArithNNF
  | .eq t₁ t₂ => .eq (t₁.keepOnly j₁) (t₂.keepOnly j₁)
  | .neq t₁ t₂ => .neq (t₁.keepOnly j₁) (t₂.keepOnly j₁)
  | .le t₁ t₂ => .le (t₁.keepOnly j₁) (t₂.keepOnly j₁)
  | .gt t₁ t₂ => .gt (t₁.keepOnly j₁) (t₂.keepOnly j₁)
  | .and a₁ a₂ => .and (a₁.keepOnly j₁) (a₂.keepOnly j₁)
  | .or a₁ a₂ => .or (a₁.keepOnly j₁) (a₂.keepOnly j₁)
  | .allNat i a => .allNat i (a.keepOnly j₁)
  | .exNat i a => .exNat i (a.keepOnly j₁)
def ArithNNF.only01 : ArithNNF → Prop
  | .eq t₁ t₂ | .neq t₁ t₂ | .le t₁ t₂ | .gt t₁ t₂ => t₁.maxReal ≤ 2 ∧ t₂.maxReal ≤ 2
  | .and a₁ a₂ | .or a₁ a₂ => a₁.only01 ∧ a₂.only01
  | .allNat _ a | .exNat _ a => a.only01
lemma keepOnly_maxReal (t : LTerm) (j₁ : ℕ) : (t.keepOnly j₁).maxReal ≤ 2 := by
  induction t with
  | const _ | nvar _ => simp [LTerm.keepOnly, LTerm.maxReal]
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [LTerm.keepOnly, LTerm.maxReal]; omega
  | app j s ih =>
    simp only [LTerm.keepOnly]
    split_ifs <;> simp [LTerm.maxReal] <;> omega
lemma keepOnly_only01 (a : ArithNNF) (j₁ : ℕ) : (a.keepOnly j₁).only01 := by
  induction a with
  | eq t₁ t₂ | neq t₁ t₂ | le t₁ t₂ | gt t₁ t₂ =>
    exact ⟨keepOnly_maxReal t₁ j₁, keepOnly_maxReal t₂ j₁⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | allNat _ _ ih | exNat _ _ ih => exact ih
lemma leval_keepOnly (t : LTerm) (j₁ : ℕ) (hj : j₁ ≠ 0) (v : ℕ → ℕ) (x y z : Baire) :
    LEval v (fun j => if j = 0 then x else if j = 1 then y else z) (t.keepOnly j₁) =
    LEval v (update (update (fun _ => fun _ => 0) 0 x) j₁ y) t := by
  induction t with
  | const _ | nvar _ => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [LTerm.keepOnly, LEval, ih₁, ih₂]
  | app j s ih =>
    simp only [LTerm.keepOnly]
    by_cases h0 : j = 0
    · subst h0; simp [LEval, uNe (Ne.symm hj), ih]
    · by_cases h1 : j = j₁
      · subst h1; simp [LEval, h0, ih]
      · simp [LEval, h0, h1]
lemma nnfSat_keepOnly (a : ArithNNF) (j₁ : ℕ) (hj : j₁ ≠ 0) (x y z : Baire) :
    ∀ v, NNFSat v (fun j => if j = 0 then x else if j = 1 then y else z) (a.keepOnly j₁) ↔
      NNFSat v (update (update (fun _ => fun _ => 0) 0 x) j₁ y) a := by
  induction a with
  | eq _ _ | neq _ _ | le _ _ | gt _ _ =>
    intro v; simp [ArithNNF.keepOnly, NNFSat, leval_keepOnly _ j₁ hj v x y z]
  | and _ _ ih₁ ih₂ => intro v; exact and_congr (ih₁ v) (ih₂ v)
  | or _ _ ih₁ ih₂ => intro v; exact or_congr (ih₁ v) (ih₂ v)
  | allNat _ _ ih => intro v; exact forall_congr' fun n => ih _
  | exNat _ _ ih => intro v; exact exists_congr fun n => ih _
def triE (x y z : Baire) : ℕ → Baire :=
  fun j => if j = 0 then x else if j = 1 then y else if j = 2 then z else fun _ => 0
def BForm.maxReal : BForm → ℕ
  | .eq t₁ t₂ | .le t₁ t₂ => max t₁.maxReal t₂.maxReal
  | .not b => b.maxReal
  | .and b₁ b₂ => max b₁.maxReal b₂.maxReal
  | .bAll _ t b | .bEx _ t b => max t.maxReal b.maxReal
lemma bform_substNat_maxReal (bf : BForm) (k : ℕ) (s : LTerm)
    (hbf : bf.maxReal ≤ 3) (hs : s.maxReal ≤ 3) : (bf.substNat k s).maxReal ≤ 3 := by
  have hts : ∀ t : LTerm, t.maxReal ≤ 3 → (t.substNat k s).maxReal ≤ 3 := by
    intro t ht; induction t with
    | const _ => simp [LTerm.substNat, LTerm.maxReal]
    | nvar _ => simp only [LTerm.substNat]; split_ifs <;> [exact hs; simp [LTerm.maxReal]]
    | add _ _ i1 i2 | mul _ _ i1 i2 =>
      simp only [LTerm.maxReal] at ht; simp [LTerm.substNat, LTerm.maxReal]
      exact ⟨i1 (le_trans (le_max_left _ _) ht), i2 (le_trans (le_max_right _ _) ht)⟩
    | app m u ihu =>
      simp only [LTerm.maxReal] at ht; simp [LTerm.substNat, LTerm.maxReal]
      exact ⟨le_trans (le_max_left _ _) ht, ihu (le_trans (le_max_right _ _) ht)⟩
  induction bf with
  | eq t₁ t₂ | le t₁ t₂ =>
    simp only [BForm.maxReal] at hbf; simp [BForm.substNat, BForm.maxReal]
    exact ⟨hts t₁ (le_trans (le_max_left _ _) hbf), hts t₂ (le_trans (le_max_right _ _) hbf)⟩
  | not _ ihb => exact ihb hbf
  | and _ _ i1 i2 =>
    simp only [BForm.maxReal] at hbf; simp [BForm.substNat, BForm.maxReal]
    exact ⟨i1 (le_trans (le_max_left _ _) hbf), i2 (le_trans (le_max_right _ _) hbf)⟩
  | bAll m t _ ihb | bEx m t _ ihb =>
    simp only [BForm.maxReal] at hbf; simp only [BForm.substNat]
    split_ifs
    · simp [BForm.maxReal]
      exact ⟨hts t (le_trans (le_max_left _ _) hbf), le_trans (le_max_right _ _) hbf⟩
    · simp [BForm.maxReal]
      exact ⟨hts t (le_trans (le_max_left _ _) hbf), ihb (le_trans (le_max_right _ _) hbf)⟩
lemma nnf_skolem (a : ArithNNF) (ha : a.only01) :
    ∃ (b : BForm) (in_ : ℕ), b.maxReal ≤ 3 ∧
      (∀ v x y, NNFSat v (triE x y (fun _ => 0)) a ↔
        ∀ z : Baire, ∃ n : ℕ, BSat (update v in_ n) (triE x y z) b) := by
  have htriple_upd2 : ∀ x y z w, update (triE x y z) 2 w = triE x y w := by
    intro x y z w; funext j; by_cases h2 : j = 2
    · subst h2; simp [triE]
    · simp [triE, h2]
  have htr01 : ∀ x y z₁ z₂ j, j < 2 → triE x y z₁ j = triE x y z₂ j := by
    intro x y z₁ z₂ j hj; dsimp [triE]
    split_ifs with h0 h1 h2 <;> [rfl; rfl; omega; omega]
  have htriple_only01 : ∀ (a' : ArithNNF), a'.only01 → ∀ v x y z₁ z₂,
      NNFSat v (triE x y z₁) a' ↔ NNFSat v (triE x y z₂) a' := by
    intro a' ha'
    induction a' with
    | eq t₁ t₂ | neq t₁ t₂ | le t₁ t₂ | gt t₁ t₂ =>
      intro v x y z₁ z₂
      have h1 := leval_congr (t := t₁) (v₁ := v) (v₂ := v)
        (r₁ := triE x y z₁) (r₂ := triE x y z₂) (fun _ _ => rfl)
        (fun j hj => htr01 x y z₁ z₂ j (lt_of_lt_of_le hj ha'.1))
      have h2 := leval_congr (t := t₂) (v₁ := v) (v₂ := v)
        (r₁ := triE x y z₁) (r₂ := triE x y z₂) (fun _ _ => rfl)
        (fun j hj => htr01 x y z₁ z₂ j (lt_of_lt_of_le hj ha'.2))
      simp [NNFSat, h1, h2]
    | and _ _ ih₁ ih₂ =>
      intro v x y z₁ z₂; exact and_congr (ih₁ ha'.1 v x y z₁ z₂) (ih₂ ha'.2 v x y z₁ z₂)
    | or _ _ ih₁ ih₂ =>
      intro v x y z₁ z₂; exact or_congr (ih₁ ha'.1 v x y z₁ z₂) (ih₂ ha'.2 v x y z₁ z₂)
    | allNat _ _ ih => intro v x y z₁ z₂; exact forall_congr' fun n => ih ha' _ x y z₁ z₂
    | exNat _ _ ih => intro v x y z₁ z₂; exact exists_congr fun n => ih ha' _ x y z₁ z₂
  have hmap_maxReal : ∀ (b : BForm) (j j' : ℕ) (f : LTerm → LTerm),
      b.maxReal ≤ 3 → j' < 3 → (∀ s, (f s).maxReal ≤ max s.maxReal 0) →
      (b.mapApp j j' f).maxReal ≤ 3 := by
    intro b j j' f hb hj' hf
    have ht : ∀ t : LTerm, t.maxReal ≤ 3 → (t.mapApp j j' f).maxReal ≤ 3 := by
      intro t ht
      induction t with
      | const _ | nvar _ => simp [LTerm.mapApp, LTerm.maxReal]
      | add _ _ i1 i2 | mul _ _ i1 i2 =>
        simp only [LTerm.maxReal] at ht; simp [LTerm.mapApp, LTerm.maxReal]
        exact ⟨i1 (le_trans (le_max_left _ _) ht), i2 (le_trans (le_max_right _ _) ht)⟩
      | app k s ih =>
        simp only [LTerm.maxReal] at ht; simp only [LTerm.mapApp]
        split_ifs
        · simp only [LTerm.maxReal]; have := hf (s.mapApp j j' f)
          have := ih (le_trans (le_max_right _ _) ht); omega
        · simp only [LTerm.maxReal]; have := ih (le_trans (le_max_right _ _) ht); omega
    induction b with
    | eq t₁ t₂ | le t₁ t₂ =>
      simp only [BForm.maxReal] at hb; simp only [BForm.mapApp, BForm.maxReal]
      exact max_le (ht t₁ (le_trans (le_max_left _ _) hb)) (ht t₂ (le_trans (le_max_right _ _) hb))
    | not _ ih => exact ih hb
    | and _ _ ih₁ ih₂ =>
      simp only [BForm.maxReal] at hb; simp only [BForm.mapApp, BForm.maxReal]
      exact max_le (ih₁ (le_trans (le_max_left _ _) hb)) (ih₂ (le_trans (le_max_right _ _) hb))
    | bAll _ t _ ih | bEx _ t _ ih =>
      simp only [BForm.maxReal] at hb; simp only [BForm.mapApp, BForm.maxReal]
      exact max_le (ht t (le_trans (le_max_left _ _) hb)) (ih (le_trans (le_max_right _ _) hb))
  induction a with
  | eq t₁ t₂ =>
    let N := max t₁.maxNat t₂.maxNat
    refine ⟨.eq t₁ t₂, N, by have := ha.1; have := ha.2; simp [BForm.maxReal]; omega,
      fun v x y => ?_⟩
    have hc : ∀ z n, BSat (update v N n) (triE x y z) (.eq t₁ t₂) ↔
        NNFSat v (triE x y (fun _ => 0)) (.eq t₁ t₂) := by
      intro z n
      have h1 := leval_congr (t := t₁) (v₁ := update v N n) (v₂ := v)
        (r₁ := triE x y z) (r₂ := triE x y (fun _ => 0))
        (fun i hi => uNe (by omega : i ≠ N) n v)
        (fun j hj => htr01 x y z (fun _ => 0) j (lt_of_lt_of_le hj ha.1))
      have h2 := leval_congr (t := t₂) (v₁ := update v N n) (v₂ := v)
        (r₁ := triE x y z) (r₂ := triE x y (fun _ => 0))
        (fun i hi => uNe (by omega : i ≠ N) n v)
        (fun j hj => htr01 x y z (fun _ => 0) j (lt_of_lt_of_le hj ha.2))
      simp [BSat, NNFSat, h1, h2]
    simp [hc]
  | neq t₁ t₂ =>
    let N := max t₁.maxNat t₂.maxNat
    refine ⟨.not (.eq t₁ t₂), N, by have := ha.1; have := ha.2; simp [BForm.maxReal]; omega,
      fun v x y => ?_⟩
    have hc : ∀ z n, BSat (update v N n) (triE x y z) (.not (.eq t₁ t₂)) ↔
        NNFSat v (triE x y (fun _ => 0)) (.neq t₁ t₂) := by
      intro z n
      have h1 := leval_congr (t := t₁) (v₁ := update v N n) (v₂ := v)
        (r₁ := triE x y z) (r₂ := triE x y (fun _ => 0))
        (fun i hi => uNe (by omega : i ≠ N) n v)
        (fun j hj => htr01 x y z (fun _ => 0) j (lt_of_lt_of_le hj ha.1))
      have h2 := leval_congr (t := t₂) (v₁ := update v N n) (v₂ := v)
        (r₁ := triE x y z) (r₂ := triE x y (fun _ => 0))
        (fun i hi => uNe (by omega : i ≠ N) n v)
        (fun j hj => htr01 x y z (fun _ => 0) j (lt_of_lt_of_le hj ha.2))
      simp [BSat, NNFSat, h1, h2]
    simp [hc]
  | le t₁ t₂ =>
    let N := max t₁.maxNat t₂.maxNat
    refine ⟨.le t₁ t₂, N, by have := ha.1; have := ha.2; simp [BForm.maxReal]; omega,
      fun v x y => ?_⟩
    have hc : ∀ z n, BSat (update v N n) (triE x y z) (.le t₁ t₂) ↔
        NNFSat v (triE x y (fun _ => 0)) (.le t₁ t₂) := by
      intro z n
      have h1 := leval_congr (t := t₁) (v₁ := update v N n) (v₂ := v)
        (r₁ := triE x y z) (r₂ := triE x y (fun _ => 0))
        (fun i hi => uNe (by omega : i ≠ N) n v)
        (fun j hj => htr01 x y z (fun _ => 0) j (lt_of_lt_of_le hj ha.1))
      have h2 := leval_congr (t := t₂) (v₁ := update v N n) (v₂ := v)
        (r₁ := triE x y z) (r₂ := triE x y (fun _ => 0))
        (fun i hi => uNe (by omega : i ≠ N) n v)
        (fun j hj => htr01 x y z (fun _ => 0) j (lt_of_lt_of_le hj ha.2))
      simp [BSat, NNFSat, h1, h2]
    simp [hc]
  | gt t₁ t₂ =>
    let N := max t₁.maxNat t₂.maxNat
    refine ⟨.not (.le t₁ t₂), N, by have := ha.1; have := ha.2; simp [BForm.maxReal]; omega,
      fun v x y => ?_⟩
    have hc : ∀ z n, BSat (update v N n) (triE x y z) (.not (.le t₁ t₂)) ↔
        NNFSat v (triE x y (fun _ => 0)) (.gt t₁ t₂) := by
      intro z n
      have h1 := leval_congr (t := t₁) (v₁ := update v N n) (v₂ := v)
        (r₁ := triE x y z) (r₂ := triE x y (fun _ => 0))
        (fun i hi => uNe (by omega : i ≠ N) n v)
        (fun j hj => htr01 x y z (fun _ => 0) j (lt_of_lt_of_le hj ha.1))
      have h2 := leval_congr (t := t₂) (v₁ := update v N n) (v₂ := v)
        (r₁ := triE x y z) (r₂ := triE x y (fun _ => 0))
        (fun i hi => uNe (by omega : i ≠ N) n v)
        (fun j hj => htr01 x y z (fun _ => 0) j (lt_of_lt_of_le hj ha.2))
      simp [BSat, NNFSat, h1, h2]
    simp [hc]
  | and a₁ a₂ ih₁ ih₂ =>
    rcases ih₁ ha.1 with ⟨b₁, n₁, hr₁, hs₁⟩; rcases ih₂ ha.2 with ⟨b₂, n₂, hr₂, hs₂⟩
    let N := max (max b₁.maxNat b₂.maxNat) (max n₁ n₂) + 1
    let b₁' := b₁.mapApp 2 2 (fun t => .add t t)
    let b₂' := b₂.mapApp 2 2 (fun t => .add (.add t t) (.const 1))
    let b := BForm.and (.bEx n₁ (.nvar N) b₁') (.bEx n₂ (.nvar N) b₂')
    have hmr1 : b₁'.maxReal ≤ 3 :=
      hmap_maxReal b₁ 2 2 _ hr₁ (by omega) (fun s => by simp [LTerm.maxReal])
    have hmr2 : b₂'.maxReal ≤ 3 :=
      hmap_maxReal b₂ 2 2 _ hr₂ (by omega) (fun s => by simp [LTerm.maxReal])
    refine ⟨b, N, by simp [b, BForm.maxReal, LTerm.maxReal]; omega, fun v x y => ?_⟩
    rw [NNFSat, hs₁ v x y, hs₂ v x y]
    have hev1 : ∀ z k m, BSat (update (update v N m) n₁ k) (triE x y z) b₁' ↔
        BSat (update v n₁ k) (triE x y (evenB z)) b₁ := by
      intro z k m; rw [bsat_mapApp 2 2 _ (fun t => 2 * t) (fun _ _ _ => by simp [LEval]; omega)]
      rw [show (fun t => triE x y z 2 (2 * t)) = evenB z from rfl, htriple_upd2]
      apply bsat_congr (fun i hi => ?_) (fun _ => rfl)
      by_cases h : i = n₁
      · subst h; simp
      · simp [uNe h, uNe (by omega : i ≠ N)]
    have hev2 : ∀ z k m, BSat (update (update v N m) n₂ k) (triE x y z) b₂' ↔
        BSat (update v n₂ k) (triE x y (oddB z)) b₂ := by
      intro z k m
      rw [bsat_mapApp 2 2 _ (fun t => 2 * t + 1) (fun _ _ _ => by simp [LEval]; omega)]
      rw [show (fun t => triE x y z 2 (2 * t + 1)) = oddB z from rfl, htriple_upd2]
      apply bsat_congr (fun i hi => ?_) (fun _ => rfl)
      by_cases h : i = n₂
      · subst h; simp
      · simp [uNe h, uNe (by omega : i ≠ N)]
    simp only [b, BSat, LEval, update_self, hev1, hev2]; constructor
    · rintro ⟨h1, h2⟩ z; rcases h1 (evenB z) with ⟨k₁, hk₁⟩; rcases h2 (oddB z) with ⟨k₂, hk₂⟩
      exact ⟨max k₁ k₂ + 1, ⟨k₁, by omega, hk₁⟩, ⟨k₂, by omega, hk₂⟩⟩
    · intro h; refine ⟨fun z₁ => ?_, fun z₂ => ?_⟩
      · rcases h (interleave z₁ (fun _ => 0)) with ⟨m, ⟨k₁, _, hk₁⟩, _⟩
        rw [evenB_interleave] at hk₁; exact ⟨k₁, hk₁⟩
      · rcases h (interleave (fun _ => 0) z₂) with ⟨m, _, ⟨k₂, _, hk₂⟩⟩
        rw [oddB_interleave] at hk₂; exact ⟨k₂, hk₂⟩
  | or a₁ a₂ ih₁ ih₂ =>
    rcases ih₁ ha.1 with ⟨b₁, n₁, hr₁, hs₁⟩; rcases ih₂ ha.2 with ⟨b₂, n₂, hr₂, hs₂⟩
    let N := max (max b₁.maxNat b₂.maxNat) (max n₁ n₂) + 1
    let b₁' := b₁.mapApp 2 2 (fun t => .add t t)
    let b₂' := b₂.mapApp 2 2 (fun t => .add (.add t t) (.const 1))
    let b := BForm.or (.bEx n₁ (.nvar N) b₁') (.bEx n₂ (.nvar N) b₂')
    have hmr1 : b₁'.maxReal ≤ 3 :=
      hmap_maxReal b₁ 2 2 _ hr₁ (by omega) (fun s => by simp [LTerm.maxReal])
    have hmr2 : b₂'.maxReal ≤ 3 :=
      hmap_maxReal b₂ 2 2 _ hr₂ (by omega) (fun s => by simp [LTerm.maxReal])
    refine ⟨b, N, by simp [b, BForm.or, BForm.maxReal, LTerm.maxReal]; omega, fun v x y => ?_⟩
    rw [NNFSat, hs₁ v x y, hs₂ v x y]
    have hev1 : ∀ z k m, BSat (update (update v N m) n₁ k) (triE x y z) b₁' ↔
        BSat (update v n₁ k) (triE x y (evenB z)) b₁ := by
      intro z k m; rw [bsat_mapApp 2 2 _ (fun t => 2 * t) (fun _ _ _ => by simp [LEval]; omega)]
      rw [show (fun t => triE x y z 2 (2 * t)) = evenB z from rfl, htriple_upd2]
      apply bsat_congr (fun i hi => ?_) (fun _ => rfl)
      by_cases h : i = n₁
      · subst h; simp
      · simp [uNe h, uNe (by omega : i ≠ N)]
    have hev2 : ∀ z k m, BSat (update (update v N m) n₂ k) (triE x y z) b₂' ↔
        BSat (update v n₂ k) (triE x y (oddB z)) b₂ := by
      intro z k m
      rw [bsat_mapApp 2 2 _ (fun t => 2 * t + 1) (fun _ _ _ => by simp [LEval]; omega)]
      rw [show (fun t => triE x y z 2 (2 * t + 1)) = oddB z from rfl, htriple_upd2]
      apply bsat_congr (fun i hi => ?_) (fun _ => rfl)
      by_cases h : i = n₂
      · subst h; simp
      · simp [uNe h, uNe (by omega : i ≠ N)]
    have hor : ∀ z m, BSat (update v N m) (triE x y z) b ↔
        (∃ k < m, BSat (update v n₁ k) (triE x y (evenB z)) b₁) ∨
        (∃ k < m, BSat (update v n₂ k) (triE x y (oddB z)) b₂) := by
      intro z m; simp only [b, BForm.or, BSat, LEval, update_self, hev1, hev2]
      rw [not_and_or, not_not, not_not]
    simp only [hor]; constructor
    · rintro (h1 | h2) z
      · rcases h1 (evenB z) with ⟨k₁, hk₁⟩; exact ⟨k₁ + 1, Or.inl ⟨k₁, by omega, hk₁⟩⟩
      · rcases h2 (oddB z) with ⟨k₂, hk₂⟩; exact ⟨k₂ + 1, Or.inr ⟨k₂, by omega, hk₂⟩⟩
    · intro h
      by_contra hnot
      rw [not_or, not_forall, not_forall] at hnot; rcases hnot with ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
      rcases h (interleave z₁ z₂) with ⟨m, ⟨k₁, _, hk₁⟩ | ⟨k₂, _, hk₂⟩⟩
      · rw [evenB_interleave] at hk₁; exact hz₁ ⟨k₁, hk₁⟩
      · rw [oddB_interleave] at hk₂; exact hz₂ ⟨k₂, hk₂⟩
  | allNat i a ih =>
    rcases ih ha with ⟨b₁, n₁, hr₁, hs₁⟩; let N := max (max i n₁) b₁.maxNat + 1
    let b₂ := (b₁.substNat n₁ (.nvar N)).mapApp 2 2 (fun t => .add t (.const 1))
    let b := b₂.substNat i (.app 2 (.const 0))
    have hmr : b.maxReal ≤ 3 :=
      bform_substNat_maxReal _ i _ (hmap_maxReal _ 2 2 _ (bform_substNat_maxReal b₁ n₁ (.nvar N) hr₁
        (by simp [LTerm.maxReal])) (by omega) (fun s => by simp [LTerm.maxReal]))
        (by simp [LTerm.maxReal])
    refine ⟨b, N, hmr, fun v x y => ?_⟩
    have hev : ∀ z m, BSat (update v N m) (triE x y z) b ↔
        BSat (update (update v i (z 0)) n₁ m) (triE x y (dropPrefix 1 z)) b₁ := by
      intro z m; rw [bsat_substNat_closed i (.app 2 (.const 0)) rfl]
      have hval : LEval (update v N m) (triE x y z) (.app 2 (.const 0)) = z 0 := by
        simp [LEval, triE]
      rw [hval]; rw [bsat_mapApp 2 2 _ (fun t => t + 1) (fun _ _ _ => rfl)]
      rw [show (fun t => triE x y z 2 (t + 1)) = dropPrefix 1 z from rfl, htriple_upd2]
      rw [bsat_substNat_var n₁ N (by omega)]; simp only [uNe (by omega : N ≠ i), update_self]
      apply bsat_congr (fun k hk => ?_) (fun _ => rfl)
      by_cases hkn : k = n₁
      · subst hkn; simp
      · by_cases hki : k = i
        · subst hki; simp [uNe hkn]
        · simp [uNe hkn, uNe hki, uNe (by omega : k ≠ N)]
    simp only [NNFSat, hev]; constructor
    · intro h z; exact (hs₁ (update v i (z 0)) x y).mp (h (z 0)) (dropPrefix 1 z)
    · intro h k; rw [hs₁ (update v i k) x y]; intro z; have := h (prepend [k] z)
      have hdp : dropPrefix 1 (prepend [k] z) = z := dropPrefix_prepend [k] z
      simpa [prepend, hdp] using this
  | exNat i a ih =>
    rcases ih ha with ⟨b₁, n₁, hr₁, hs₁⟩; let iFresh := max (max i n₁) b₁.maxNat + 1
    let N := iFresh + 1; let bMap := b₁.mapApp 2 2 (injPairTerm (.nvar iFresh))
    have hmr_map : bMap.maxReal ≤ 3 :=
      hmap_maxReal b₁ 2 2 _ hr₁ (by omega) (fun s => by simp [injPairTerm, LTerm.maxReal])
    let b₃ : BForm := if i = n₁ then bMap else bMap.substNat i (.nvar iFresh)
    let b' := BForm.bEx iFresh (.nvar N) (.bEx n₁ (.nvar N) b₃)
    have hmr' : b'.maxReal ≤ 3 := by
      simp only [b', BForm.maxReal, LTerm.maxReal]
      refine max_le (Nat.zero_le _) (max_le (Nat.zero_le _) ?_); dsimp [b₃]
      split_ifs
      · exact hmr_map
      · exact bform_substNat_maxReal bMap i (.nvar iFresh) hmr_map (by simp [LTerm.maxReal])
    refine ⟨b', N, hmr', fun v x y => ?_⟩
    have hev : ∀ z m k c,
        BSat (update (update (update v N m) iFresh k) n₁ c)
          (triE x y z) b₃ ↔
        BSat (update (update v i k) n₁ c)
          (triE x y (fun t => z (injPair k t))) b₁ := by
      intro z m k c; dsimp [b₃]
      by_cases hni : i = n₁
      · rw [if_pos hni]; subst hni; rw [bsat_mapApp_injPair 2 2 iFresh (by omega)]
        have hwi : update (update (update v N m) iFresh k) i c iFresh = k := by
          simp [uNe (by omega : iFresh ≠ i)]
        rw [hwi]
        rw [show (fun t => triE x y z 2 (injPair k t)) = (fun t => z (injPair k t)) from rfl,
            htriple_upd2]
        apply bsat_congr (fun p hp => ?_) (fun _ => rfl)
        by_cases hpi : p = i
        · subst hpi; simp
        · simp [uNe hpi, uNe (by omega : p ≠ iFresh), uNe (by omega : p ≠ N)]
      · rw [if_neg hni]
        have hnb_map : ∀ (bf : BForm), bf.maxNat ≤ iFresh →
            ∀ w r,
              BSat w r ((bf.mapApp 2 2 (injPairTerm (.nvar iFresh))).substNat i (.nvar iFresh)) ↔
              BSat (update w i (w iFresh)) r (bf.mapApp 2 2 (injPairTerm (.nvar iFresh))) := by
          intro bf hbf
          induction bf with
          | eq _ _ | le _ _ =>
            intro w r; simp [BForm.mapApp, BForm.substNat, BSat, leval_substNat]
          | not _ ihb => intro w r; exact not_congr (ihb hbf w r)
          | and _ _ i1 i2 =>
            intro w r; simp [BForm.maxNat] at hbf; exact and_congr (i1 hbf.1 w r) (i2 hbf.2 w r)
          | bAll p t _ ihb =>
            intro w r; simp only [BForm.maxNat] at hbf; simp only [BForm.mapApp, BForm.substNat]
            split_ifs with hp
            · subst hp; simp only [BSat, leval_substNat]
              exact forall_congr' fun q => imp_congr Iff.rfl (by simp [update_idem])
            · simp only [BSat, leval_substNat]; refine forall_congr' fun q => imp_congr Iff.rfl ?_
              rw [ihb (by omega) (update w p q) r, uNe (by omega : iFresh ≠ p), update_comm hp]
          | bEx p t _ ihb =>
            intro w r; simp only [BForm.maxNat] at hbf; simp only [BForm.mapApp, BForm.substNat]
            split_ifs with hp
            · subst hp; simp only [BSat, leval_substNat]
              exact exists_congr fun q => and_congr Iff.rfl (by simp [update_idem])
            · simp only [BSat, leval_substNat]; refine exists_congr fun q => and_congr Iff.rfl ?_
              rw [ihb (by omega) (update w p q) r, uNe (by omega : iFresh ≠ p), update_comm hp]
        rw [hnb_map b₁ (by omega)]; rw [bsat_mapApp_injPair 2 2 iFresh (by omega)]
        have hwi : update (update (update v N m) iFresh k) n₁ c iFresh = k := by
          simp [uNe (by omega : iFresh ≠ n₁)]
        rw [uNe (by omega : iFresh ≠ i), hwi]
        rw [show (fun t => triE x y z 2 (injPair k t)) = (fun t => z (injPair k t)) from rfl,
            htriple_upd2]
        apply bsat_congr (fun p hp => ?_) (fun _ => rfl)
        by_cases hpi : p = i
        · subst hpi; simp [uNe hni]
        · by_cases hpn : p = n₁
          · subst hpn; simp [uNe hpi]
          · simp [uNe hpi, uNe hpn, uNe (by omega : p ≠ iFresh), uNe (by omega : p ≠ N)]
    simp only [NNFSat, b', BSat, LEval, update_self, uNe (by omega : N ≠ iFresh), hev]
    constructor
    · rintro ⟨k, hk⟩ z
      rcases (hs₁ (update v i k) x y).mp hk (fun t => z (injPair k t)) with ⟨c, hc⟩
      exact ⟨max k c + 1, k, by omega, c, by omega, hc⟩
    · intro h
      by_contra hno
      rw [not_exists] at hno
      have hch : ∀ k, ∃ z_k : Baire, ∀ c,
          ¬ BSat (update (update v i k) n₁ c) (triE x y z_k) b₁ := by
        intro k; have hnk := hno k
        rw [hs₁ (update v i k) x y, not_forall] at hnk; rcases hnk with ⟨z_k, hz_k⟩
        rw [not_exists] at hz_k; exact ⟨z_k, hz_k⟩
      choose Z hZ using hch
      let z : Baire := fun q =>
        if hex : ∃ p : ℕ × ℕ, injPair p.1 p.2 = q then
          Z (Classical.choose hex).1 (Classical.choose hex).2
        else 0
      rcases h z with ⟨m, k, _, c, _, hkc⟩
      have hzeq : (fun t => z (injPair k t)) = Z k := by
        funext t
        have hex : ∃ p : ℕ × ℕ, injPair p.1 p.2 = injPair k t := ⟨(k, t), rfl⟩
        simp only [z, dif_pos hex]; have hinj := injPair_inj (Classical.choose_spec hex)
        rw [hinj.1, hinj.2]
      rw [hzeq] at hkc; exact hZ k c hkc
lemma upi1_kleene_tree {P : Baire → Prop} (hP : UPi 1 P) :
    ∃ T : Baire → Set (List ℕ),
      (∀ x, IsTree (T x)) ∧
      (∀ x, P x ↔ ¬ ∃ w : Baire, ∀ k, takeP w k ∈ T x) ∧
      (∀ x₁ x₂ s, (∀ i < s.length, x₁ i = x₂ i) → (s ∈ T x₁ ↔ s ∈ T x₂)) ∧
      LDelta1 (fun v r => decL (v 0) ∈ T (r 0)) := by
  rcases hP with ⟨φ, hφ, hsat⟩
  cases φ with
  | allReal j ψ =>
    by_cases hj : j = 0
    · subst hj
      have hconst : ∀ x, P x ↔ P (fun _ => 0) := fun x => by
        have h1 := hsat (fun _ => 0) (fun _ => x)
        have h2 := hsat (fun _ => 0) (fun _ => fun _ => 0)
        have h1' := hsat (fun _ => 0) (update (fun _ => fun _ => 0) 0 x)
        have h2' := hsat (fun _ => 0) (fun _ => fun _ => 0)
        simp only [update_self, LSat, update_idem] at h1' h2'; exact h1'.trans h2'.symm
      by_cases h0 : P (fun _ => 0)
      · refine ⟨fun _ => ∅, fun _ _ _ _ h => h.elim, fun x => ?_,
          fun _ _ _ _ => Iff.rfl,
          LDelta1.of_arith ⟨LForm.falseF, trivial, fun _ _ => by simp [LForm.falseF, LForm.trueF,
            LSat]⟩⟩
        simp [(hconst x).mpr h0]
      · refine ⟨fun _ => Set.univ, fun _ _ _ _ _ => trivial, fun x => ?_,
          fun _ _ _ _ => Iff.rfl,
          LDelta1.of_arith ⟨LForm.trueF, trivial, fun _ _ => by simp [LForm.trueF, LSat]⟩⟩
        simp [(hconst x).not.mpr h0]
    ·
      let a := ψ.toNNF.keepOnly j; have ha : a.only01 := keepOnly_only01 _ j
      rcases nnf_skolem a ha with ⟨b₀, in_, hmr₀, hsk⟩
      let b1 := (b₀.mapApp 1 1 (fun t => .add t t)).mapApp 2 1 (fun t => .add (.add t t) (.const 1))
      let clearFree : ℕ → BForm → BForm := fun M bf =>
        Nat.rec bf (fun k prev => if k = in_ then prev else prev.substNat k (.const 0)) M
      have hclear : ∀ M bf v r, BSat v r (clearFree M bf) ↔
          BSat (fun i => if i < M ∧ i ≠ in_ then 0 else v i) r bf := by
        intro M bf
        induction M with
        | zero =>
          intro v r; simp [clearFree]
        | succ M ih =>
          intro v r; dsimp [clearFree]
          split_ifs with hM
          · subst hM; rw [ih v r]; apply bsat_congr (fun i _ => ?_) (fun _ => rfl)
            split_ifs <;> omega
          · rw [bsat_substNat_closed M (.const 0) rfl, ih _ r]
            apply bsat_congr (fun i _ => ?_) (fun _ => rfl)
            by_cases hi : i = M
            · subst hi; simp [hM, LEval]
            · simp only [uNe hi]
              split_ifs <;> omega
      let b := clearFree b1.maxNat b1
      have hb_sat : ∀ x w n,
          BSat (fun _ => n) (pairEnv x w) b ↔
          BSat (update (fun _ => 0) in_ n) (triE x (evenB w) (oddB w)) b₀ := by
        intro x w n; rw [hclear]
        have h1 : BSat (fun i => if i < b1.maxNat ∧ i ≠ in_ then 0 else n) (pairEnv x w) b1 ↔
            BSat (update (fun _ => 0) in_ n) (pairEnv x w) b1 := by
          apply bsat_congr (fun i hi => ?_) (fun _ => rfl)
          by_cases h : i = in_
          · subst h; simp
          · simp [hi, h]
        rw [h1]; dsimp [b1]
        rw [bsat_mapApp 2 1 _ (fun t => 2 * t + 1) (fun _ _ _ => by simp [LEval]; omega)]
        rw [bsat_mapApp 1 1 _ (fun t => 2 * t) (fun _ _ _ => by simp [LEval]; omega)]
        have hmr_eq : ∀ (bf : BForm), bf.maxReal ≤ 3 → ∀ v r₁ r₂,
            (∀ m < 3, r₁ m = r₂ m) → (BSat v r₁ bf ↔ BSat v r₂ bf) := by
          intro bf hbf
          induction bf with
          | eq t₁ t₂ | le t₁ t₂ =>
            intro v r₁ r₂ hr; simp only [BForm.maxReal] at hbf
            rw [BSat, BSat,
              leval_congr (fun _ _ => rfl) (fun m hm =>
                hr m (lt_of_lt_of_le hm (le_trans (le_max_left _ _) hbf))),
              leval_congr (fun _ _ => rfl) (fun m hm =>
                hr m (lt_of_lt_of_le hm (le_trans (le_max_right _ _) hbf)))]
          | not _ ihb => intro v r₁ r₂ hr; exact not_congr (ihb hbf v r₁ r₂ hr)
          | and _ _ i1 i2 =>
            intro v r₁ r₂ hr; simp only [BForm.maxReal] at hbf
            exact and_congr (i1 (le_trans (le_max_left _ _) hbf) v r₁ r₂ hr)
              (i2 (le_trans (le_max_right _ _) hbf) v r₁ r₂ hr)
          | bAll _ t _ ihb =>
            intro v r₁ r₂ hr; simp only [BForm.maxReal] at hbf; simp only [BSat]
            rw [leval_congr (fun _ _ => rfl) (fun m hm =>
              hr m (lt_of_lt_of_le hm (le_trans (le_max_left _ _) hbf)))]
            exact forall_congr' fun k =>
              imp_congr Iff.rfl (ihb (le_trans (le_max_right _ _) hbf) _ r₁ r₂ hr)
          | bEx _ t _ ihb =>
            intro v r₁ r₂ hr; simp only [BForm.maxReal] at hbf; simp only [BSat]
            rw [leval_congr (fun _ _ => rfl) (fun m hm =>
              hr m (lt_of_lt_of_le hm (le_trans (le_max_left _ _) hbf)))]
            exact exists_congr fun k =>
              and_congr Iff.rfl (ihb (le_trans (le_max_right _ _) hbf) _ r₁ r₂ hr)
        apply hmr_eq b₀ hmr₀; intro m hm; have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hm012 with rfl | rfl | rfl
        · simp [pairEnv, triE]
        · funext t; simp [pairEnv, triE, evenB]
        · funext t; simp [pairEnv, triE, oddB]
      have hP_iff : ∀ x, P x ↔ ∀ w : Baire, ∃ n : ℕ, BSat (fun _ => n) (pairEnv x w) b := by
        intro x; have hs0 := hsat (fun _ => 0) (update (fun _ => fun _ => 0) 0 x)
        simp only [update_self, LSat] at hs0; rw [hs0]; constructor
        · intro hall w; have h1 := (nnfSat_toNNF hφ _ _).mpr (hall (evenB w))
          have h2 := (nnfSat_keepOnly ψ.toNNF j hj x (evenB w) (fun _ => 0) (fun _ => 0)).mpr h1
          have h3 : NNFSat (fun _ => 0) (triE x (evenB w) (fun _ => 0)) a := by
            convert h2 using 2
            funext m; dsimp [triE]; split_ifs <;> rfl
          rcases (hsk (fun _ => 0) x (evenB w)).mp h3 (oddB w) with ⟨n, hn⟩
          exact ⟨n, (hb_sat x w n).mpr hn⟩
        · intro hall y; rw [← nnfSat_toNNF hφ]
          rw [← nnfSat_keepOnly ψ.toNNF j hj x y (fun _ => 0) (fun _ => 0)]
          have h3 : NNFSat (fun _ => 0) (triE x y (fun _ => 0)) a := by
            rw [hsk (fun _ => 0) x y]; intro z; rcases hall (interleave y z) with ⟨n, hn⟩
            rw [hb_sat, evenB_interleave, oddB_interleave] at hn; exact ⟨n, hn⟩
          convert h3 using 2
          funext m; dsimp [triE]; split_ifs <;> rfl
      let T : Baire → Set (List ℕ) := fun x =>
        {s : List ℕ | ∀ k ≤ s.length, ∀ n ≤ k,
          evBF (fun _ => n) (takeP x k) (s.take k) b ≠ some true}
      refine ⟨T, ?_, ?_, ?_, ?_⟩
      ·
        intro x s t hst ht k hk n hn
        have htk : t.take k = s.take k := by
          rcases hst with ⟨u, rfl⟩; exact List.take_append_of_le_length hk
        rw [← htk]; exact ht k (le_trans hk hst.length_le) n hn
      ·
        intro x; rw [hP_iff x]; constructor
        · rintro hall ⟨w, hw⟩; rcases hall w with ⟨n, hn⟩
          rcases evBF_comp b (fun _ => n) x w with ⟨L, res, hres⟩
          have hrt : res = true := (evBF_snd hres).mpr hn; subst hrt; let k := max L n
          have htp_pref : ∀ (u : Baire) {p q}, p ≤ q → takeP u p <+: takeP u q := by
            intro u p q hpq; refine ⟨(takeP u q).drop p, ?_⟩; apply ext_getElem
            · simp; omega
            · intro i hi1 hi2
              by_cases h : i < p
              · have hp : i < (takeP u p).length := by rw [takePrefix_length]; exact h
                rw [getElem_append_left hp, takePrefix_getElem, takePrefix_getElem]
              · have hp : (takeP u p).length ≤ i := by rw [takePrefix_length]; omega
                rw [getElem_append_right hp, List.getElem_drop]
                congr 1; rw [takePrefix_length]; omega
          have hmono := evBF_mono (htp_pref x (le_max_left L n)) (htp_pref w (le_max_left L n)) hres
          have hbad := hw k k (by simp) n (le_max_right L n)
          rw [List.take_of_length_le (by simp)] at hbad; exact hbad hmono
        · intro hno w
          by_contra hnw
          rw [not_exists] at hnw; apply hno; refine ⟨w, fun m k hk n hn hev => ?_⟩
          have htake : (takeP w m).take k = takeP w k := by
            apply ext_getElem
            · simp at hk ⊢; omega
            · intro i hi1 hi2; rw [List.getElem_take, takePrefix_getElem, takePrefix_getElem]
          rw [htake] at hev; exact hnw n ((evBF_snd hev).mp rfl)
      ·
        intro x₁ x₂ s hagree
        have htp : ∀ k ≤ s.length, takeP x₁ k = takeP x₂ k := by
          intro k hk; apply ext_getElem
          · simp
          · intro i hi1 hi2; rw [takePrefix_getElem, takePrefix_getElem]
            exact hagree i (lt_of_lt_of_le (by simpa using hi1) hk)
        simp only [T, mem_ofPred_eq]
        exact forall_congr' fun k => imp_congr_right fun hk => by rw [htp k hk]
      ·
        let M := b.maxNat + 10
        have hb_only_in : ∀ v₁ v₂ xp zp, v₁ in_ = v₂ in_ →
            evBF v₁ xp zp b = evBF v₂ xp zp b := by
          have hno : ∀ (M : ℕ) (bf : BForm) v₁ v₂ xp zp,
              (∀ i < bf.maxNat, (i < M ∧ i ≠ in_) ∨ v₁ i = v₂ i) →
              evBF v₁ xp zp (clearFree M bf) = evBF v₂ xp zp (clearFree M bf) := by
            intro M bf
            induction M with
            | zero =>
              intro v₁ v₂ xp zp hv
              exact evalBForm_congr fun i hi => by
                rcases hv i hi with ⟨h0, _⟩ | heq
                · omega
                · exact heq
            | succ M ih =>
              intro v₁ v₂ xp zp hv; dsimp [clearFree]
              split_ifs with hM
              · subst hM
                exact ih v₁ v₂ xp zp fun i hi => by
                  rcases hv i hi with ⟨h1, h2⟩ | heq
                  · exact Or.inl ⟨by omega, h2⟩
                  · exact Or.inr heq
              ·
                have hsub : ∀ (g : BForm) (v : ℕ → ℕ),
                    evBF v xp zp (g.substNat M (.const 0)) =
                    evBF (update v M 0) xp zp g := by
                  intro g
                  have hts : ∀ (t : LTerm) (v : ℕ → ℕ),
                      evTB v xp zp (t.substNat M (.const 0)) =
                      evTB (update v M 0) xp zp t := by
                    intro t v; induction t with
                    | const _ => rfl
                    | nvar k =>
                      simp only [LTerm.substNat, evTB]
                      split_ifs with h
                      · subst h; simp [evTB]
                      · simp [evTB, uNe h]
                    | add _ _ i1 i2 | mul _ _ i1 i2 => simp [LTerm.substNat, evTB, i1, i2]
                    | app _ _ ih1 => simp [LTerm.substNat, evTB, ih1]
                  induction g with
                  | eq _ _ | le _ _ => intro v; simp [BForm.substNat, evBF, hts]
                  | not _ ihg => intro v; simp [BForm.substNat, evBF, ihg]
                  | and _ _ i1 i2 => intro v; simp [BForm.substNat, evBF, i1, i2]
                  | bAll p t g' ihg =>
                    intro v; simp only [BForm.substNat]
                    split_ifs with hp
                    · subst hp; simp only [evBF, hts]; congr 1; funext bound
                      have hf : (fun k => evBF (update v p k) xp zp g') =
                          (fun k => evBF (update (update v p 0) p k) xp zp g') := by
                        funext k; simp [update_idem]
                      rw [hf]
                    · simp only [evBF, hts]; congr 1; funext bound
                      have hf : (fun k => evBF (update v p k) xp zp (g'.substNat M (.const 0))) =
                          (fun k => evBF (update (update v M 0) p k) xp zp g') := by
                        funext k; rw [ihg, update_comm hp]
                      rw [hf]
                  | bEx p t g' ihg =>
                    intro v; simp only [BForm.substNat]
                    split_ifs with hp
                    · subst hp; simp only [evBF, hts]; congr 1; funext bound
                      have hf : (fun k => evBF (update v p k) xp zp g') =
                          (fun k => evBF (update (update v p 0) p k) xp zp g') := by
                        funext k; simp [update_idem]
                      rw [hf]
                    · simp only [evBF, hts]; congr 1; funext bound
                      have hf : (fun k => evBF (update v p k) xp zp (g'.substNat M (.const 0))) =
                          (fun k => evBF (update (update v M 0) p k) xp zp g') := by
                        funext k; rw [ihg, update_comm hp]
                      rw [hf]
                rw [hsub, hsub]; refine ih _ _ xp zp fun i hi => ?_
                by_cases hiM : i = M
                · subst hiM; right; simp
                · simp only [uNe hiM]
                  rcases hv i hi with ⟨h1, h2⟩ | heq
                  · exact Or.inl ⟨by omega, h2⟩
                  · exact Or.inr heq
          intro v₁ v₂ xp zp hEq; refine hno b1.maxNat b1 v₁ v₂ xp zp fun i hi => ?_
          by_cases h : i = in_
          · subst h; exact Or.inr hEq
          · exact Or.inl ⟨hi, h⟩
        let im' := max (max b.maxNat (in_ + 1)) 1 + 1; let ik := im' + 1
        let ilen := ik + 1; let ii := ilen + 1; let ia := ii + 1; let im0 := ia + 1
        have hEv := (ld1_evBF b im' ik (by omega) (by omega)).1
        have htake_d1 : LDelta1 (fun v _ =>
            (decL (v im')).length = v ik ∧
            ∀ i < v ik, ∃ a,
              (∃ h : i < (decL (v im')).length, (decL (v im'))[i] = a) ∧
              (∃ h : i < (decL (v im0)).length, (decL (v im0))[i] = a)) := by
          have hg := LDelta1.exNat ia ((ldelta1_listGet im' ii ia).and (ldelta1_listGet im0 ii ia))
          have hall := LDelta1.allNat ii ((ldelta1_lt_nat ii ik).imp hg)
          refine ((ldelta1_listLen im' ik).and hall).iff_ext fun v r => ?_
          simp [uNe (by omega : im' ≠ ii), uNe (by omega : ik ≠ ii), uNe (by omega : im0 ≠ ii),
                uNe (by omega : im' ≠ ia), uNe (by omega : ii ≠ ia), uNe (by omega : im0 ≠ ia)]
        have hinner := LDelta1.allNat im' (htake_d1.imp hEv.not)
        have hn_all := LDelta1.allNat in_ ((ldelta1_le_nat in_ ik).imp hinner)
        have hk_all := LDelta1.allNat ik ((ldelta1_le_nat ik ilen).imp hn_all)
        have hlen_ex := LDelta1.exNat ilen ((ldelta1_listLen im0 ilen).and hk_all)
        have hcopy := LDelta1.exNat im0 ((ldelta1_eq_nat im0 0).and hlen_ex)
        refine hcopy.iff_ext fun v r => ?_
        simp only [T, mem_ofPred_eq, uNe (by omega : 0 ≠ im0), uNe (by omega : im0 ≠ ilen),
          uNe (by omega : im0 ≠ ik), uNe (by omega : im0 ≠ in_), uNe (by omega : im0 ≠ im'),
          uNe (by omega : ilen ≠ ik), uNe (by omega : ik ≠ in_), uNe (by omega : ik ≠ im'),
          update_self]
        constructor
        · rintro ⟨m0, rfl, len, rfl, hk⟩ k hkl n hnk hev; let s := (decL (v 0)).take k
          have hs_eq : decL (encL s) = s := decL_encL s
          have htk : (decL (encL s)).length = k ∧
              ∀ i < k, ∃ a,
                (∃ h : i < (decL (encL s)).length, (decL (encL s))[i] = a) ∧
                (∃ h : i < (decL (v 0)).length, (decL (v 0))[i] = a) := by
            rw [hs_eq]; refine ⟨by simp [s, hkl], fun i hi => ?_⟩
            have hi' : i < (decL (v 0)).length := lt_of_lt_of_le hi hkl
            refine ⟨(decL (v 0))[i], ⟨by simp [s, hkl, hi], by simp [s]⟩, ⟨hi', rfl⟩⟩
          have hbad := hk k hkl n hnk (encL s) htk
          have hveq : evBF
              (update (update (update (update
                (update v im0 (v 0)) ilen (decL (v 0)).length) ik k) in_ n) im' (encL s))
              (takeP (r 0) k) (decL (encL s)) b =
              evBF (fun _ => n) (takeP (r 0) k) s b := by
            rw [hs_eq]; exact hb_only_in _ _ _ _ (by simp [uNe (by omega : in_ ≠ im')])
          rw [hveq] at hbad; exact hbad hev
        · intro h; refine ⟨v 0, rfl, (decL (v 0)).length, rfl, fun k hkl n hnk m' hm' hev => ?_⟩
          have hm'_eq : decL m' = (decL (v 0)).take k := by
            apply ext_getElem
            · simp [hm'.1, hkl]
            · intro i hi1 hi2; have hik : i < k := by rw [← hm'.1]; exact hi1
              rcases hm'.2 i hik with ⟨a, ⟨_, ha1⟩, ⟨_, ha2⟩⟩; rw [ha1, ← ha2, List.getElem_take]
          have hveq : evBF
              (update (update (update (update
                (update v im0 (v 0)) ilen (decL (v 0)).length) ik k) in_ n) im' m')
              (takeP (r 0) k) (decL m') b =
              evBF (fun _ => n) (takeP (r 0) k) ((decL (v 0)).take k) b := by
            rw [hm'_eq]; exact hb_only_in _ _ _ _ (by simp [uNe (by omega : in_ ≠ im')])
          rw [hveq] at hev; exact h k hkl n hnk hev
  | _ => exact hφ.elim

/-! #### General `Scale` structure and `upi1_hasScale` (Kleene--Brouwer Π¹₁ scale) -/
structure Scale (P : Baire → Prop) where
  le : ℕ → Baire → Baire → Prop
  total : ∀ m x y, P x → P y → le m x y ∨ le m y x
  trans : ∀ m x y z, P x → P y → P z → le m x y → le m y z → le m x z
  wf : ∀ m, WellFounded (fun a b : {z // P z} => le m a.1 b.1 ∧ ¬ le m b.1 a.1)
  limit : ∀ (xs : ℕ → Baire) (x : Baire),
    (∀ i, P (xs i)) →
    (∀ k, ∃ N, ∀ i ≥ N, xs i k = x k) →
    (∀ m, ∃ N, ∀ i ≥ N, ∀ j ≥ N, le m (xs i) (xs j)) →
    P x ∧ ∀ m N, (∀ i ≥ N, ∀ j ≥ N, le m (xs i) (xs j)) → le m x (xs N)
def HasPiScale (k : ℕ) (P : Baire → Prop) : Prop :=
  ∃ (S : Scale P) (R S_ : ℕ → Baire → Baire → Prop),
    RPi k R ∧ RSigma k S_ ∧
    ∀ m x y, P y → ((P x ∧ S.le m x y) ↔ R m x y) ∧ ((P x ∧ S.le m x y) ↔ S_ m x y)
def HasSigmaScale (k : ℕ) (P : Baire → Prop) : Prop :=
  ∃ (S : Scale P) (R S_ : ℕ → Baire → Baire → Prop),
    RSigma k R ∧ RPi k S_ ∧
    ∀ m x y, P y → ((P x ∧ S.le m x y) ↔ R m x y) ∧ ((P x ∧ S.le m x y) ↔ S_ m x y)
def LCode' (T : Set (List ℕ)) : ℕ → Set ℕ
  | 0 => {a : ℕ | a % 2 = 0 ∧ decL (a / 2) ∈ T}
  | m + 1 => LCode T (decL m)
lemma wf_LCode'_iff {T : Set (List ℕ)} (m : ℕ) :
    WellFounded (fun a b : {n // n ∈ LCode' T m} => ltLCode a.1 b.1) ↔
    WellFounded (fun u v : {w // w ∈ T} => kbLt u.1 v.1) := by
  cases m with
  | zero =>
    constructor
    · intro hwf
      let emb : {w // w ∈ T} → {n // n ∈ LCode' T 0} := fun u =>
        ⟨2 * encL u.1, ⟨by omega, by simp [decL_encL, u.2]⟩⟩
      exact Subrelation.wf (fun {u v} h => Or.inr ⟨by simp [emb], by simpa [emb,
        decL_encL] using h⟩)
        (InvImage.wf emb hwf)
    · intro hwf
      let proj : {n // n ∈ LCode' T 0} → {w // w ∈ T} := fun a => ⟨decL (a.1 / 2), a.2.2⟩
      exact Subrelation.wf (fun {a b} h => by
        rcases h with ⟨_, h1⟩ | ⟨_, hkb⟩
        · have := b.2.1; omega
        · exact hkb) (InvImage.wf proj hwf)
  | succ k => exact wf_ltLCode_iff (decL k)
lemma upi1_hasScale {P : Baire → Prop} (hP : UPi 1 P) : HasPiScale 1 P := by
  rcases upi1_kleene_tree hP with ⟨T, hTree, hP_tree, hLocal, hT_d1⟩
  have hP_wf : ∀ x, P x ↔ WellFounded (fun u v : {w // w ∈ T x} => kbLt u.1 v.1) :=
    fun x => (hP_tree x).trans (wf_kbLt_iff_no_branch (hTree x)).symm
  let ltOf (x : Baire) (m : ℕ) : {n // n ∈ LCode' (T x) m} → {n // n ∈ LCode' (T x) m} → Prop :=
    fun a b => ltLCode a.1 b.1
  have hLin : ∀ x m, StrictLinOrder (ltOf x m) := fun x m =>
    { irrefl := fun a => strictLinOrder_ltLCode.irrefl a.1
      trans := fun h1 h2 => strictLinOrder_ltLCode.trans h1 h2
      trichot := fun a b => by
        rcases strictLinOrder_ltLCode.trichot a.1 b.1 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr h) }
  have hWF : ∀ x m, P x → WellFounded (ltOf x m) := fun x m hx =>
    (wf_LCode'_iff m).mpr ((hP_wf x).mp hx)
  let leS (m : ℕ) (x y : Baire) : Prop := WOEmbed (ltOf x m) (ltOf y m)
  have htotal : ∀ m x y, P x → P y → leS m x y ∨ leS m y x := fun m x y hx hy => by
    rcases wo_embed_or_strict (hLin x m) (hWF x m hx) (hLin y m) (hWF y m hy) with he | hs
    · exact Or.inl he
    · rcases hs with ⟨_, f, _, hf⟩; exact Or.inr ⟨f, hf⟩
  have htrans : ∀ m x y z, P x → P y → P z → leS m x y → leS m y z → leS m x z :=
    fun _ _ _ _ _ _ _ ⟨f, hf⟩ ⟨g, hg⟩ => ⟨g ∘ f, fun a b h => hg _ _ (hf _ _ h)⟩
  have hwfS : ∀ m, WellFounded (fun a b : {z // P z} => leS m a.1 b.1 ∧ ¬ leS m b.1 a.1) := fun m =>
    wo_wf_family (fun a : {z // P z} => {n // n ∈ LCode' (T a.1) m})
      (fun a => ltOf a.1 m) (fun a => hLin a.1 m) (fun a => hWF a.1 m a.2)
  have hlimit : ∀ (xs : ℕ → Baire) (x : Baire),
      (∀ i, P (xs i)) →
      (∀ k, ∃ N, ∀ i ≥ N, xs i k = x k) →
      (∀ m, ∃ N, ∀ i ≥ N, ∀ j ≥ N, leS m (xs i) (xs j)) →
      P x ∧ ∀ m N, (∀ i ≥ N, ∀ j ≥ N, leS m (xs i) (xs j)) → leS m x (xs N) := by
    intro xs x hPxs hconv hstab
    have h0_iso : ∀ y z, P y → P z → leS 0 y z → leS 0 z y →
        ∃ e : {w // w ∈ T y} ≃ {w // w ∈ T z}, ∀ u v, kbLt u.1 v.1 ↔ kbLt (e u).1 (e v).1 := by
      intro y z hy hz h1 h2
      have he1 : WOEmbed (fun u v : {w // w ∈ T y} => kbLt u.1 v.1)
          (fun u v : {w // w ∈ T z} => kbLt u.1 v.1) := by
        rcases h1 with ⟨f, hf⟩
        refine ⟨fun u => ⟨decL ((f ⟨2 * encL u.1,
            ⟨by omega, by simp [decL_encL, u.2]⟩⟩).1 / 2), (f _).2.2⟩, fun u v huv => ?_⟩
        have hlt := hf ⟨2 * encL u.1, ⟨by omega, by simp [decL_encL, u.2]⟩⟩
          ⟨2 * encL v.1, ⟨by omega, by simp [decL_encL, v.2]⟩⟩
          (Or.inr ⟨by simp, by simpa [decL_encL] using huv⟩)
        rcases hlt with ⟨_, hodd⟩ | ⟨_, hkb⟩
        · have := (f ⟨2 * encL v.1, ⟨by omega, by simp [decL_encL, v.2]⟩⟩).2.1; omega
        · exact hkb
      have he2 : WOEmbed (fun u v : {w // w ∈ T z} => kbLt u.1 v.1)
          (fun u v : {w // w ∈ T y} => kbLt u.1 v.1) := by
        rcases h2 with ⟨f, hf⟩
        refine ⟨fun u => ⟨decL ((f ⟨2 * encL u.1,
            ⟨by omega, by simp [decL_encL, u.2]⟩⟩).1 / 2), (f _).2.2⟩, fun u v huv => ?_⟩
        have hlt := hf ⟨2 * encL u.1, ⟨by omega, by simp [decL_encL, u.2]⟩⟩
          ⟨2 * encL v.1, ⟨by omega, by simp [decL_encL, v.2]⟩⟩
          (Or.inr ⟨by simp, by simpa [decL_encL] using huv⟩)
        rcases hlt with ⟨_, hodd⟩ | ⟨_, hkb⟩
        · have := (f ⟨2 * encL v.1, ⟨by omega, by simp [decL_encL, v.2]⟩⟩).2.1; omega
        · exact hkb
      have hlinT : ∀ w, StrictLinOrder (fun u v : {u // u ∈ T w} => kbLt u.1 v.1) := fun w =>
        { irrefl := fun a => kbLt_irrefl a.1
          trans := fun a b => kbLt_trans a b
          trichot := fun a b => by
            rcases kbLt_trichot a.1 b.1 with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (Subtype.ext h))
            · exact Or.inr (Or.inr h) }
      exact wo_iso_of_embed_both (hlinT y) ((hP_wf y).mp hy) (hlinT z) ((hP_wf z).mp hz) he1 he2
    rcases hstab 0 with ⟨N₀, hN₀⟩
    have hiso : ∀ i ≥ N₀, ∃ e : {w // w ∈ T (xs i)} ≃ {w // w ∈ T (xs N₀)},
        ∀ u v, kbLt u.1 v.1 ↔ kbLt (e u).1 (e v).1 := fun i hi =>
      h0_iso (xs i) (xs N₀) (hPxs i) (hPxs N₀) (hN₀ i hi N₀ (le_refl _)) (hN₀ N₀ (le_refl _) i hi)
    have hagree : ∀ s : List ℕ, ∃ M, ∀ i ≥ M, ∀ k < s.length, xs i k = x k := by
      intro s
      have hfin : ∀ L : ℕ, ∃ M, ∀ i ≥ M, ∀ k < L, xs i k = x k := by
        intro L
        induction L with
        | zero => exact ⟨0, fun _ _ k hk => (Nat.not_lt_zero k hk).elim⟩
        | succ L ih =>
          rcases ih with ⟨M₁, h1⟩; rcases hconv L with ⟨M₂, h2⟩
          refine ⟨max M₁ M₂, fun i hi k hk => ?_⟩
          rcases lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact h1 i (le_trans (le_max_left _ _) hi) k hlt
          · exact h2 i (le_trans (le_max_right _ _) hi)
      exact hfin s.length
    have hM_ex : ∀ s : List ℕ, ∃ M, N₀ ≤ M ∧
        (∀ i ≥ M, ∀ k < s.length, xs i k = x k) ∧
        (∀ i ≥ M, ∀ j ≥ M, leS (encL s + 1) (xs i) (xs j)) := by
      intro s; rcases hagree s with ⟨M₁, h1⟩; rcases hstab (encL s + 1) with ⟨M₂, h2⟩
      exact ⟨max N₀ (max M₁ M₂), le_max_left _ _,
        fun i hi => h1 i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi),
        fun i hi j hj => h2 i (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi)
          j (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj)⟩
    choose Mseq hMN₀ hMagree hMstab using hM_ex
    let eOf (i : ℕ) (hi : N₀ ≤ i) : {w // w ∈ T (xs i)} ≃ {w // w ∈ T (xs N₀)} :=
      Classical.choose (hiso i hi)
    have heOf : ∀ i (hi : N₀ ≤ i) u v,
        kbLt u.1 v.1 ↔ kbLt (eOf i hi u).1 (eOf i hi v).1 :=
      fun i hi => Classical.choose_spec (hiso i hi)
    have hinv : ∀ (s : List ℕ) (hs : s ∈ T x) (i j : ℕ) (hi : Mseq s ≤ i) (hj : Mseq s ≤ j),
        eOf i (le_trans (hMN₀ s) hi) ⟨s, (hLocal (xs i) x s (hMagree s i hi)).mpr hs⟩ =
        eOf j (le_trans (hMN₀ s) hj) ⟨s, (hLocal (xs j) x s (hMagree s j hj)).mpr hs⟩ := by
      intro s hs i j hi hj; have hsi : s ∈ T (xs i) := (hLocal (xs i) x s (hMagree s i hi)).mpr hs
      have hsj : s ∈ T (xs j) := (hLocal (xs j) x s (hMagree s j hj)).mpr hs; let m := encL s + 1
      have hdec : decL (encL s) = s := decL_encL s; let ei := eOf i (le_trans (hMN₀ s) hi)
      let ej := eOf j (le_trans (hMN₀ s) hj); let bi := ei ⟨s, hsi⟩
      let bj := ej ⟨s, hsj⟩; change bi = bj
      have hemb_dir : ∀ (a c : {w // w ∈ T (xs N₀)})
          (i' j' : ℕ) (hi' : Mseq s ≤ i') (hj' : Mseq s ≤ j'),
          a = eOf i' (le_trans (hMN₀ s) hi') ⟨s, (hLocal (xs i') x s (hMagree s i' hi')).mpr hs⟩ →
          c = eOf j' (le_trans (hMN₀ s) hj') ⟨s, (hLocal (xs j') x s (hMagree s j' hj')).mpr hs⟩ →
          ¬ kbLt c.1 a.1 := by
        intro a c i' j' hi' hj' ha hc hca
        have hsi' : s ∈ T (xs i') := (hLocal (xs i') x s (hMagree s i' hi')).mpr hs
        have hsj' : s ∈ T (xs j') := (hLocal (xs j') x s (hMagree s j' hj')).mpr hs
        rcases wo_iso_of_embed_both (hLin (xs i') m) (hWF (xs i') m (hPxs i'))
          (hLin (xs j') m) (hWF (xs j') m (hPxs j'))
          (hMstab s i' hi' j' hj') (hMstab s j' hj' i' hi') with ⟨E', hE'⟩
        let ei' := eOf i' (le_trans (hMN₀ s) hi'); let ej' := eOf j' (le_trans (hMN₀ s) hj')
        let eij' := ei'.trans ej'.symm
        have heij'' : ∀ u v, kbLt u.1 v.1 ↔ kbLt (eij' u).1 (eij' v).1 := fun u v => by
          have h1 := heOf i' (le_trans (hMN₀ s) hi') u v
          have h2 := heOf j' (le_trans (hMN₀ s) hj') (ej'.symm (ei' u)) (ej'.symm (ei' v))
          have h2' : kbLt (ej'.symm (ei' u)).1 (ej'.symm (ei' v)).1 ↔ kbLt (ei' u).1 (ei' v).1 := by
            simpa [ej'] using h2
          exact h1.trans h2'.symm
        have hcan := lcode_iso_cancel (s := decL (encL s))
          ((hP_wf (xs i')).mp (hPxs i')) ((hP_wf (xs j')).mp (hPxs j'))
          eij' heij'' E' hE'
        have hdiv21 : ∀ n : ℕ, (2 * n + 1) / 2 = n := fun n => by omega
        let toOdd (v : {w // w ∈ T (xs N₀)}) (hv : kbLt v.1 a.1) : {n // n ∈ LCode' (T (xs i')) m}
          :=
          let u := ei'.symm v
          have hus : kbLt u.1 s := by
            have h1 := heOf i' (le_trans (hMN₀ s) hi') u ⟨s, hsi'⟩
            have h2 : kbLt (ei' u).1 (ei' ⟨s, hsi'⟩).1 := by rw [← ha]; simpa [u, ei'] using hv
            exact h1.mpr h2
          ⟨2 * encL u.1 + 1, by
            change 2 * encL u.1 + 1 ∈ LCode (T (xs i')) (decL (encL s)); rw [hdec]
            exact Or.inr ⟨by omega, hsi',
              by rw [hdiv21, decL_encL]; exact u.2,
              by rw [hdiv21, decL_encL]; exact hus⟩⟩
        have hE'_odd : ∀ (v : {w // w ∈ T (xs N₀)}) (hv : kbLt v.1 a.1),
            (E' (toOdd v hv)).1 % 2 = 1 := by
          intro v hv
          by_contra hne
          have hev : (E' (toOdd v hv)).1 % 2 = 0 := by omega
          have hw_mem : decL ((E' (toOdd v hv)).1 / 2) ∈ T (xs j') := by
            have hm : (E' (toOdd v hv)).1 ∈ LCode (T (xs j')) (decL (encL s)) :=
              (E' (toOdd v hv)).2
            rcases hm with ⟨_, h⟩ | ⟨h1, _⟩
            · exact h
            · omega
          let w : {w // w ∈ T (xs j')} := ⟨decL ((E' (toOdd v hv)).1 / 2), hw_mem⟩
          let u₀ := eij'.symm w
          have hc0 : (E' ⟨2 * encL u₀.1,
              Or.inl ⟨by omega, by simp [decL_encL, u₀.2]⟩⟩).1 =
              2 * encL (eij' u₀).1 := hcan u₀
          have hE_eq : (E' ⟨2 * encL u₀.1,
              Or.inl ⟨by omega, by simp [decL_encL, u₀.2]⟩⟩).1 =
              (E' (toOdd v hv)).1 := by
            have h1 : eij' u₀ = w := eij'.apply_symm_apply w; rw [hc0, h1]
            dsimp [w]; rw [encL_decL]; omega
          have harg := E'.injective (Subtype.ext hE_eq)
          have := congrArg (fun x : {n // n ∈ LCode' (T (xs i')) m} => x.1 % 2) harg
          simp [toOdd] at this
        let ψ : {v : {w // w ∈ T (xs N₀)} // kbLt v.1 a.1} →
                {v : {w // w ∈ T (xs N₀)} // kbLt v.1 a.1} := fun x =>
          let n := (E' (toOdd x.1 x.2)).1; have hn1 : n % 2 = 1 := hE'_odd x.1 x.2
          have hmem : n ∈ LCode (T (xs j')) s := by
            have hm : n ∈ LCode (T (xs j')) (decL (encL s)) := (E' (toOdd x.1 x.2)).2
            rwa [hdec] at hm
          have hw_mem : decL (n / 2) ∈ T (xs j') := by
            rcases hmem with ⟨h0, _⟩ | ⟨_, _, h, _⟩ <;> [omega; exact h]
          have hw_lt : kbLt (decL (n / 2)) s := by
            rcases hmem with ⟨h0, _⟩ | ⟨_, _, _, h⟩ <;> [omega; exact h]
          let v' := ej' ⟨decL (n / 2), hw_mem⟩
          have hv'_c : kbLt v'.1 c.1 := by
            rw [hc]; exact (heOf j' (le_trans (hMN₀ s) hj') _ ⟨s, hsj'⟩).mp hw_lt
          ⟨v', kbLt_trans hv'_c hca⟩
        have hψ_mono : ∀ x y : {v : {w // w ∈ T (xs N₀)} // kbLt v.1 a.1},
            kbLt x.1.1 y.1.1 → kbLt (ψ x).1.1 (ψ y).1.1 := by
          intro x y hxy
          have huxy : kbLt (ei'.symm x.1).1 (ei'.symm y.1).1 := by
            have h1 := heOf i' (le_trans (hMN₀ s) hi') (ei'.symm x.1) (ei'.symm y.1)
            have h2 : kbLt (ei' (ei'.symm x.1)).1 (ei' (ei'.symm y.1)).1 := by
              simpa [ei'] using hxy
            exact h1.mpr h2
          have htlt : ltLCode (toOdd x.1 x.2).1 (toOdd y.1 y.2).1 :=
            Or.inr ⟨by simp [toOdd], by
              dsimp [toOdd]; rw [hdiv21, hdiv21, decL_encL, decL_encL]
              exact huxy⟩
          have helt := (hE' _ _).mp htlt; have hox := hE'_odd x.1 x.2; have hoy := hE'_odd y.1 y.2
          have hkb : kbLt (decL ((E' (toOdd x.1 x.2)).1 / 2))
              (decL ((E' (toOdd y.1 y.2)).1 / 2)) := by
            rcases helt with ⟨h0, _⟩ | ⟨_, hkb⟩
            · omega
            · exact hkb
          exact (heOf j' (le_trans (hMN₀ s) hj') _ _).mp hkb
        have hwf_sub : WellFounded (fun x y : {v : {w // w ∈ T (xs N₀)} // kbLt v.1 a.1} =>
            kbLt x.1.1 y.1.1) :=
          InvImage.wf Subtype.val ((hP_wf (xs N₀)).mp (hPxs N₀))
        have hc_lt : kbLt (ψ ⟨c, hca⟩).1.1 c.1 := by
          dsimp [ψ]
          have hmem : (E' (toOdd c hca)).1 ∈ LCode (T (xs j')) s := by
            have hm : (E' (toOdd c hca)).1 ∈ LCode (T (xs j')) (decL (encL s)) :=
              (E' (toOdd c hca)).2
            rwa [hdec] at hm
          have hn1 : (E' (toOdd c hca)).1 % 2 = 1 := hE'_odd c hca
          have hw_mem : decL ((E' (toOdd c hca)).1 / 2) ∈ T (xs j') := by
            rcases hmem with ⟨h0, _⟩ | ⟨_, _, h, _⟩ <;> [omega; exact h]
          have hw_lt : kbLt (decL ((E' (toOdd c hca)).1 / 2)) s := by
            rcases hmem with ⟨h0, _⟩ | ⟨_, _, _, h⟩ <;> [omega; exact h]
          have h1 := (heOf j' (le_trans (hMN₀ s) hj') ⟨decL ((E' (toOdd c hca)).1 / 2), hw_mem⟩
            ⟨s, hsj'⟩).mp hw_lt
          rwa [← hc] at h1
        exact wo_self_le hwf_sub hψ_mono ⟨c, hca⟩ hc_lt
      rcases kbLt_trichot bi.1 bj.1 with hlt | heq | hgt
      · exact (hemb_dir bj bi j i hj hi rfl rfl hlt).elim
      · exact Subtype.ext heq
      · exact (hemb_dir bi bj i j hi hj rfl rfl hgt).elim
    let bMap : {w // w ∈ T x} → {w // w ∈ T (xs N₀)} := fun s =>
      eOf (Mseq s.1) (hMN₀ s.1) ⟨s.1, (hLocal _ x s.1 (hMagree s.1 _ (le_refl _))).mpr s.2⟩
    have hbMap_eq : ∀ (s : {w // w ∈ T x}) (i : ℕ) (hi : Mseq s.1 ≤ i),
        bMap s = eOf i (le_trans (hMN₀ s.1) hi) ⟨s.1,
          (hLocal _ x s.1 (hMagree s.1 i hi)).mpr s.2⟩ :=
      fun s i hi => hinv s.1 s.2 (Mseq s.1) i (le_refl _) hi
    have hbMap_mono : ∀ s₁ s₂ : {w // w ∈ T x}, kbLt s₁.1 s₂.1 → kbLt (bMap s₁).1 (bMap s₂).1 := by
      intro s₁ s₂ hlt; let i := max (Mseq s₁.1) (Mseq s₂.1)
      have hiN : N₀ ≤ i := le_trans (hMN₀ s₁.1) (le_max_left _ _)
      rw [hbMap_eq s₁ i (le_max_left _ _), hbMap_eq s₂ i (le_max_right _ _)]
      exact (heOf i hiN _ _).mp hlt
    have hPx : P x := (hP_wf x).mpr (Subrelation.wf (fun {s₁ s₂} h => hbMap_mono s₁ s₂ h)
      (InvImage.wf bMap ((hP_wf (xs N₀)).mp (hPxs N₀))))
    refine ⟨hPx, fun m N hN => ?_⟩
    cases m with
    | zero =>
      let i := max N₀ N
      have hle1 : leS 0 x (xs N₀) := by
        refine ⟨fun a => ⟨2 * encL (bMap ⟨decL (a.1 / 2), a.2.2⟩).1,
            ⟨by omega, by simp [decL_encL, (bMap _).2]⟩⟩, fun a b hab => ?_⟩
        right; refine ⟨by simp, ?_⟩
        rw [Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega),
            decL_encL, decL_encL]
        rcases hab with ⟨_, h1⟩ | ⟨_, hkb⟩
        · have := b.2.1; omega
        · exact hbMap_mono _ _ hkb
      have hle2 : leS 0 (xs N₀) (xs i) := hN₀ N₀ (le_refl _) i (le_max_left _ _)
      have hle3 : leS 0 (xs i) (xs N) := hN i (le_max_right _ _) N (le_refl _)
      exact htrans 0 x (xs i) (xs N) hPx (hPxs i) (hPxs N)
        (htrans 0 x (xs N₀) (xs i) hPx (hPxs N₀) (hPxs i) hle1 hle2) hle3
    | succ k =>
      let s := decL k; let i := max (Mseq s) (max N₀ N); have hiM : Mseq s ≤ i := le_max_left _ _
      have hiN₀ : N₀ ≤ i := le_trans (le_max_left _ _) (le_max_right _ _)
      have hiN : N ≤ i := le_trans (le_max_right _ _) (le_max_right _ _)
      have hle_iN : leS (k + 1) (xs i) (xs N) := hN i hiN N (le_refl _)
      suffices hle_xi : leS (k + 1) x (xs i) from
        htrans (k + 1) x (xs i) (xs N) hPx (hPxs i) (hPxs N) hle_xi hle_iN
      let g : {w // w ∈ T x} → {w // w ∈ T (xs i)} := fun u => (eOf i hiN₀).symm (bMap u)
      have hg_mono : ∀ u v : {w // w ∈ T x},
        kbLt u.1 v.1 → kbLt (g u).1 (g v).1 := fun u v huv => by
        have h1 := heOf i hiN₀ (g u) (g v)
        have h2 : kbLt (eOf i hiN₀ (g u)).1 (eOf i hiN₀ (g v)).1 := by
          simpa [g] using hbMap_mono u v huv
        exact h1.mpr h2
      have hdiv21 : ∀ n : ℕ, (2 * n + 1) / 2 = n := fun n => by omega
      have hmod2 : ∀ n : ℕ, (2 * n) % 2 = 0 := fun n => by omega
      have hmod21 : ∀ n : ℕ, (2 * n + 1) % 2 = 1 := fun n => by omega
      by_cases hsx : s ∈ T x
      · have hsi : s ∈ T (xs i) := (hLocal _ x s (hMagree s i hiM)).mpr hsx
        have hgs : g ⟨s, hsx⟩ = ⟨s, hsi⟩ := by
          dsimp [g]; rw [hbMap_eq ⟨s, hsx⟩ i hiM]; simp
        refine ⟨fun a =>
          if h0 : a.1 % 2 = 0 then
            have hu : decL (a.1 / 2) ∈ T x := by
              rcases a.2 with ⟨_, h⟩ | ⟨h1, _⟩ <;> [exact h; omega]
            ⟨2 * encL (g ⟨decL (a.1 / 2), hu⟩).1,
              Or.inl ⟨hmod2 _, by simp [decL_encL, (g _).2]⟩⟩
          else
            have hu : decL (a.1 / 2) ∈ T x := by
              rcases a.2 with ⟨he, _⟩ | ⟨_, _, h, _⟩ <;> [omega; exact h]
            have hlt : kbLt (decL (a.1 / 2)) s := by
              rcases a.2 with ⟨he, _⟩ | ⟨_, _, _, h⟩ <;> [omega; exact h]
            ⟨2 * encL (g ⟨decL (a.1 / 2), hu⟩).1 + 1,
              Or.inr ⟨hmod21 _, hsi, by rw [hdiv21, decL_encL]; exact (g _).2, by
                have hgt := hg_mono ⟨decL (a.1 / 2), hu⟩ ⟨s, hsx⟩ hlt; rw [hgs] at hgt
                rwa [hdiv21, decL_encL]⟩⟩, fun a b hab => ?_⟩
        rcases hab with ⟨ha0, hb1⟩ | ⟨hpar, hkb⟩
        · have hb0 : ¬ b.1 % 2 = 0 := by omega
          simp only [dif_pos ha0, dif_neg hb0]; exact Or.inl ⟨hmod2 _, hmod21 _⟩
        · by_cases ha0 : a.1 % 2 = 0
          · have hb0 : b.1 % 2 = 0 := by omega
            simp only [dif_pos ha0, dif_pos hb0]
            right; refine ⟨by rw [hmod2, hmod2], ?_⟩
            simp only [Nat.mul_div_right _ (by omega : 0 < 2), decL_encL]; exact hg_mono _ _ hkb
          · have hb0 : ¬ b.1 % 2 = 0 := by omega
            simp only [dif_neg ha0, dif_neg hb0]
            right; refine ⟨by rw [hmod21, hmod21], ?_⟩
            simp only [hdiv21, decL_encL]; exact hg_mono _ _ hkb
      ·
        refine ⟨fun a =>
          have hu : decL (a.1 / 2) ∈ T x := by
            rcases a.2 with ⟨_, h⟩ | ⟨_, hs', _, _⟩ <;> [exact h; exact (hsx hs').elim]
          ⟨2 * encL (g ⟨decL (a.1 / 2), hu⟩).1,
            Or.inl ⟨hmod2 _, by simp [decL_encL, (g _).2]⟩⟩, fun a b hab => ?_⟩
        have ha0 : a.1 % 2 = 0 := by
          rcases a.2 with ⟨h, _⟩ | ⟨_, hs', _, _⟩ <;> [exact h; exact (hsx hs').elim]
        have hb0 : b.1 % 2 = 0 := by
          rcases b.2 with ⟨h, _⟩ | ⟨_, hs', _, _⟩ <;> [exact h; exact (hsx hs').elim]
        rcases hab with ⟨_, h1⟩ | ⟨_, hkb⟩
        · omega
        · right; refine ⟨by rw [hmod2, hmod2], ?_⟩
          simp only [Nat.mul_div_right _ (by omega : 0 < 2), decL_encL]; exact hg_mono _ _ hkb
  let S : Scale P := ⟨leS, htotal, htrans, hwfS, hlimit⟩
  let R_le (m : ℕ) (x y : Baire) : Prop :=
    P x ∧ ¬ WOStrictEmbed (ltOf y m) (ltOf x m)
  let S_le (m : ℕ) (x y : Baire) : Prop := leS m x y
  have hLC_d1 : ∀ (im ia jr : ℕ), im ≠ ia →
      LDelta1 (fun v r => v ia ∈ LCode' (T (r jr)) (v im)) := by
    intro im ia jr hne; let iq := max im ia + 1; let ik := iq + 1
    have hT_iq : LDelta1 (fun v r => decL (v iq) ∈ T (r jr)) := by
      have h1 : LSigma 1 (fun v r => decL (v iq) ∈ T (r jr)) := by
        have h0 := hT_d1.1.comp_update_nat 0 iq; have h2 := h0.comp_update_real 0 jr
        exact h2.iff_ext fun v r => by simp
      have h2 : LPi 1 (fun v r => decL (v iq) ∈ T (r jr)) := by
        have h0 := hT_d1.2.comp_update_nat 0 iq; have h3 := h0.comp_update_real 0 jr
        exact h3.iff_ext fun v r => by simp
      exact ⟨h1, h2⟩
    have hT_ik : LDelta1 (fun v r => decL (v ik) ∈ T (r jr)) := by
      have h1 : LSigma 1 (fun v r => decL (v ik) ∈ T (r jr)) :=
        ((hT_d1.1.comp_update_nat 0 ik).comp_update_real 0 jr).iff_ext fun v r => by simp
      have h2 : LPi 1 (fun v r => decL (v ik) ∈ T (r jr)) :=
        ((hT_d1.2.comp_update_nat 0 ik).comp_update_real 0 jr).iff_ext fun v r => by simp
      exact ⟨h1, h2⟩
    have heven : LDelta1 (fun v r => ∃ q, v ia = 2 * q ∧ decL q ∈ T (r jr)) := by
      have heq : LDelta1 (fun v _ => v ia = 2 * v iq) :=
        LDelta1.of_arith ⟨.eq (.nvar ia) (.add (.nvar iq) (.nvar iq)), trivial,
          fun v _ => by simp [LSat, LEval]; omega⟩
      refine (LDelta1.exNat iq (heq.and hT_iq)).iff_ext fun v r => ?_
      simp [uNe (by omega : ia ≠ iq)]
    have hodd : LDelta1 (fun v r => ∃ k, v im = k + 1 ∧ ∃ q, v ia = 2 * q + 1 ∧
        decL k ∈ T (r jr) ∧ decL q ∈ T (r jr) ∧ kbLt (decL q) (decL k)) := by
      have hmk : LDelta1 (fun v _ => v im = v ik + 1) :=
        LDelta1.of_arith ⟨.eq (.nvar im) (.add (.nvar ik) (.const 1)), trivial, fun _ _ => Iff.rfl⟩
      have haq : LDelta1 (fun v _ => v ia = 2 * v iq + 1) :=
        LDelta1.of_arith ⟨.eq (.nvar ia) (.add (.add (.nvar iq) (.nvar iq)) (.const 1)), trivial,
          fun v _ => by simp [LSat, LEval]; omega⟩
      have hq := LDelta1.exNat iq (haq.and (hT_ik.and (hT_iq.and (ldelta1_kbLt iq ik))))
      refine (LDelta1.exNat ik (hmk.and hq)).iff_ext fun v r => ?_
      simp [uNe (by omega : im ≠ ik), uNe (by omega : ia ≠ ik),
            uNe (by omega : ia ≠ iq), uNe (by omega : ik ≠ iq)]
    refine (heven.or hodd).iff_ext fun v r => ?_
    cases hm : v im with
    | zero =>
      simp only [LCode', mem_ofPred_eq]; constructor
      · rintro (⟨q, hq, hT⟩ | ⟨k, hk, _⟩)
        · refine ⟨by omega, ?_⟩; rwa [show v ia / 2 = q by omega]
        · omega
      · rintro ⟨h0, hT⟩; exact Or.inl ⟨v ia / 2, by omega, hT⟩
    | succ k =>
      simp only [LCode', LCode, mem_ofPred_eq]; constructor
      · rintro (⟨q, hq, hT⟩ | ⟨k', hk', q, hq, h1, h2, h3⟩)
        · left; refine ⟨by omega, ?_⟩; rwa [show v ia / 2 = q by omega]
        · have hk'' : k' = k := by omega
          subst hk''
          right; refine ⟨by omega, h1, ?_, ?_⟩
          · rwa [show v ia / 2 = q by omega]
          · rwa [show v ia / 2 = q by omega]
      · rintro (⟨h0, hT⟩ | ⟨h1, hsk, hT, hkb⟩)
        · left; exact ⟨v ia / 2, by omega, hT⟩
        · right; exact ⟨k, rfl, v ia / 2, by omega, hsk, hT, hkb⟩
  have hltLC_d1 : ∀ (ia ib : ℕ), ia ≠ ib → LDelta1 (fun v _ => ltLCode (v ia) (v ib)) := by
    intro ia ib hne; let iq1 := max ia ib + 1; let iq2 := iq1 + 1
    have h01 : LDelta1 (fun v _ => (∃ q, v ia = 2 * q) ∧ (∃ q, v ib = 2 * q + 1)) := by
      have ha0 : LDelta1 (fun v _ => v ia = 2 * v iq1) :=
        LDelta1.of_arith ⟨.eq (.nvar ia) (.add (.nvar iq1) (.nvar iq1)), trivial,
          fun v _ => by simp [LSat, LEval]; omega⟩
      have hb0 : LDelta1 (fun v _ => v ib = 2 * v iq2 + 1) :=
        LDelta1.of_arith ⟨.eq (.nvar ib) (.add (.add (.nvar iq2) (.nvar iq2)) (.const 1)), trivial,
          fun v _ => by simp [LSat, LEval]; omega⟩
      refine ((LDelta1.exNat iq1 ha0).and (LDelta1.exNat iq2 hb0)).iff_ext fun v _ => by
        simp [uNe (by omega : ia ≠ iq1), uNe (by omega : ib ≠ iq2)]
    have hsame : LDelta1 (fun v _ => ∃ q1 q2,
        ((v ia = 2 * q1 ∧ v ib = 2 * q2) ∨ (v ia = 2 * q1 + 1 ∧ v ib = 2 * q2 + 1)) ∧
        kbLt (decL q1) (decL q2)) := by
      have he1 : LDelta1 (fun v _ => v ia = 2 * v iq1) :=
        LDelta1.of_arith ⟨.eq (.nvar ia) (.add (.nvar iq1) (.nvar iq1)), trivial,
          fun v _ => by simp [LSat, LEval]; omega⟩
      have he2 : LDelta1 (fun v _ => v ib = 2 * v iq2) :=
        LDelta1.of_arith ⟨.eq (.nvar ib) (.add (.nvar iq2) (.nvar iq2)), trivial,
          fun v _ => by simp [LSat, LEval]; omega⟩
      have ho1 : LDelta1 (fun v _ => v ia = 2 * v iq1 + 1) :=
        LDelta1.of_arith ⟨.eq (.nvar ia) (.add (.add (.nvar iq1) (.nvar iq1)) (.const 1)),
          trivial, fun v _ => by simp [LSat, LEval]; omega⟩
      have ho2 : LDelta1 (fun v _ => v ib = 2 * v iq2 + 1) :=
        LDelta1.of_arith ⟨.eq (.nvar ib) (.add (.add (.nvar iq2) (.nvar iq2)) (.const 1)),
          trivial, fun v _ => by simp [LSat, LEval]; omega⟩
      have h := LDelta1.exNat iq1 (LDelta1.exNat iq2
        (((he1.and he2).or (ho1.and ho2)).and (ldelta1_kbLt iq1 iq2)))
      refine h.iff_ext fun v _ => by
        simp [uNe (by omega : ia ≠ iq1), uNe (by omega : ib ≠ iq1),
              uNe (by omega : ia ≠ iq2), uNe (by omega : ib ≠ iq2), uNe (by omega : iq1 ≠ iq2)]
    refine (h01.or hsame).iff_ext fun v _ => ?_; unfold ltLCode; constructor
    · rintro (⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ | ⟨q1, q2, ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩, hkb⟩)
      · left; omega
      · right; refine ⟨by omega, ?_⟩; rwa [show v ia / 2 = q1 by omega, show v ib / 2 = q2 by omega]
      · right; refine ⟨by omega, ?_⟩; rwa [show v ia / 2 = q1 by omega, show v ib / 2 = q2 by omega]
    · rintro (⟨h0, h1⟩ | ⟨hpar, hkb⟩)
      · left; exact ⟨⟨v ia / 2, by omega⟩, ⟨v ib / 2, by omega⟩⟩
      · right; refine ⟨v ia / 2, v ib / 2, ?_, hkb⟩
        by_cases ha : v ia % 2 = 0
        · left; omega
        · right; omega
  have hWOEmbed_s1 : ∀ j1 j2 : ℕ, j1 ≠ j2 →
      LSigma 1 (fun v r => WOEmbed (ltOf (r j1) (v 0)) (ltOf (r j2) (v 0))) := by
    intro j1 j2 hne; let jf := max j1 j2 + 1
    have hmem1_a := hLC_d1 0 1 j1 (by omega); have hmem1_b := hLC_d1 0 2 j1 (by omega)
    have hmem2_fa := hLC_d1 0 3 j2 (by omega); have hmem2_fb := hLC_d1 0 4 j2 (by omega)
    have hfa : LDelta1 (fun v r => r jf (v 1) = v 3) :=
      LDelta1.of_arith ⟨.eq (.app jf (.nvar 1)) (.nvar 3), trivial, fun _ _ => Iff.rfl⟩
    have hfb : LDelta1 (fun v r => r jf (v 2) = v 4) :=
      LDelta1.of_arith ⟨.eq (.app jf (.nvar 2)) (.nvar 4), trivial, fun _ _ => Iff.rfl⟩
    have hcond1 := LDelta1.allNat 1 (hmem1_a.imp (LDelta1.exNat 3 (hfa.and hmem2_fa)))
    have hcond2 := LDelta1.allNat 1 (LDelta1.allNat 2
      ((hmem1_a.and (hmem1_b.and (hltLC_d1 1 2 (by omega)))).imp
        (LDelta1.exNat 3 (LDelta1.exNat 4 (hfa.and (hfb.and (hltLC_d1 3 4 (by omega))))))))
    have hbody := (hcond1.and hcond2).1; have hex := LSigma.contract_exReal jf 0 hbody
    refine hex.iff_ext fun v r => ?_
    simp only [uNe (by omega : j1 ≠ jf), uNe (by omega : j2 ≠ jf), uNe (by omega : 0 ≠ 1),
               uNe (by omega : 0 ≠ 2), uNe (by omega : 0 ≠ 3), uNe (by omega : 1 ≠ 2),
               uNe (by omega : 1 ≠ 3), uNe (by omega : 1 ≠ 4), uNe (by omega : 2 ≠ 3),
               uNe (by omega : 2 ≠ 4), uNe (by omega : 3 ≠ 4), update_self]
    constructor
    · rintro ⟨f, hf1, hf2⟩
      refine ⟨fun a => ⟨f a.1, by rcases hf1 a.1 a.2 with ⟨c, rfl, hc⟩; exact hc⟩,
        fun a b hab => ?_⟩
      rcases hf2 a.1 b.1 ⟨a.2, b.2, hab⟩ with ⟨c1, c2, rfl, rfl, hlt⟩; exact hlt
    · rintro ⟨f, hf⟩
      let g : Baire := fun n => if h : n ∈ LCode' (T (r j1)) (v 0) then (f ⟨n, h⟩).1 else 0
      refine ⟨g, fun a ha => ⟨g a, rfl, by simp [g, ha, (f ⟨a, ha⟩).2]⟩,
        fun a b ⟨ha, hb, hab⟩ => ⟨g a, g b, rfl, rfl, by
          simp only [g, dif_pos ha, dif_pos hb]
          exact hf ⟨a, ha⟩ ⟨b, hb⟩ hab⟩⟩
  have hWOStrict_s1 : ∀ j1 j2 : ℕ, j1 ≠ j2 →
      LSigma 1 (fun v r => WOStrictEmbed (ltOf (r j1) (v 0)) (ltOf (r j2) (v 0))) := by
    intro j1 j2 hne; let jf := max j1 j2 + 1
    have hmem1_a := hLC_d1 0 1 j1 (by omega); have hmem1_b := hLC_d1 0 2 j1 (by omega)
    have hmem2_fa := hLC_d1 0 3 j2 (by omega); have hmem2_fb := hLC_d1 0 4 j2 (by omega)
    have hmem2_c := hLC_d1 0 5 j2 (by omega)
    have hfa : LDelta1 (fun v r => r jf (v 1) = v 3) :=
      LDelta1.of_arith ⟨.eq (.app jf (.nvar 1)) (.nvar 3), trivial, fun _ _ => Iff.rfl⟩
    have hfb : LDelta1 (fun v r => r jf (v 2) = v 4) :=
      LDelta1.of_arith ⟨.eq (.app jf (.nvar 2)) (.nvar 4), trivial, fun _ _ => Iff.rfl⟩
    have hcond1 := LDelta1.allNat 1 (hmem1_a.imp
      (LDelta1.exNat 3 (hfa.and (hmem2_fa.and (hltLC_d1 3 5 (by omega))))))
    have hcond2 := LDelta1.allNat 1 (LDelta1.allNat 2
      ((hmem1_a.and (hmem1_b.and (hltLC_d1 1 2 (by omega)))).imp
        (LDelta1.exNat 3 (LDelta1.exNat 4 (hfa.and (hfb.and (hltLC_d1 3 4 (by omega))))))))
    have hbody := (hmem2_c.and (hcond1.and hcond2)).1
    have hex := LSigma.exNat 5 (LSigma.contract_exReal jf 0 hbody)
    refine hex.iff_ext fun v r => ?_
    simp only [uNe (by omega : j1 ≠ jf), uNe (by omega : j2 ≠ jf), uNe (by omega : 0 ≠ 1),
               uNe (by omega : 0 ≠ 2), uNe (by omega : 0 ≠ 3), uNe (by omega : 0 ≠ 5),
               uNe (by omega : 1 ≠ 2), uNe (by omega : 1 ≠ 3), uNe (by omega : 1 ≠ 4),
               uNe (by omega : 2 ≠ 3), uNe (by omega : 2 ≠ 4), uNe (by omega : 3 ≠ 4),
               update_self]
    constructor
    · rintro ⟨c, f, hc, hf1, hf2⟩
      refine ⟨⟨c, hc⟩, fun a => ⟨f a.1, by rcases hf1 a.1 a.2 with ⟨d, rfl, hd, _⟩; exact hd⟩,
        fun a => by rcases hf1 a.1 a.2 with ⟨d, rfl, _, hlt⟩; exact hlt,
        fun a b hab => by
          rcases hf2 a.1 b.1 ⟨a.2, b.2, hab⟩ with ⟨d1, d2, rfl, rfl, hlt⟩
          exact hlt⟩
    · rintro ⟨⟨c, hc⟩, f, hfc, hf⟩
      let g : Baire := fun n => if h : n ∈ LCode' (T (r j1)) (v 0) then (f ⟨n, h⟩).1 else 0
      refine ⟨c, g, hc, fun a ha => ⟨g a, rfl, by simp [g, ha, (f ⟨a, ha⟩).2], by
        simp only [g, dif_pos ha]; exact hfc ⟨a, ha⟩⟩,
        fun a b ⟨ha, hb, hab⟩ => ⟨g a, g b, rfl, rfl, by
          simp only [g, dif_pos ha, dif_pos hb]; exact hf ⟨a, ha⟩ ⟨b, hb⟩ hab⟩⟩
  refine ⟨S, R_le, S_le, ?_, hWOEmbed_s1 0 1 (by omega), ?_⟩
  ·
    exact hP.and (hWOStrict_s1 1 0 (by omega)).not
  ·
    intro m x y hy; constructor
    · constructor
      · rintro ⟨hx, hle⟩; exact ⟨hx, fun hstrict => wo_strict_not_embed (hWF x m hx) hstrict hle⟩
      · rintro ⟨hx, hns⟩; refine ⟨hx, ?_⟩
        rcases wo_embed_or_strict (hLin x m) (hWF x m hx) (hLin y m) (hWF y m hy) with he | hs
        · exact he
        · exact (hns hs).elim
    · constructor
      · rintro ⟨_, hle⟩; exact hle
      · intro hle; refine ⟨?_, hle⟩; rcases hle with ⟨f, hf⟩
        exact (hP_wf x).mpr ((wf_LCode'_iff m).mp
          (Subrelation.wf (fun {a b} h => hf a b h) (InvImage.wf f (hWF y m hy))))

/-! ### Section 4: Projection, Moschovakis Second Periodicity, and Projective Basis Theorem -/

/-! #### 4.1. Interleave / prepend / play-trace definability helpers -/
lemma LSigma.comp_interleave {k : ℕ} (hk : 1 ≤ k) {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LSigma k P) (j j₁ j₂ : ℕ) :
    LSigma k (fun v r => P v (update r j (interleave (r j₁) (r j₂)))) := by
  obtain ⟨k', rfl⟩ := exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rcases hP with ⟨φ, hφ, hsat⟩
  let jf := max (max (max j j₁) j₂) φ.maxReal + 1
  have hspec : LSigma 0 (fun v r =>
      ∀ n, r jf (2 * n) = r j₁ n ∧ r jf (2 * n + 1) = r j₂ n) := by
    let ψ : LForm := .allNat 0
      (.and (.eq (.app jf (.add (.nvar 0) (.nvar 0))) (.app j₁ (.nvar 0)))
            (.eq (.app jf (.add (.add (.nvar 0) (.nvar 0)) (.const 1))) (.app j₂ (.nvar 0))))
    refine ⟨ψ, by simp [ψ, IsSigmaForm, LForm.isArith], fun v r => ?_⟩
    simp only [ψ, LSat, LEval, update_self]; refine forall_congr' fun n => and_congr ?_ ?_
    · rw [show n + n = 2 * n by omega]
    · rw [show n + n + 1 = 2 * n + 1 by omega]
  have hP' := (show LSigma (k' + 1) P from ⟨φ, hφ, hsat⟩).comp_update_real j jf
  have h1 := LSigma.contract_exReal jf 0 ((hspec.mono (Nat.zero_le _)).and hP')
  refine h1.iff_ext fun v r => ?_
  have heq : ∀ y : Baire, (∀ n, y (2 * n) = r j₁ n ∧ y (2 * n + 1) = r j₂ n) ↔
      y = interleave (r j₁) (r j₂) := by
    intro y; constructor
    · intro hy; funext m
      by_cases hm : m % 2 = 0
      · have h1 := (hy (m / 2)).1; rw [show 2 * (m / 2) = m by omega] at h1
        simp [interleave, hm, h1]
      · have h2 := (hy (m / 2)).2; rw [show 2 * (m / 2) + 1 = m by omega] at h2
        simp [interleave, hm, h2]
    · rintro rfl n; exact ⟨by simp [interleave], by simp [interleave]; congr 1; omega⟩
  have hPf : ∀ (y : Baire),
      P v (update (update r jf y) j y) ↔
      P v (update r j y) := by
    intro y; rw [hsat, hsat]; apply lsat_congr (fun _ _ => rfl); intro m hm
    by_cases hmj : m = j
    · subst hmj; simp
    · simp [uNe hmj, uNe (by omega : m ≠ jf)]
  simp only [uNe (by omega : j₁ ≠ jf), uNe (by omega : j₂ ≠ jf), update_self, heq, hPf]
  exact ⟨fun ⟨y, hy, hPy⟩ => hy ▸ hPy, fun h => ⟨interleave (r j₁) (r j₂), rfl, h⟩⟩
lemma LPi.comp_interleave {k : ℕ} (hk : 1 ≤ k) {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LPi k P) (j j₁ j₂ : ℕ) :
    LPi k (fun v r => P v (update r j (interleave (r j₁) (r j₂)))) :=
  (LSigma.comp_interleave hk hP.not j j₁ j₂).not.iff_ext fun v r => by simp
lemma ldelta1_prepend (im jx jy : ℕ) :
    LDelta1 (fun v r => r jy = prepend (decL (v im)) (r jx)) := by
  let ilen := im + 1; let ii := ilen + 1; let ia := ii + 1
  have hpref : LDelta1 (fun v r => ∀ i < v ilen,
      ∃ a, (∃ h : i < (decL (v im)).length, (decL (v im))[i] = a) ∧ r jy i = a) := by
    have heq : LDelta1 (fun v r => r jy (v ii) = v ia) :=
      LDelta1.of_arith ⟨.eq (.app jy (.nvar ii)) (.nvar ia), trivial, fun _ _ => Iff.rfl⟩
    have h := LDelta1.allNat ii ((ldelta1_lt_nat ii ilen).imp
      (LDelta1.exNat ia ((ldelta1_listGet im ii ia).and heq)))
    refine h.iff_ext fun v r => ?_
    simp [uNe (by omega : im ≠ ii), uNe (by omega : ilen ≠ ii),
          uNe (by omega : im ≠ ia), uNe (by omega : ii ≠ ia),
          eq_comm]
  have htail : LDelta1 (fun v r => ∀ i, r jy (v ilen + i) = r jx i) :=
    LDelta1.of_arith ⟨.allNat ii (.eq (.app jy (.add (.nvar ilen) (.nvar ii))) (.app jx (.nvar
      ii))),
      by simp [IsSigmaForm, LForm.isArith], fun v r => by
        simp [LSat, LEval, uNe (by omega : ilen ≠ ii)]⟩
  have hex := LDelta1.exNat ilen ((ldelta1_listLen im ilen).and (hpref.and htail))
  refine hex.iff_ext fun v r => ?_; simp only [uNe (by omega : im ≠ ilen), update_self]
  constructor
  · rintro ⟨len, rfl, hp, ht⟩
    funext n
    by_cases hn : n < (decL (v im)).length
    · rcases hp n hn with ⟨a, ⟨_, ha1⟩, ha2⟩; simp [prepend, hn, ha1, ha2]
    · have hle : (decL (v im)).length ≤ n := Nat.le_of_not_lt hn
      have h1 := ht (n - (decL (v im)).length)
      rw [show (decL (v im)).length + (n - (decL (v im)).length) = n by omega] at h1
      simp [prepend, hn, h1]
  · intro h
    refine ⟨(decL (v im)).length, rfl, fun i hi => ⟨(decL (v im))[i], ⟨hi, rfl⟩, ?_⟩,
      fun i => ?_⟩
    · rw [h]; simp [prepend, hi]
    · rw [h]; simp [prepend]

/-! #### 4.2. Lexicographic refinement of a `Scale` -/
def ltNorm {P : Baire → Prop} (S : Scale P) (i : ℕ) (x y : Baire) : Prop :=
  S.le i x y ∧ ¬ S.le i y x
def eqNorm {P : Baire → Prop} (S : Scale P) (i : ℕ) (x y : Baire) : Prop :=
  S.le i x y ∧ S.le i y x
def ltLex {P : Baire → Prop} (S : Scale P) (m : ℕ) (x y : Baire) : Prop :=
  ∃ i ≤ m, (∀ j < i, eqNorm S j x y ∧ x j = y j) ∧
    (ltNorm S i x y ∨ (eqNorm S i x y ∧ x i < y i))
def leLex {P : Baire → Prop} (S : Scale P) (m : ℕ) (x y : Baire) : Prop :=
  ltLex S m x y ∨ ∀ i ≤ m, eqNorm S i x y ∧ x i = y i
lemma Scale.refl {P : Baire → Prop} (S : Scale P) {m : ℕ} {x : Baire} (hx : P x) : S.le m x x := by
  rcases S.total m x x hx hx with h | h <;> exact h
lemma ltNorm_trans {P : Baire → Prop} (S : Scale P) {i : ℕ} {x y z : Baire}
    (hx : P x) (hy : P y) (hz : P z) (h1 : ltNorm S i x y) (h2 : S.le i y z) :
    ltNorm S i x z :=
  ⟨S.trans i x y z hx hy hz h1.1 h2, fun hzx => h1.2 (S.trans i y z x hy hz hx h2 hzx)⟩
lemma le_ltNorm_trans {P : Baire → Prop} (S : Scale P) {i : ℕ} {x y z : Baire}
    (hx : P x) (hy : P y) (hz : P z) (h1 : S.le i x y) (h2 : ltNorm S i y z) :
    ltNorm S i x z :=
  ⟨S.trans i x y z hx hy hz h1 h2.1, fun hzx => h2.2 (S.trans i z x y hz hx hy hzx h1)⟩
lemma ltLex_not_symm {P : Baire → Prop} (S : Scale P) {m : ℕ} {x y : Baire}
    (hx : P x) (hy : P y) (h1 : ltLex S m x y) (h2 : ltLex S m y x) : False := by
  rcases h1 with ⟨i, _, hpi, hi⟩; rcases h2 with ⟨j, _, hpj, hj⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases hpj i hij with ⟨⟨hle, _⟩, heq⟩
    rcases hi with ⟨_, hnyx⟩ | ⟨_, hlt⟩
    · exact hnyx hle
    · omega
  · rcases hi with ⟨hxy, hyx⟩ | ⟨⟨hxy, hyx⟩, hlt⟩ <;> rcases hj with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hlt2⟩
    · exact hyx h1
    · exact hyx h1
    · exact h2 hxy
    · omega
  · rcases hpi j hji with ⟨⟨hle, _⟩, heq⟩
    rcases hj with ⟨_, hnxy⟩ | ⟨_, hlt⟩
    · exact hnxy hle
    · omega
lemma ltLex_trichot {P : Baire → Prop} (S : Scale P) (m : ℕ) {x y : Baire}
    (hx : P x) (hy : P y) :
    ltLex S m x y ∨ (∀ i ≤ m, eqNorm S i x y ∧ x i = y i) ∨ ltLex S m y x := by
  by_cases hall : ∀ i ≤ m, eqNorm S i x y ∧ x i = y i
  · exact Or.inr (Or.inl hall)
  · have hex : ∃ i, i ≤ m ∧ ¬ (eqNorm S i x y ∧ x i = y i) := by
      rw [not_forall] at hall; rcases hall with ⟨i, hi⟩
      rw [Classical.not_imp] at hi; exact ⟨i, hi⟩
    let i := Nat.find hex; rcases Nat.find_spec hex with ⟨him, hni⟩
    have hprev : ∀ j < i, eqNorm S j x y ∧ x j = y j := fun j hj => by
      by_contra hnj; exact Nat.find_min hex hj ⟨le_trans (le_of_lt hj) him, hnj⟩
    rcases S.total i x y hx hy with hxy | hyx
    · by_cases hyx' : S.le i y x
      · have hne : x i ≠ y i := fun h => hni ⟨⟨hxy, hyx'⟩, h⟩
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨i, him, hprev, Or.inr ⟨⟨hxy, hyx'⟩, hlt⟩⟩
        · exact Or.inr (Or.inr ⟨i, him, fun j hj => ⟨(hprev j hj).1.symm, (hprev j hj).2.symm⟩,
            Or.inr ⟨⟨hyx', hxy⟩, hgt⟩⟩)
      · exact Or.inl ⟨i, him, hprev, Or.inl ⟨hxy, hyx'⟩⟩
    · by_cases hxy' : S.le i x y
      · have hne : x i ≠ y i := fun h => hni ⟨⟨hxy', hyx⟩, h⟩
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨i, him, hprev, Or.inr ⟨⟨hxy', hyx⟩, hlt⟩⟩
        · exact Or.inr (Or.inr ⟨i, him, fun j hj => ⟨(hprev j hj).1.symm, (hprev j hj).2.symm⟩,
            Or.inr ⟨⟨hyx, hxy'⟩, hgt⟩⟩)
      · exact Or.inr (Or.inr ⟨i, him, fun j hj => ⟨(hprev j hj).1.symm, (hprev j hj).2.symm⟩,
          Or.inl ⟨hyx, hxy'⟩⟩)
lemma leLex_total {P : Baire → Prop} (S : Scale P) (m : ℕ) {x y : Baire}
    (hx : P x) (hy : P y) : leLex S m x y ∨ leLex S m y x := by
  rcases ltLex_trichot S m hx hy with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
lemma ltLex_iff {P : Baire → Prop} (S : Scale P) (m : ℕ) {x y : Baire}
    (hx : P x) (hy : P y) : ltLex S m x y ↔ leLex S m x y ∧ ¬ leLex S m y x := by
  constructor
  · intro h; refine ⟨Or.inl h, ?_⟩
    rintro (h' | heq)
    · exact ltLex_not_symm S hx hy h h'
    · rcases h with ⟨i, him, _, ⟨_, hnyx⟩ | ⟨_, hlt⟩⟩
      · exact hnyx (heq i him).1.1
      · have := (heq i him).2; omega
  · rintro ⟨h | heq, hnyx⟩
    · exact h
    · exact (hnyx (Or.inr fun i hi => ⟨(heq i hi).1.symm, (heq i hi).2.symm⟩)).elim
lemma leLex_trans {P : Baire → Prop} (S : Scale P) (m : ℕ) {x y z : Baire}
    (hx : P x) (hy : P y) (hz : P z) (h1 : leLex S m x y) (h2 : leLex S m y z) :
    leLex S m x z := by
  have heq_trans : ∀ {j}, eqNorm S j x y → eqNorm S j y z → eqNorm S j x z := fun a b =>
    ⟨S.trans _ x y z hx hy hz a.1 b.1, S.trans _ z y x hz hy hx b.2 a.2⟩
  rcases h1 with ⟨i, him, hpi, hi⟩ | heq1 <;> rcases h2 with ⟨j, hjm, hpj, hj⟩ | heq2
  · rcases lt_trichotomy i j with hij | rfl | hji
    · left; refine ⟨i, him, fun r hr => ⟨heq_trans (hpi r hr).1 (hpj r (lt_trans hr hij)).1,
        (hpi r hr).2.trans (hpj r (lt_trans hr hij)).2⟩, ?_⟩
      rcases hi with hlt | ⟨heq, hd⟩
      · exact Or.inl (ltNorm_trans S hx hy hz hlt (hpj i hij).1.1)
      · exact Or.inr ⟨heq_trans heq (hpj i hij).1, (hpj i hij).2 ▸ hd⟩
    · left; refine ⟨i, him, fun r hr => ⟨heq_trans (hpi r hr).1 (hpj r hr).1,
        (hpi r hr).2.trans (hpj r hr).2⟩, ?_⟩
      rcases hi with hlt | ⟨heq, hd⟩
      · rcases hj with hlt2 | ⟨heq2, _⟩
        · exact Or.inl (ltNorm_trans S hx hy hz hlt hlt2.1)
        · exact Or.inl (ltNorm_trans S hx hy hz hlt heq2.1)
      · rcases hj with hlt2 | ⟨heq2, hd2⟩
        · exact Or.inl (le_ltNorm_trans S hx hy hz heq.1 hlt2)
        · exact Or.inr ⟨heq_trans heq heq2, lt_trans hd hd2⟩
    · left; refine ⟨j, hjm, fun r hr => ⟨heq_trans (hpi r (lt_trans hr hji)).1 (hpj r hr).1,
        (hpi r (lt_trans hr hji)).2.trans (hpj r hr).2⟩, ?_⟩
      rcases hj with hlt | ⟨heq, hd⟩
      · exact Or.inl (le_ltNorm_trans S hx hy hz (hpi j hji).1.1 hlt)
      · exact Or.inr ⟨heq_trans (hpi j hji).1 heq, (hpi j hji).2.symm ▸ hd⟩
  · left
    refine ⟨i, him, fun r hr => ⟨heq_trans (hpi r hr).1 (heq2 r (le_trans (le_of_lt hr) him)).1,
      (hpi r hr).2.trans (heq2 r (le_trans (le_of_lt hr) him)).2⟩, ?_⟩
    rcases hi with hlt | ⟨heq, hd⟩
    · exact Or.inl (ltNorm_trans S hx hy hz hlt (heq2 i him).1.1)
    · exact Or.inr ⟨heq_trans heq (heq2 i him).1, (heq2 i him).2 ▸ hd⟩
  · left
    refine ⟨j, hjm, fun r hr => ⟨heq_trans (heq1 r (le_trans (le_of_lt hr) hjm)).1 (hpj r hr).1,
      (heq1 r (le_trans (le_of_lt hr) hjm)).2.trans (hpj r hr).2⟩, ?_⟩
    rcases hj with hlt | ⟨heq, hd⟩
    · exact Or.inl (le_ltNorm_trans S hx hy hz (heq1 j hjm).1.1 hlt)
    · exact Or.inr ⟨heq_trans (heq1 j hjm).1 heq, (heq1 j hjm).2.symm ▸ hd⟩
  · right
    exact fun r hr => ⟨heq_trans (heq1 r hr).1 (heq2 r hr).1, (heq1 r hr).2.trans (heq2 r hr).2⟩
lemma leLex_refine {P : Baire → Prop} (S : Scale P) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {x y : Baire} (h : leLex S m₂ x y) : leLex S m₁ x y := by
  rcases h with ⟨i, _, hpi, hi⟩ | heq
  · by_cases him : i ≤ m₁
    · exact Or.inl ⟨i, him, hpi, hi⟩
    · exact Or.inr fun r hr => hpi r (by omega)
  · exact Or.inr fun r hr => heq r (le_trans hr hm)
lemma wf_nonincreasing_stabilizes {P : Baire → Prop} (S : Scale P)
    {xs : ℕ → Baire} (hP : ∀ n, P (xs n)) (i : ℕ) (N₀ : ℕ)
    (hdec : ∀ n ≥ N₀, S.le i (xs (n + 1)) (xs n)) :
    ∃ N ≥ N₀, ∀ n ≥ N, eqNorm S i (xs (n + 1)) (xs n) := by
  by_contra hno
  rw [not_exists] at hno
  have hstep : ∀ N ≥ N₀, ∃ n ≥ N, ltNorm S i (xs (n + 1)) (xs n) := by
    intro N hN; have h := hno N; rw [Classical.not_and_iff_not_or_not] at h
    rcases h with h1 | h2
    · exact (h1 hN).elim
    · rw [not_forall] at h2; rcases h2 with ⟨n, hn⟩; rw [Classical.not_imp] at hn
      refine ⟨n, hn.1, hdec n (le_trans hN hn.1), fun hle => hn.2 ⟨hdec n (le_trans hN hn.1), hle⟩⟩
  have hmono : ∀ {a b}, N₀ ≤ a → a ≤ b → S.le i (xs b) (xs a) := by
    intro a b ha hab
    induction hab with
    | refl => exact S.refl (hP a)
    | step hle ih => exact S.trans i _ _ _ (hP _) (hP _) (hP _) (hdec _ (le_trans ha hle)) ih
  let jump : {N // N₀ ≤ N} → {N // N₀ ≤ N} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2) + 1,
     by have := (Classical.choose_spec (hstep x.1 x.2)).1; omega⟩
  let idx : ℕ → {N // N₀ ≤ N} := Nat.rec ⟨N₀, le_refl _⟩ (fun _ prev => jump prev)
  have hlt_seq : ∀ r, ltNorm S i (xs (idx (r + 1)).1) (xs (idx r).1) := fun r => by
    have hspec := Classical.choose_spec (hstep (idx r).1 (idx r).2)
    exact ltNorm_trans S (hP _) (hP _) (hP _) hspec.2 (hmono (idx r).2 hspec.1)
  have hnot : ∀ a : {z // P z}, ∀ r, (⟨xs (idx r).1, hP _⟩ : {z // P z}) ≠ a := by
    intro a
    induction a using (S.wf i).induction with
    | h a ih =>
      intro r hr; exact ih ⟨xs (idx (r + 1)).1, hP _⟩ (hr ▸ hlt_seq r) (r + 1) rfl
  exact hnot ⟨xs (idx 0).1, hP _⟩ 0 rfl
lemma nat_nonincreasing_stabilizes {f : ℕ → ℕ} {N₀ : ℕ}
    (hdec : ∀ n ≥ N₀, f (n + 1) ≤ f n) : ∃ N ≥ N₀, ∀ n ≥ N, f (n + 1) = f n := by
  have hmono : ∀ {a b}, N₀ ≤ a → a ≤ b → f b ≤ f a := by
    intro a b ha hab
    induction hab with
    | refl => exact le_refl _
    | step hle ih => exact le_trans (hdec _ (le_trans ha hle)) ih
  have hex : ∃ v, ∃ n ≥ N₀, f n = v := ⟨f N₀, N₀, le_refl _, rfl⟩; let v := Nat.find hex
  rcases Nat.find_spec hex with ⟨M, hM, hMv⟩; refine ⟨M, hM, fun n hn => ?_⟩
  have h1 : f n = v := by
    have hle : f n ≤ v := by dsimp [v]; rw [← hMv]; exact hmono hM hn
    have hge : v ≤ f n := Nat.find_min' hex ⟨n, le_trans hM hn, rfl⟩; omega
  have h2 : f (n + 1) = v := by
    have hle : f (n + 1) ≤ v := by dsimp [v]; rw [← hMv]; exact hmono hM (by omega)
    have hge : v ≤ f (n + 1) := Nat.find_min' hex ⟨n + 1, by omega, rfl⟩; omega
  omega
lemma leLex_nonincreasing_stabilizes {P : Baire → Prop} (S : Scale P)
    {xs : ℕ → Baire} (hP : ∀ n, P (xs n)) {K : ℕ}
    (hdec : ∀ n ≥ K, leLex S n (xs (n + 1)) (xs n)) :
    ∀ m, ∃ N ≥ max K m, ∀ n ≥ N, eqNorm S m (xs (n + 1)) (xs n) ∧ xs (n + 1) m = xs n m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hprev : ∃ M ≥ max K m, ∀ j < m, ∀ n ≥ M,
        eqNorm S j (xs (n + 1)) (xs n) ∧ xs (n + 1) j = xs n j := by
      have hfin : ∀ r ≤ m, ∃ M ≥ max K m, ∀ j < r, ∀ n ≥ M,
          eqNorm S j (xs (n + 1)) (xs n) ∧ xs (n + 1) j = xs n j := by
        intro r hr
        induction r with
        | zero => exact ⟨max K m, le_refl _, fun j hj => (Nat.not_lt_zero j hj).elim⟩
        | succ r ihr =>
          rcases ihr (by omega) with ⟨M₁, hM₁, h1⟩; rcases ih r (by omega) with ⟨M₂, _, h2⟩
          refine ⟨max M₁ M₂, le_trans hM₁ (le_max_left _ _), fun j hj n hn => ?_⟩
          rcases lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact h1 j hlt n (le_trans (le_max_left _ _) hn)
          · exact h2 n (le_trans (le_max_right _ _) hn)
      exact hfin m (le_refl m)
    rcases hprev with ⟨M, hM, hprev_eq⟩
    have hle_m : ∀ n ≥ M, S.le m (xs (n + 1)) (xs n) := by
      intro n hn; have hlex := leLex_refine S (show m ≤ n by omega) (hdec n (by omega))
      rcases hlex with ⟨i, him, _, hi⟩ | heq
      · by_cases hlt : i < m
        · rcases hprev_eq i hlt n hn with ⟨⟨_, hge⟩, heq⟩
          rcases hi with ⟨_, hng⟩ | ⟨_, hd⟩
          · exact (hng hge).elim
          · omega
        · have heqi : i = m := by omega
          subst heqi
          rcases hi with ⟨h1, _⟩ | ⟨⟨h1, _⟩, _⟩ <;> exact h1
      · exact (heq m (le_refl m)).1.1
    rcases wf_nonincreasing_stabilizes S hP m M hle_m with ⟨M₁, hM₁, heq_m⟩
    have hdig_m : ∀ n ≥ M₁, xs (n + 1) m ≤ xs n m := by
      intro n hn; have hlex := leLex_refine S (show m ≤ n by omega) (hdec n (by omega))
      rcases hlex with ⟨i, him, _, hi⟩ | heq
      · by_cases hlt : i < m
        · rcases hprev_eq i hlt n (le_trans hM₁ hn) with ⟨⟨_, hge⟩, heq⟩
          rcases hi with ⟨_, hng⟩ | ⟨_, hd⟩
          · exact (hng hge).elim
          · omega
        · have heqi : i = m := by omega
          subst heqi
          rcases hi with ⟨_, hng⟩ | ⟨_, hd⟩
          · exact (hng (heq_m n hn).2).elim
          · exact le_of_lt hd
      · exact le_of_eq (heq m (le_refl m)).2
    rcases nat_nonincreasing_stabilizes (f := fun n => xs n m) hdig_m with ⟨M₂, hM₂, hdig_eq⟩
    exact ⟨M₂, le_trans hM (le_trans hM₁ hM₂), fun n hn =>
      ⟨heq_m n (le_trans hM₂ hn), hdig_eq n hn⟩⟩
lemma wf_ltLex {P : Baire → Prop} (S : Scale P) (m : ℕ) :
    WellFounded (fun a b : {z // P z} => ltLex S m a.1 b.1) := by
  apply wf_of_no_desc; rintro ⟨seq, hdec⟩
  have hstab : ∀ r ≤ m + 1, ∃ M, ∀ j < r, ∀ n ≥ M,
      eqNorm S j (seq (n + 1)).1 (seq n).1 ∧ (seq (n + 1)).1 j = (seq n).1 j := by
    intro r hr
    induction r with
    | zero => exact ⟨0, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ r ihr =>
      rcases ihr (by omega) with ⟨M, hM⟩
      have hle_r : ∀ n ≥ M, S.le r (seq (n + 1)).1 (seq n).1 := by
        intro n hn; rcases hdec n with ⟨i, _, hpi, hi⟩
        rcases lt_trichotomy i r with hlt | rfl | hgt
        · rcases hM i hlt n hn with ⟨⟨_, hge⟩, heq⟩
          rcases hi with ⟨_, hng⟩ | ⟨_, hd⟩
          · exact (hng hge).elim
          · omega
        · rcases hi with ⟨h1, _⟩ | ⟨⟨h1, _⟩, _⟩ <;> exact h1
        · exact (hpi r hgt).1.1
      rcases wf_nonincreasing_stabilizes S (fun n => (seq n).2) r M hle_r with ⟨M₁, hM₁, heq_r⟩
      have hdig_r : ∀ n ≥ M₁, (seq (n + 1)).1 r ≤ (seq n).1 r := by
        intro n hn; rcases hdec n with ⟨i, _, hpi, hi⟩
        rcases lt_trichotomy i r with hlt | rfl | hgt
        · rcases hM i hlt n (le_trans hM₁ hn) with ⟨⟨_, hge⟩, heq⟩
          rcases hi with ⟨_, hng⟩ | ⟨_, hd⟩
          · exact (hng hge).elim
          · omega
        · rcases hi with ⟨_, hng⟩ | ⟨_, hd⟩
          · exact (hng (heq_r n hn).2).elim
          · exact le_of_lt hd
        · exact le_of_eq (hpi r hgt).2
      rcases nat_nonincreasing_stabilizes (f := fun n => (seq n).1 r) hdig_r with ⟨M₂, hM₂, hdig_eq⟩
      refine ⟨M₂, fun j hj n hn => ?_⟩
      rcases lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hM j hlt n (le_trans hM₁ (le_trans hM₂ hn))
      · exact ⟨heq_r n (le_trans hM₂ hn), hdig_eq n hn⟩
  rcases hstab (m + 1) (le_refl _) with ⟨M, hM⟩; rcases hdec M with ⟨i, him, _, hi⟩
  rcases hM i (by omega) M (le_refl _) with ⟨⟨_, hge⟩, heq⟩
  rcases hi with ⟨_, hng⟩ | ⟨_, hd⟩
  · exact hng hge
  · omega
lemma exists_min_leLex {P Q : Baire → Prop} (S : Scale P) (m : ℕ)
    (hQP : ∀ x, Q x → P x) (hne : ∃ x, Q x) :
    ∃ x, Q x ∧ ∀ y, Q y → leLex S m x y := by
  have hne' : Set.Nonempty {a : {z // P z} | Q a.1} := by
    rcases hne with ⟨x, hx⟩; exact ⟨⟨x, hQP x hx⟩, hx⟩
  let a := (wf_ltLex S m).min {a : {z // P z} | Q a.1} hne'
  have ha : Q a.1 := (wf_ltLex S m).min_mem {a : {z // P z} | Q a.1} hne'
  refine ⟨a.1, ha, fun y hy => ?_⟩
  rcases leLex_total S m a.2 (hQP y hy) with hle | hge
  · exact hle
  · by_cases hxy : leLex S m a.1 y
    · exact hxy
    · exact ((wf_ltLex S m).not_lt_min {a : {z // P z} | Q a.1} (x := ⟨y, hQP y hy⟩) hy
        ((ltLex_iff S m (hQP y hy) a.2).mpr ⟨hge, hxy⟩)).elim

/-! #### 4.3. Definability of `leLex` / `ltLex` and Projection (`HasPiScale k →
  HasSigmaScale (k+1)`) -/
lemma lex_definable_aux {k : ℕ} (hk : 1 ≤ k) {P : Baire → Prop} (S : Scale P)
    {R S_ : ℕ → Baire → Baire → Prop}
    (hEq : ∀ m x y, P y → ((P x ∧ S.le m x y) ↔ R m x y) ∧ ((P x ∧ S.le m x y) ↔ S_ m x y)) :
    let R_lt (m : ℕ) (x y : Baire) : Prop := R m x y ∧ ¬ S_ m y x
    let S_lt (m : ℕ) (x y : Baire) : Prop := S_ m x y ∧ ¬ R m y x
    let R_lex (m : ℕ) (x y : Baire) : Prop :=
      R 0 x y ∧
        ((∃ i ≤ m, (∀ j < i, R j x y ∧ R j y x ∧ x j = y j) ∧
          (R_lt i x y ∨ (R i x y ∧ R i y x ∧ x i < y i))) ∨
         (∀ i ≤ m, R i x y ∧ R i y x ∧ x i = y i))
    let S_lex (m : ℕ) (x y : Baire) : Prop :=
      S_ 0 x y ∧
        ((∃ i ≤ m, (∀ j < i, S_ j x y ∧ S_ j y x ∧ x j = y j) ∧
          (S_lt i x y ∨ (S_ i x y ∧ S_ i y x ∧ x i < y i))) ∨
         (∀ i ≤ m, S_ i x y ∧ S_ i y x ∧ x i = y i))
    (∀ m x y, P y → ((P x ∧ leLex S m x y) ↔ R_lex m x y) ∧ ((P x ∧ leLex S m x y) ↔ S_lex m x y)) ∧
    (∀ m x y, P y → ((P x ∧ ltLex S m x y) ↔ (R_lex m x y ∧ ¬ S_lex m y x)) ∧
                    ((P x ∧ ltLex S m x y) ↔ (S_lex m x y ∧ ¬ R_lex m y x))) := by
  intro R_lt S_lt R_lex S_lex
  have h1 : ∀ m x y, P y →
      ((P x ∧ leLex S m x y) ↔ R_lex m x y) ∧ ((P x ∧ leLex S m x y) ↔ S_lex m x y) := by
    intro m x y hy
    have hlt_R : ∀ i, P x → (ltNorm S i x y ↔ R_lt i x y) := fun i hx => by
      dsimp [R_lt, ltNorm]; rw [← (hEq i x y hy).1, ← (hEq i y x hx).2]
      tauto
    have hlt_S : ∀ i, P x → (ltNorm S i x y ↔ S_lt i x y) := fun i hx => by
      dsimp [S_lt, ltNorm]; rw [← (hEq i x y hy).2, ← (hEq i y x hx).1]
      tauto
    have heq_R : ∀ i, P x → (eqNorm S i x y ↔ R i x y ∧ R i y x) := fun i hx => by
      dsimp [eqNorm]; rw [← (hEq i x y hy).1, ← (hEq i y x hx).1]; tauto
    have heq_S : ∀ i, P x → (eqNorm S i x y ↔ S_ i x y ∧ S_ i y x) := fun i hx => by
      dsimp [eqNorm]; rw [← (hEq i x y hy).2, ← (hEq i y x hx).2]; tauto
    constructor
    · constructor
      · rintro ⟨hx, hlex⟩
        have h0 : S.le 0 x y := by
          rcases leLex_refine S (Nat.zero_le m) hlex with ⟨i, hi0, _, hlt | ⟨heq, _⟩⟩ | heq
          · have : i = 0 := Nat.eq_zero_of_le_zero hi0; subst this; exact hlt.1
          · have : i = 0 := Nat.eq_zero_of_le_zero hi0; subst this; exact heq.1
          · exact (heq 0 (le_refl 0)).1.1
        refine ⟨(hEq 0 x y hy).1.mp ⟨hx, h0⟩, ?_⟩
        rcases hlex with ⟨i, him, hpi, hi⟩ | heq
        · left; refine ⟨i, him, fun j hj => ?_, ?_⟩
          · exact ⟨((heq_R j hx).mp (hpi j hj).1).1, ((heq_R j hx).mp (hpi j hj).1).2, (hpi j hj).2⟩
          · rcases hi with hlt | ⟨heq, hd⟩
            · exact Or.inl ((hlt_R i hx).mp hlt)
            · exact Or.inr ⟨((heq_R i hx).mp heq).1, ((heq_R i hx).mp heq).2, hd⟩
        · right; intro i hi
          exact ⟨((heq_R i hx).mp (heq i hi).1).1, ((heq_R i hx).mp (heq i hi).1).2, (heq i hi).2⟩
      · rintro ⟨hR0, hbody⟩; have hx : P x := ((hEq 0 x y hy).1.mpr hR0).1; refine ⟨hx, ?_⟩
        rcases hbody with ⟨i, him, hpi, hi⟩ | heq
        · left; refine ⟨i, him, fun j hj => ⟨(heq_R j hx).mpr ⟨(hpi j hj).1, (hpi j hj).2.1⟩,
            (hpi j hj).2.2⟩, ?_⟩
          rcases hi with hlt | ⟨h1, h2, hd⟩
          · exact Or.inl ((hlt_R i hx).mpr hlt)
          · exact Or.inr ⟨(heq_R i hx).mpr ⟨h1, h2⟩, hd⟩
        · right; intro i hi
          exact ⟨(heq_R i hx).mpr ⟨(heq i hi).1, (heq i hi).2.1⟩, (heq i hi).2.2⟩
    · constructor
      · rintro ⟨hx, hlex⟩
        have h0 : S.le 0 x y := by
          rcases leLex_refine S (Nat.zero_le m) hlex with ⟨i, hi0, _, hlt | ⟨heq, _⟩⟩ | heq
          · have : i = 0 := Nat.eq_zero_of_le_zero hi0; subst this; exact hlt.1
          · have : i = 0 := Nat.eq_zero_of_le_zero hi0; subst this; exact heq.1
          · exact (heq 0 (le_refl 0)).1.1
        refine ⟨(hEq 0 x y hy).2.mp ⟨hx, h0⟩, ?_⟩
        rcases hlex with ⟨i, him, hpi, hi⟩ | heq
        · left; refine ⟨i, him, fun j hj => ?_, ?_⟩
          · exact ⟨((heq_S j hx).mp (hpi j hj).1).1, ((heq_S j hx).mp (hpi j hj).1).2, (hpi j hj).2⟩
          · rcases hi with hlt | ⟨heq, hd⟩
            · exact Or.inl ((hlt_S i hx).mp hlt)
            · exact Or.inr ⟨((heq_S i hx).mp heq).1, ((heq_S i hx).mp heq).2, hd⟩
        · right; intro i hi
          exact ⟨((heq_S i hx).mp (heq i hi).1).1, ((heq_S i hx).mp (heq i hi).1).2, (heq i hi).2⟩
      · rintro ⟨hS0, hbody⟩; have hx : P x := ((hEq 0 x y hy).2.mpr hS0).1; refine ⟨hx, ?_⟩
        rcases hbody with ⟨i, him, hpi, hi⟩ | heq
        · left; refine ⟨i, him, fun j hj => ⟨(heq_S j hx).mpr ⟨(hpi j hj).1, (hpi j hj).2.1⟩,
            (hpi j hj).2.2⟩, ?_⟩
          rcases hi with hlt | ⟨h1, h2, hd⟩
          · exact Or.inl ((hlt_S i hx).mpr hlt)
          · exact Or.inr ⟨(heq_S i hx).mpr ⟨h1, h2⟩, hd⟩
        · right; intro i hi
          exact ⟨(heq_S i hx).mpr ⟨(heq i hi).1, (heq i hi).2.1⟩, (heq i hi).2.2⟩
  refine ⟨h1, fun m x y hy => ⟨?_, ?_⟩⟩
  · constructor
    · rintro ⟨hx, hlt⟩; rcases (ltLex_iff S m hx hy).mp hlt with ⟨hle, hnyx⟩
      exact ⟨(h1 m x y hy).1.mp ⟨hx, hle⟩, fun h => hnyx ((h1 m y x hx).2.mpr h).2⟩
    · rintro ⟨hR, hnS⟩; rcases (h1 m x y hy).1.mpr hR with ⟨hx, hle⟩
      exact ⟨hx, (ltLex_iff S m hx hy).mpr ⟨hle, fun hyx => hnS ((h1 m y x hx).2.mp ⟨hy, hyx⟩)⟩⟩
  · constructor
    · rintro ⟨hx, hlt⟩; rcases (ltLex_iff S m hx hy).mp hlt with ⟨hle, hnyx⟩
      exact ⟨(h1 m x y hy).2.mp ⟨hx, hle⟩, fun h => hnyx ((h1 m y x hx).1.mpr h).2⟩
    · rintro ⟨hS, hnR⟩; rcases (h1 m x y hy).2.mpr hS with ⟨hx, hle⟩
      exact ⟨hx, (ltLex_iff S m hx hy).mpr ⟨hle, fun hyx => hnR ((h1 m y x hx).1.mp ⟨hy, hyx⟩)⟩⟩
lemma lex_pi_complexity {k : ℕ} (hk : 1 ≤ k) {R S_ : ℕ → Baire → Baire → Prop}
    (hR : RPi k R) (hS : RSigma k S_) :
    let R_lt (m : ℕ) (x y : Baire) : Prop := R m x y ∧ ¬ S_ m y x
    let S_lt (m : ℕ) (x y : Baire) : Prop := S_ m x y ∧ ¬ R m y x
    let R_lex (m : ℕ) (x y : Baire) : Prop :=
      R 0 x y ∧
        ((∃ i ≤ m, (∀ j < i, R j x y ∧ R j y x ∧ x j = y j) ∧
          (R_lt i x y ∨ (R i x y ∧ R i y x ∧ x i < y i))) ∨
         (∀ i ≤ m, R i x y ∧ R i y x ∧ x i = y i))
    let S_lex (m : ℕ) (x y : Baire) : Prop :=
      S_ 0 x y ∧
        ((∃ i ≤ m, (∀ j < i, S_ j x y ∧ S_ j y x ∧ x j = y j) ∧
          (S_lt i x y ∨ (S_ i x y ∧ S_ i y x ∧ x i < y i))) ∨
         (∀ i ≤ m, S_ i x y ∧ S_ i y x ∧ x i = y i))
    RPi k R_lex ∧ RSigma k S_lex ∧
    RPi k (fun m x y => R_lex m x y ∧ ¬ S_lex m y x) ∧
    RSigma k (fun m x y => S_lex m x y ∧ ¬ R_lex m y x) := by
  intro R_lt S_lt R_lex S_lex
  have swapPi : ∀ {Q : ℕ → Baire → Baire → Prop}, RPi k Q →
      ∀ (im : ℕ), LPi k (fun v r => Q (v im) (r 1) (r 0)) := by
    intro Q hQ im
    have h1 := ((hQ.comp_update_real 0 2).comp_update_real 1 0).comp_update_real 2 1
    have hswap : LPi k (fun v r => Q (v 0) (r 1) (r 0)) := h1.iff_ext fun v r => by simp
    exact (hswap.comp_update_nat 0 im).iff_ext fun v r => by simp
  have swapSigma : ∀ {Q : ℕ → Baire → Baire → Prop}, RSigma k Q →
      ∀ (im : ℕ), LSigma k (fun v r => Q (v im) (r 1) (r 0)) := fun {Q} hQ im =>
    (swapPi (show RPi k (fun m x y => ¬ Q m x y) from hQ.not) im).not.iff_ext fun v r => by simp
  have atPi : ∀ {Q : ℕ → Baire → Baire → Prop}, RPi k Q →
      ∀ (im : ℕ), LPi k (fun v r => Q (v im) (r 0) (r 1)) := fun hQ im =>
    (hQ.comp_update_nat 0 im).iff_ext fun v r => by simp
  have atSigma : ∀ {Q : ℕ → Baire → Baire → Prop}, RSigma k Q →
      ∀ (im : ℕ), LSigma k (fun v r => Q (v im) (r 0) (r 1)) := fun hQ im =>
    (hQ.comp_update_nat 0 im).iff_ext fun v r => by simp
  have hR0 : LPi k (fun v r => R 0 (r 0) (r 1)) := by
    have h0 : LPi k (fun v _ => v 1 = 0) :=
      (LDelta1.of_arith ⟨.eq (.nvar 1) (.const 0), trivial, fun _ _ => Iff.rfl⟩).to_pi hk
    exact (LPi.exNat 1 (h0.and (atPi hR 1))).iff_ext fun v r => by simp
  have hS0 : LSigma k (fun v r => S_ 0 (r 0) (r 1)) := by
    have h0 : LSigma k (fun v _ => v 1 = 0) :=
      (LDelta1.of_arith ⟨.eq (.nvar 1) (.const 0), trivial, fun _ _ => Iff.rfl⟩).to_sigma hk
    exact (LSigma.exNat 1 (h0.and (atSigma hS 1))).iff_ext fun v r => by simp
  have hReq_pi : ∀ i,
    LPi k (fun v r => R (v i) (r 0) (r 1) ∧ R (v i) (r 1) (r 0) ∧ r 0 (v i) = r 1 (v i)) :=
    fun i => (atPi hR i).and ((swapPi hR i).and
      ((LDelta1.of_arith ⟨.eq (.app 0 (.nvar i)) (.app 1 (.nvar i)), trivial,
        fun _ _ => Iff.rfl⟩).to_pi hk))
  have hSeq_si : ∀ i,
    LSigma k (fun v r => S_ (v i) (r 0) (r 1) ∧ S_ (v i) (r 1) (r 0) ∧ r 0 (v i) = r 1 (v i)) :=
    fun i => (atSigma hS i).and ((swapSigma hS i).and
      ((LDelta1.of_arith ⟨.eq (.app 0 (.nvar i)) (.app 1 (.nvar i)), trivial,
        fun _ _ => Iff.rfl⟩).to_sigma hk))
  have hRlex : RPi k R_lex := by
    have hlt_i : LPi k (fun v r => R_lt (v 1) (r 0) (r 1)) := (atPi hR 1).and (swapSigma hS 1).not
    have hdig_lt : LPi k (fun v r => r 0 (v 1) < r 1 (v 1)) :=
      (LDelta1.of_arith ⟨LForm.lt (.app 0 (.nvar 1)) (.app 1 (.nvar 1)), trivial,
        fun v r => by simp [LEval]⟩).to_pi hk
    have hstep_i := hlt_i.or ((atPi hR 1).and ((swapPi hR 1).and hdig_lt))
    have hprev_j := LPi.allNat 2 (LPi.imp ((ldelta1_lt_nat 2 1).to_sigma hk) (hReq_pi 2))
    have hex_i := LPi.exNat 1 (((ldelta1_le_nat 1 0).to_pi hk).and (hprev_j.and hstep_i))
    have hall_i := LPi.allNat 1 (LPi.imp ((ldelta1_le_nat 1 0).to_sigma hk) (hReq_pi 1))
    refine (hR0.and (hex_i.or hall_i)).iff_ext fun v r => ?_; simp [R_lex]
  have hSlex : RSigma k S_lex := by
    have hlt_i : LSigma k (fun v r => S_lt (v 1) (r 0) (r 1)) :=
      (atSigma hS 1).and (swapPi hR 1).not
    have hdig_lt : LSigma k (fun v r => r 0 (v 1) < r 1 (v 1)) :=
      (LDelta1.of_arith ⟨LForm.lt (.app 0 (.nvar 1)) (.app 1 (.nvar 1)), trivial,
        fun v r => by simp [LEval]⟩).to_sigma hk
    have hstep_i := hlt_i.or ((atSigma hS 1).and ((swapSigma hS 1).and hdig_lt))
    have hprev_j := LSigma.allNat 2 (LSigma.imp ((ldelta1_lt_nat 2 1).to_pi hk) (hSeq_si 2))
    have hex_i := LSigma.exNat 1 (((ldelta1_le_nat 1 0).to_sigma hk).and (hprev_j.and hstep_i))
    have hall_i := LSigma.allNat 1 (LSigma.imp ((ldelta1_le_nat 1 0).to_pi hk) (hSeq_si 1))
    refine (hS0.and (hex_i.or hall_i)).iff_ext fun v r => ?_; simp [S_lex]
  exact ⟨hRlex, hSlex, hRlex.and (swapSigma hSlex 0).not, hSlex.and (swapPi hRlex 0).not⟩
lemma hasPiScale_proj_sigmaScale {k : ℕ} (hk : 1 ≤ k) {P : Baire → Prop}
    (hP : UPi k P) (hSc : HasPiScale k P) :
    HasSigmaScale (k + 1) (fun x => ∃ y : Baire, P (interleave x y)) := by
  let Q (x : Baire) : Prop := ∃ y : Baire, P (interleave x y)
  rcases hSc with ⟨S, R, S_, hR, hS_, hEq⟩; have hlex_eq := lex_definable_aux hk S hEq
  have hlex_cx := lex_pi_complexity hk hR hS_
  set R_lt : ℕ → Baire → Baire → Prop := fun m x y => R m x y ∧ ¬ S_ m y x
  set S_lt : ℕ → Baire → Baire → Prop := fun m x y => S_ m x y ∧ ¬ R m y x
  set R_lex : ℕ → Baire → Baire → Prop := fun m x y =>
    R 0 x y ∧
      ((∃ i ≤ m, (∀ j < i, R j x y ∧ R j y x ∧ x j = y j) ∧
        (R_lt i x y ∨ (R i x y ∧ R i y x ∧ x i < y i))) ∨
       (∀ i ≤ m, R i x y ∧ R i y x ∧ x i = y i))
  set S_lex : ℕ → Baire → Baire → Prop := fun m x y =>
    S_ 0 x y ∧
      ((∃ i ≤ m, (∀ j < i, S_ j x y ∧ S_ j y x ∧ x j = y j) ∧
        (S_lt i x y ∨ (S_ i x y ∧ S_ i y x ∧ x i < y i))) ∨
       (∀ i ≤ m, S_ i x y ∧ S_ i y x ∧ x i = y i))
  set S_lex_lt : ℕ → Baire → Baire → Prop := fun m x y => S_lex m x y ∧ ¬ R_lex m y x
  let leQ (m : ℕ) (x₁ x₂ : Baire) : Prop :=
    ∃ y₁, P (interleave x₁ y₁) ∧ ∀ y₂, P (interleave x₂ y₂) →
      leLex S m (interleave x₁ y₁) (interleave x₂ y₂)
  have hminQ : ∀ m x, Q x → ∃ y, P (interleave x y) ∧
      ∀ y', P (interleave x y') → leLex S m (interleave x y) (interleave x y') := by
    intro m x hx
    rcases exists_min_leLex S m (Q := fun z => P z ∧ evenB z = x) (fun _ h => h.1)
      (by rcases hx with ⟨y, hy⟩; exact ⟨interleave x y, hy, evenB_interleave x y⟩)
      with ⟨z, ⟨hzP, hze⟩, hmin⟩
    refine ⟨oddB z, ?_, fun y' hy' => ?_⟩
    · rwa [← hze, interleave_evenB_oddB]
    · have hz' : interleave x (oddB z) = z := by rw [← hze, interleave_evenB_oddB]
      rw [hz']; exact hmin (interleave x y') ⟨hy', evenB_interleave x y'⟩
  have htotal : ∀ m x₁ x₂, Q x₁ → Q x₂ → leQ m x₁ x₂ ∨ leQ m x₂ x₁ := by
    intro m x₁ x₂ h1 h2; rcases hminQ m x₁ h1 with ⟨y₁, hy₁, hm₁⟩
    rcases hminQ m x₂ h2 with ⟨y₂, hy₂, hm₂⟩
    rcases leLex_total S m hy₁ hy₂ with h | h
    · exact Or.inl ⟨y₁, hy₁, fun y₂' hy₂' => leLex_trans S m hy₁ hy₂ hy₂' h (hm₂ y₂' hy₂')⟩
    · exact Or.inr ⟨y₂, hy₂, fun y₁' hy₁' => leLex_trans S m hy₂ hy₁ hy₁' h (hm₁ y₁' hy₁')⟩
  have htrans : ∀ m x₁ x₂ x₃, Q x₁ → Q x₂ → Q x₃ → leQ m x₁ x₂ → leQ m x₂ x₃ → leQ m x₁ x₃ := by
    rintro m x₁ x₂ x₃ _ _ _ ⟨y₁, hy₁, h12⟩ ⟨y₂, hy₂, h23⟩
    exact ⟨y₁, hy₁, fun y₃ hy₃ => leLex_trans S m hy₁ hy₂ hy₃ (h12 y₂ hy₂) (h23 y₃ hy₃)⟩
  have hwfQ : ∀ m, WellFounded (fun a b : {z // Q z} => leQ m a.1 b.1 ∧ ¬ leQ m b.1 a.1) := by
    intro m
    let pick : {z // Q z} → {z // P z} := fun a =>
      let y := Classical.choose (hminQ m a.1 a.2)
      ⟨interleave a.1 y, (Classical.choose_spec (hminQ m a.1 a.2)).1⟩
    refine Subrelation.wf (fun {a b} hab => ?_) (InvImage.wf pick (wf_ltLex S m))
    have ha_min := (Classical.choose_spec (hminQ m a.1 a.2)).2
    have hb_min := (Classical.choose_spec (hminQ m b.1 b.2)).2; rcases hab.1 with ⟨y₁, hy₁, h12⟩
    have hle : leLex S m (pick a).1 (pick b).1 :=
      leLex_trans S m (pick a).2 hy₁ (pick b).2 (ha_min y₁ hy₁) (h12 _ (pick b).2)
    have hnle : ¬ leLex S m (pick b).1 (pick a).1 := fun hba =>
      hab.2 ⟨_, (pick b).2,
        fun y' hy' => leLex_trans S m (pick b).2 (pick a).2 hy' hba (ha_min y' hy')⟩
    exact (ltLex_iff S m (pick a).2 (pick b).2).mpr ⟨hle, hnle⟩
  have hlimit : ∀ (xs : ℕ → Baire) (x : Baire),
      (∀ i, Q (xs i)) →
      (∀ r, ∃ N, ∀ i ≥ N, xs i r = x r) →
      (∀ m, ∃ N, ∀ i ≥ N, ∀ j ≥ N, leQ m (xs i) (xs j)) →
      Q x ∧ ∀ m N, (∀ i ≥ N, ∀ j ≥ N, leQ m (xs i) (xs j)) → leQ m x (xs N) := by
    intro xs x hQxs hconv hstab
    choose ys hysP hysMin using fun i => hminQ i (xs i) (hQxs i)
    let zs : ℕ → Baire := fun i => interleave (xs i) (ys i)
    have hz_stab_lex : ∀ m N, (∀ i ≥ N, ∀ j ≥ N, leQ m (xs i) (xs j)) →
        ∀ i ≥ max m N, ∀ j ≥ max m N, leLex S m (zs i) (zs j) := by
      intro m N hN i hi j hj
      rcases hN i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj) with ⟨y₁, hy₁,
        h12⟩
      have hmi : leLex S m (zs i) (interleave (xs i) y₁) :=
        leLex_refine S (le_trans (le_max_left _ _) hi) (hysMin i y₁ hy₁)
      exact leLex_trans S m (hysP i) hy₁ (hysP j) hmi (h12 (ys j) (hysP j))
    have hz_eq_all : ∀ m, ∃ M, ∀ i ≥ M, ∀ j ≥ M, eqNorm S m (zs i) (zs j) ∧ zs i m = zs j m := by
      intro m; rcases hstab m with ⟨N, hN⟩
      refine ⟨max m N, fun i hi j hj => ?_⟩; have h1 := hz_stab_lex m N hN i hi j hj
      have h2 := hz_stab_lex m N hN j hj i hi
      rcases ltLex_trichot S m (hysP i) (hysP j) with hlt | heq | hgt
      · exact ((ltLex_iff S m (hysP i) (hysP j)).mp hlt).2 h2 |>.elim
      · exact heq m (le_refl m)
      · exact ((ltLex_iff S m (hysP j) (hysP i)).mp hgt).2 h1 |>.elim
    let zLim : Baire := fun r => zs (Classical.choose (hz_eq_all r)) r
    have hz_conv : ∀ r, ∃ M, ∀ i ≥ M, zs i r = zLim r := fun r =>
      ⟨Classical.choose (hz_eq_all r), fun i hi =>
        (Classical.choose_spec (hz_eq_all r) i hi _ (le_refl _)).2⟩
    have hz_norm : ∀ m, ∃ M, ∀ i ≥ M, ∀ j ≥ M, S.le m (zs i) (zs j) := fun m =>
      ⟨Classical.choose (hz_eq_all m), fun i hi j hj =>
        (Classical.choose_spec (hz_eq_all m) i hi j hj).1.1⟩
    rcases S.limit zs zLim hysP hz_conv hz_norm with ⟨hzLimP, hzLimLe⟩
    have heven : evenB zLim = x := by
      funext r
      rcases hz_conv (2 * r) with ⟨M₁, h1⟩; rcases hconv r with ⟨M₂, h2⟩
      let i := max M₁ M₂; have h1' := h1 i (le_max_left _ _)
      have h2' := h2 i (le_max_right _ _); change zLim (2 * r) = x r
      rw [← h1']; simpa [zs, interleave] using h2'
    have hQx : Q x := ⟨oddB zLim, by rwa [← heven, interleave_evenB_oddB]⟩
    refine ⟨hQx, fun m N hN => ?_⟩; let M := max m N
    have hle_zM : ∀ r ≤ m, S.le r zLim (zs M) ∧ zLim r = zs M r := by
      intro r hr
      have hstab_r : ∀ i ≥ M, ∀ j ≥ M, S.le r (zs i) (zs j) ∧ zs i r = zs j r := by
        intro i hi j hj; have h1 := hz_stab_lex m N hN i hi j hj
        have h2 := hz_stab_lex m N hN j hj i hi
        rcases ltLex_trichot S m (hysP i) (hysP j) with hlt | heq | hgt
        · exact ((ltLex_iff S m (hysP i) (hysP j)).mp hlt).2 h2 |>.elim
        · exact ⟨(heq r hr).1.1, (heq r hr).2⟩
        · exact ((ltLex_iff S m (hysP j) (hysP i)).mp hgt).2 h1 |>.elim
      have h1 := hzLimLe r M (fun i hi j hj => (hstab_r i hi j hj).1)
      have h2 : zLim r = zs M r := by
        rcases hz_conv r with ⟨K, hK⟩; have h3 := hK (max K M) (le_max_left _ _)
        have h4 := (hstab_r (max K M) (le_max_right _ _) M (le_refl _)).2; exact h3.symm.trans h4
      exact ⟨h1, h2⟩
    have hlex_zM : leLex S m zLim (zs M) := by
      by_cases hall : ∀ r ≤ m, S.le r (zs M) zLim
      · exact Or.inr fun r hr => ⟨⟨(hle_zM r hr).1, hall r hr⟩, (hle_zM r hr).2⟩
      · have hex : ∃ r, r ≤ m ∧ ¬ S.le r (zs M) zLim := by
          rw [not_forall] at hall; rcases hall with ⟨r, hr⟩
          rw [Classical.not_imp] at hr; exact ⟨r, hr⟩
        let r₀ := Nat.find hex; rcases Nat.find_spec hex with ⟨hr₀, hnr₀⟩
        refine Or.inl ⟨r₀, hr₀, fun j hj => ?_, Or.inl ⟨(hle_zM r₀ hr₀).1, hnr₀⟩⟩
        have hge : S.le j (zs M) zLim := by
          by_contra hnj; exact Nat.find_min hex hj ⟨le_trans (le_of_lt hj) hr₀, hnj⟩
        exact ⟨⟨(hle_zM j (le_trans (le_of_lt hj) hr₀)).1, hge⟩,
               (hle_zM j (le_trans (le_of_lt hj) hr₀)).2⟩
    refine ⟨oddB zLim, by rwa [← heven, interleave_evenB_oddB], fun y₂ hy₂ => ?_⟩
    rw [← heven, interleave_evenB_oddB]
    rcases hN M (le_max_right m N) N (le_refl N) with ⟨y₁, hy₁, h12⟩
    have hMz : leLex S m (zs M) (interleave (xs M) y₁) :=
      leLex_refine S (le_max_left m N) (hysMin M y₁ hy₁)
    exact leLex_trans S m hzLimP (hysP M) hy₂ hlex_zM
      (leLex_trans S m (hysP M) hy₁ hy₂ hMz (h12 y₂ hy₂))
  let SQ : Scale Q := ⟨leQ, htotal, htrans, hwfQ, hlimit⟩
  let R'_le (m : ℕ) (x₁ x₂ : Baire) : Prop :=
    ∃ y₁ : Baire, P (interleave x₁ y₁) ∧ ∀ y₂ : Baire,
      ¬ S_lex_lt m (interleave x₂ y₂) (interleave x₁ y₁)
  let S'_le (m : ℕ) (x₁ x₂ : Baire) : Prop :=
    ∀ y₂ : Baire, ¬ P (interleave x₂ y₂) ∨ ∃ y₁ : Baire,
      S_lex m (interleave x₁ y₁) (interleave x₂ y₂)
  have hR'_cx : RSigma (k + 1) R'_le := by
    have hP_int : LPi k (fun _ r => P (interleave (r 0) (r 2))) :=
      (hP.comp_interleave hk 0 0 2).iff_ext fun v r => by simp
    have hnotS : LPi k (fun v r =>
      ¬ S_lex_lt (v 0) (interleave (r 1) (r 3)) (interleave (r 0) (r 2))) := by
      have h0 : LSigma k (fun v r => S_lex_lt (v 0) (r 0) (r 1)) := hlex_cx.2.2.2
      have h1 : LSigma k (fun v r => S_lex_lt (v 0) (r 4) (r 5)) :=
        ((h0.comp_update_real 0 4).comp_update_real 1 5).iff_ext fun v r => by simp
      have h2 := ((h1.comp_interleave hk 4 1 3).comp_interleave hk 5 0 2).not
      exact h2.iff_ext fun v r => by simp
    obtain ⟨k', hk'⟩ := exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hall2' : LPi k (fun v r => ∀ y₂,
      ¬ S_lex_lt (v 0) (interleave (r 1) y₂) (interleave (r 0) (r 2))) := by
      subst hk'
      exact (LPi.contract_allReal 3 hnotS).iff_ext fun v r => by
        simp [uNe (by omega : 0 ≠ 3), uNe (by omega : 2 ≠ 3)]
    exact (LSigma.exReal 2 (hP_int.and hall2')).iff_ext fun v r => by
      simp [R'_le]
  have hS'_cx : RPi (k + 1) S'_le := by
    have hnotP : LSigma k (fun _ r => ¬ P (interleave (r 1) (r 3))) :=
      ((hP.comp_interleave hk 0 1 3).not).iff_ext fun v r => by simp
    have hS_int : LSigma k (fun v r =>
      S_lex (v 0) (interleave (r 0) (r 2)) (interleave (r 1) (r 3))) := by
      have h0 : LSigma k (fun v r => S_lex (v 0) (r 0) (r 1)) := hlex_cx.2.1
      have h1 : LSigma k (fun v r => S_lex (v 0) (r 4) (r 5)) :=
        ((h0.comp_update_real 0 4).comp_update_real 1 5).iff_ext fun v r => by simp
      exact ((h1.comp_interleave hk 4 0 2).comp_interleave hk 5 1 3).iff_ext fun v r => by simp
    obtain ⟨k', hk'⟩ := exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hex1 : LSigma k (fun v r => ∃ y₁,
      S_lex (v 0) (interleave (r 0) y₁) (interleave (r 1) (r 3))) := by
      subst hk'
      exact (LSigma.contract_exReal 2 0 hS_int).iff_ext fun v r => by
        simp [uNe (by omega : 0 ≠ 2), uNe (by omega : 3 ≠ 2)]
    exact (LPi.allReal 3 (hnotP.or hex1)).iff_ext fun v r => by
      simp [S'_le]
  refine ⟨SQ, R'_le, S'_le, hR'_cx, hS'_cx, fun m x₁ x₂ hx₂ => ⟨?_, ?_⟩⟩
  · constructor
    · rintro ⟨_, y₁, hy₁, h12⟩; refine ⟨y₁, hy₁, fun y₂ hlt => ?_⟩
      rcases (hlex_eq.2 m _ _ hy₁).2.mpr hlt with ⟨hy₂, hlt'⟩
      exact ((ltLex_iff S m hy₂ hy₁).mp hlt').2 (h12 y₂ hy₂)
    · rintro ⟨y₁, hy₁, hall⟩; refine ⟨⟨y₁, hy₁⟩, y₁, hy₁, fun y₂ hy₂ => ?_⟩
      rcases leLex_total S m hy₁ hy₂ with h | h
      · exact h
      · by_contra hn
        exact hall y₂ ((hlex_eq.2 m _ _ hy₁).2.mp ⟨hy₂, (ltLex_iff S m hy₂ hy₁).mpr ⟨h, hn⟩⟩)
  · constructor
    · rintro ⟨_, y₁, hy₁, h12⟩ y₂
      by_cases hy₂ : P (interleave x₂ y₂)
      · exact Or.inr ⟨y₁, (hlex_eq.1 m _ _ hy₂).2.mp ⟨hy₁, h12 y₂ hy₂⟩⟩
      · exact Or.inl hy₂
    · intro hall; rcases hminQ m x₂ hx₂ with ⟨y₂, hy₂, hmin₂⟩
      rcases hall y₂ with hnp | ⟨y₁, hS1⟩
      · exact (hnp hy₂).elim
      · rcases (hlex_eq.1 m _ _ hy₂).2.mpr hS1 with ⟨hy₁, hle12⟩
        exact ⟨⟨y₁, hy₁⟩, y₁, hy₁,
          fun y₂' hy₂' => leLex_trans S m hy₁ hy₂ hy₂' hle12 (hmin₂ y₂' hy₂')⟩

/-! #### 4.4. Game helpers, Moschovakis Second Periodicity (`HasSigmaScale 2n → HasPiScale (2n+1)`),
and Projective Basis Theorem -/
def playIP (σ : Strategy) (b : Baire) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let prev := playIP σ b r
    prev ++ [σ prev, b r]
def playI (σ : Strategy) (b : Baire) : Baire :=
  fun r => σ (playIP σ b r)
def playIIP (τ : Strategy) (a : Baire) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let prev := playIIP τ a r
    prev ++ [a r, τ (prev ++ [a r])]
def playII (τ : Strategy) (a : Baire) : Baire :=
  fun r => τ (playIIP τ a r ++ [a r])
lemma playAgainstIPrefix_length (σ : Strategy) (b : Baire) (r : ℕ) :
    (playIP σ b r).length = 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [playIP, ih]; omega
lemma playIIP_len (τ : Strategy) (a : Baire) (r : ℕ) :
    (playIIP τ a r).length = 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [playIIP, ih]; omega
lemma isWinningI_iff (A : Set Baire) (σ : Strategy) :
    IsWinningI A σ ↔ ∀ b : Baire, interleave (playI σ b) b ∈ A := by
  constructor
  · intro hσ b; let τ : Strategy := fun hist => b (hist.length / 2)
    have hpref : ∀ r, playPrefix σ τ (2 * r) = playIP σ b r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        have hlen := playAgainstIPrefix_length σ b r
        have h1 : playPrefix σ τ (2 * r + 1) = playIP σ b r ++ [σ (playIP σ b r)] := by
          rw [playPrefix, ih]; simp
        have h2 : playPrefix σ τ (2 * r + 2) =
            playIP σ b r ++ [σ (playIP σ b r), b r] := by
          rw [playPrefix, h1]; have hmod : ¬ (2 * r + 1) % 2 = 0 := by omega
          simp [τ, hlen, append_assoc, show (2 * r + 1) / 2 = r by omega]
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, h2]; rfl
    have heq : play σ τ = interleave (playI σ b) b := by
      funext n
      by_cases hn : n % 2 = 0
      · have hn' : n = 2 * (n / 2) := by omega
        dsimp [play, interleave, playI]; rw [if_pos hn, hn', playPrefix, hpref (n / 2)]
        simp [List.getLastD_eq_getLast?]
      · have hn' : n = 2 * (n / 2) + 1 := by omega
        have hlen := playAgainstIPrefix_length σ b (n / 2); dsimp [play, interleave]
        rw [if_neg hn, hn', playPrefix, playPrefix, hpref (n / 2)]
        have hmod : ¬ (2 * (n / 2) + 1) % 2 = 0 := by omega
        simp [τ, hlen, List.getLastD_eq_getLast?]
    rw [← heq]; exact hσ τ
  · intro hb τ; let b : Baire := oddB (play σ τ)
    have hpref : ∀ r, playPrefix σ τ (2 * r) = playIP σ b r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        have h1 : playPrefix σ τ (2 * r + 1) = playIP σ b r ++ [σ (playIP σ b r)] := by
          rw [playPrefix, ih]; simp
        have hb_r : b r = τ (playPrefix σ τ (2 * r + 1)) := by
          dsimp [b, oddB, play]; rw [playPrefix]; simp [List.getLastD_eq_getLast?]
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, playPrefix, ← hb_r, h1]
        have hmod : ¬ (2 * r + 1) % 2 = 0 := by omega
        simp [playIP, append_assoc]
    have heq : play σ τ = interleave (playI σ b) b := by
      funext n
      by_cases hn : n % 2 = 0
      · have hn' : n = 2 * (n / 2) := by omega
        dsimp [play, interleave, playI]; rw [if_pos hn, hn', playPrefix, hpref (n / 2)]
        simp [List.getLastD_eq_getLast?]
      · have hn' : n = 2 * (n / 2) + 1 := by omega
        simp [interleave, hn, b, oddB, ← hn']
    rw [heq]; exact hb b
lemma isWinningII_iff (A : Set Baire) (τ : Strategy) :
    IsWinningII A τ ↔ ∀ a : Baire, interleave a (playII τ a) ∉ A := by
  constructor
  · intro hτ a; let σ : Strategy := fun hist => a (hist.length / 2)
    have hpref : ∀ r, playPrefix σ τ (2 * r) = playIIP τ a r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        have hlen := playIIP_len τ a r
        have h1 : playPrefix σ τ (2 * r + 1) = playIIP τ a r ++ [a r] := by
          rw [playPrefix, ih]; simp [σ, hlen]
        have h2 : playPrefix σ τ (2 * r + 2) =
            playIIP τ a r ++ [a r, τ (playIIP τ a r ++ [a r])] := by
          rw [playPrefix, h1]; have hmod : ¬ (2 * r + 1) % 2 = 0 := by omega
          simp [append_assoc]
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, h2]; rfl
    have heq : play σ τ = interleave a (playII τ a) := by
      funext n
      by_cases hn : n % 2 = 0
      · have hn' : n = 2 * (n / 2) := by omega
        have hlen := playIIP_len τ a (n / 2); dsimp [play, interleave]
        rw [if_pos hn, hn', playPrefix, hpref (n / 2)]; simp [σ, hlen, List.getLastD_eq_getLast?]
      · have hn' : n = 2 * (n / 2) + 1 := by omega
        have hlen := playIIP_len τ a (n / 2); dsimp [play, interleave, playII]
        rw [if_neg hn, hn', playPrefix, playPrefix, hpref (n / 2)]
        have hmod : ¬ (2 * (n / 2) + 1) % 2 = 0 := by omega
        simp [σ, hlen, List.getLastD_eq_getLast?, show (2 * (n / 2) + 1) / 2 = n / 2 by omega]
    rw [← heq]; exact hτ σ
  · intro ha σ; let a : Baire := evenB (play σ τ)
    have hpref : ∀ r, playPrefix σ τ (2 * r) = playIIP τ a r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        have ha_r : a r = σ (playPrefix σ τ (2 * r)) := by
          dsimp [a, evenB, play]; rw [playPrefix]; simp [List.getLastD_eq_getLast?]
        have h1 : playPrefix σ τ (2 * r + 1) = playIIP τ a r ++ [a r] := by
          rw [playPrefix, ← ha_r, ih]; simp
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, playPrefix, h1]
        have hmod : ¬ (2 * r + 1) % 2 = 0 := by omega
        simp [playIIP, append_assoc]
    have heq : play σ τ = interleave a (playII τ a) := by
      funext n
      by_cases hn : n % 2 = 0
      · have hn' : n = 2 * (n / 2) := by omega
        simp [interleave, hn, a, evenB, ← hn']
      · have hn' : n = 2 * (n / 2) + 1 := by omega
        have ha_r : a (n / 2) = σ (playPrefix σ τ (2 * (n / 2))) := by
          dsimp [a, evenB, play]; rw [playPrefix]; simp [List.getLastD_eq_getLast?]
        dsimp [play, interleave, playII]
        rw [if_neg hn, hn', playPrefix, playPrefix, ← ha_r, hpref (n / 2)]
        have hmod : ¬ (2 * (n / 2) + 1) % 2 = 0 := by omega
        simp [List.getLastD_eq_getLast?, show (2 * (n / 2) + 1) / 2 = n / 2 by omega]
    rw [heq]; exact ha a
def encodeRev (l : List ℕ) : ℕ := encL l.reverse
lemma encodeRev_append_singleton (l : List ℕ) (c : ℕ) :
    encodeRev (l ++ [c]) = cPair c (encodeRev l) + 1 := by
  simp [encodeRev, encL]
def decStrat (s : Baire) : Strategy := fun hist => s (encodeRev hist)
def encodeStrategy (σ : Strategy) : Baire := fun n => σ (decL n).reverse
lemma decodeStrategy_encodeStrategy (σ : Strategy) : decStrat (encodeStrategy σ) = σ := by
  funext hist
  simp [decStrat, encodeStrategy, encodeRev, decL_encL]
def IsPlayTraceI (s b a h : Baire) : Prop :=
  h 0 = 0 ∧ ∀ r : ℕ,
    a r = s (h (2 * r)) ∧
    h (2 * r + 1) = cPair (a r) (h (2 * r)) + 1 ∧
    h (2 * r + 2) = cPair (b r) (h (2 * r + 1)) + 1
def IsPlayTraceII (t a b h : Baire) : Prop :=
  h 0 = 0 ∧ ∀ r : ℕ,
    h (2 * r + 1) = cPair (a r) (h (2 * r)) + 1 ∧
    b r = t (h (2 * r + 1)) ∧
    h (2 * r + 2) = cPair (b r) (h (2 * r + 1)) + 1
lemma playTraceI_exists (s b : Baire) :
    ∃ h : Baire, IsPlayTraceI s b (playI (decStrat s) b) h := by
  let h : Baire := fun n =>
    if n % 2 = 0 then encodeRev (playIP (decStrat s) b (n / 2))
    else encodeRev (playIP (decStrat s) b (n / 2) ++
      [playI (decStrat s) b (n / 2)])
  refine ⟨h, by simp [h, playIP, encodeRev, encL], fun r => ?_⟩
  have hev0 : h (2 * r) = encodeRev (playIP (decStrat s) b r) := by simp [h]
  have hodd : h (2 * r + 1) = encodeRev (playIP (decStrat s) b r ++
      [playI (decStrat s) b r]) := by
    have hm : ¬ (2 * r + 1) % 2 = 0 := by omega
    have hd : (2 * r + 1) / 2 = r := by omega
    simp [h, hd]
  have hev2 : h (2 * r + 2) = encodeRev (playIP (decStrat s) b (r + 1)) := by
    have hm : (2 * r + 2) % 2 = 0 := by omega
    have hd : (2 * r + 2) / 2 = r + 1 := by omega
    simp [h, hm, hd]
  refine ⟨by rw [hev0]; rfl, ?_, ?_⟩
  · rw [hodd, hev0, encodeRev_append_singleton]
  · rw [hev2, hodd, playIP, show playIP (decStrat s) b r ++
        [decStrat s (playIP (decStrat s) b r), b r] =
        (playIP (decStrat s) b r ++ [playI (decStrat s) b r]) ++ [b r]
        by simp [playI, append_assoc], encodeRev_append_singleton]
lemma playTraceI_unique {s b a h : Baire} (ht : IsPlayTraceI s b a h) :
    a = playI (decStrat s) b := by
  have hboth : ∀ r, h (2 * r) = encodeRev (playIP (decStrat s) b r) ∧
      a r = playI (decStrat s) b r := by
    intro r
    induction r with
    | zero =>
      have h0 : h 0 = encodeRev (playIP (decStrat s) b 0) := by
        simpa [playIP, encodeRev, encL] using ht.1
      refine ⟨h0, ?_⟩; rw [(ht.2 0).1, h0]; rfl
    | succ r ih =>
      rcases ht.2 r with ⟨ha_r, h1, h2⟩
      have h2' : h (2 * (r + 1)) = encodeRev (playIP (decStrat s) b (r + 1)) := by
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, h2, h1, ih.1, ih.2, playIP,
          show playIP (decStrat s) b r ++
            [decStrat s (playIP (decStrat s) b r), b r] =
            (playIP (decStrat s) b r ++ [playI (decStrat s) b r]) ++ [b r]
            by simp [playI, append_assoc],
          encodeRev_append_singleton, encodeRev_append_singleton]
      exact ⟨h2', by rw [(ht.2 (r + 1)).1, h2']; rfl⟩
  funext r; exact (hboth r).2
lemma playTraceII_exists (t a : Baire) :
    ∃ h : Baire, IsPlayTraceII t a (playII (decStrat t) a) h := by
  let h : Baire := fun n =>
    if n % 2 = 0 then encodeRev (playIIP (decStrat t) a (n / 2))
    else encodeRev (playIIP (decStrat t) a (n / 2) ++ [a (n / 2)])
  refine ⟨h, by simp [h, playIIP, encodeRev, encL], fun r => ?_⟩
  have hev0 : h (2 * r) = encodeRev (playIIP (decStrat t) a r) := by simp [h]
  have hodd : h (2 * r + 1) = encodeRev (playIIP (decStrat t) a r ++ [a r]) := by
    have hm : ¬ (2 * r + 1) % 2 = 0 := by omega
    have hd : (2 * r + 1) / 2 = r := by omega
    simp [h, hd]
  have hev2 : h (2 * r + 2) = encodeRev (playIIP (decStrat t) a (r + 1)) := by
    have hm : (2 * r + 2) % 2 = 0 := by omega
    have hd : (2 * r + 2) / 2 = r + 1 := by omega
    simp [h, hm, hd]
  refine ⟨by rw [hodd, hev0, encodeRev_append_singleton], by rw [hodd]; rfl, ?_⟩
  rw [hev2, hodd, playIIP, show playIIP (decStrat t) a r ++
      [a r, decStrat t (playIIP (decStrat t) a r ++ [a r])] =
      (playIIP (decStrat t) a r ++ [a r]) ++ [playII (decStrat t) a r]
      by simp [playII, append_assoc], encodeRev_append_singleton]
lemma playTraceII_unique {t a b h : Baire} (ht : IsPlayTraceII t a b h) :
    b = playII (decStrat t) a := by
  have hboth : ∀ r, h (2 * r) = encodeRev (playIIP (decStrat t) a r) ∧
      b r = playII (decStrat t) a r := by
    intro r
    induction r with
    | zero =>
      have h0 : h 0 = encodeRev (playIIP (decStrat t) a 0) := by
        simpa [playIIP, encodeRev, encL] using ht.1
      rcases ht.2 0 with ⟨h1, hb0, _⟩
      have h1' : h 1 = encodeRev (playIIP (decStrat t) a 0 ++ [a 0]) := by
        simpa [h0, encodeRev_append_singleton] using h1
      exact ⟨h0, by rw [hb0, h1']; rfl⟩
    | succ r ih =>
      rcases ht.2 r with ⟨h1, hb_r, h2⟩
      have h2' : h (2 * (r + 1)) = encodeRev (playIIP (decStrat t) a (r + 1)) := by
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, h2, h1, ih.1, ih.2, playIIP,
          show playIIP (decStrat t) a r ++
            [a r, decStrat t (playIIP (decStrat t) a r ++ [a r])] =
            (playIIP (decStrat t) a r ++ [a r]) ++ [playII (decStrat t) a r]
            by simp [playII, append_assoc],
          encodeRev_append_singleton, encodeRev_append_singleton]
      rcases ht.2 (r + 1) with ⟨h1s, hbs, _⟩
      have h1s' : h (2 * (r + 1) + 1) =
          encodeRev (playIIP (decStrat t) a (r + 1) ++ [a (r + 1)]) := by
        rw [h1s, h2', encodeRev_append_singleton]
      exact ⟨h2', by rw [hbs, h1s']; rfl⟩
  funext r; exact (hboth r).2
lemma isPlayTraceI_arith (js jb ja jh : ℕ) :
    LSigma 0 (fun _ r => IsPlayTraceI (r js) (r jb) (r ja) (r jh)) := by
  let t2r : LTerm := .add (.nvar 0) (.nvar 0); let t2r1 : LTerm := .add t2r (.const 1)
  let t2r2 : LTerm := .add t2r (.const 2)
  let φ : LForm :=
    .and (.eq (.app jh (.const 0)) (.const 0))
      (.allNat 0
        (.and (.eq (.app ja (.nvar 0)) (.app js (.app jh t2r)))
          (.and (.exNat 1 (.and (cPF (.app ja (.nvar 0)) (.app jh t2r) (.nvar 1))
                  (.eq (.app jh t2r1) (.add (.nvar 1) (.const 1)))))
                (.exNat 1 (.and (cPF (.app jb (.nvar 0)) (.app jh t2r1) (.nvar 1))
                  (.eq (.app jh t2r2) (.add (.nvar 1) (.const 1))))))))
  refine ⟨φ, by simp [φ, IsSigmaForm, LForm.isArith, ar_cPF], fun v r => ?_⟩
  simp only [φ, IsPlayTraceI, LSat, LEval, lsat_cPF, t2r, t2r1, t2r2,
    uNe (by omega : 0 ≠ 1), update_self]
  refine and_congr Iff.rfl (forall_congr' fun n => ?_); rw [show n + n = 2 * n by omega]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · exact ⟨fun h => ⟨cPair (r ja n) (r jh (2 * n)), rfl, h⟩, fun ⟨z, hz1, hz2⟩ => by rw [hz2, hz1]⟩
  · exact ⟨fun h => ⟨cPair (r jb n) (r jh (2 * n + 1)), rfl, h⟩, fun ⟨z, hz1, hz2⟩ => by rw [hz2,
    hz1]⟩
lemma isPlayTraceII_arith (jt ja jb jh : ℕ) :
    LSigma 0 (fun _ r => IsPlayTraceII (r jt) (r ja) (r jb) (r jh)) := by
  let t2r : LTerm := .add (.nvar 0) (.nvar 0); let t2r1 : LTerm := .add t2r (.const 1)
  let t2r2 : LTerm := .add t2r (.const 2)
  let φ : LForm :=
    .and (.eq (.app jh (.const 0)) (.const 0))
      (.allNat 0
        (.and (.exNat 1 (.and (cPF (.app ja (.nvar 0)) (.app jh t2r) (.nvar 1))
                (.eq (.app jh t2r1) (.add (.nvar 1) (.const 1)))))
          (.and (.eq (.app jb (.nvar 0)) (.app jt (.app jh t2r1)))
                (.exNat 1 (.and (cPF (.app jb (.nvar 0)) (.app jh t2r1) (.nvar 1))
                  (.eq (.app jh t2r2) (.add (.nvar 1) (.const 1))))))))
  refine ⟨φ, by simp [φ, IsSigmaForm, LForm.isArith, ar_cPF], fun v r => ?_⟩
  simp only [φ, IsPlayTraceII, LSat, LEval, lsat_cPF, t2r, t2r1, t2r2,
    uNe (by omega : 0 ≠ 1), update_self]
  refine and_congr Iff.rfl (forall_congr' fun n => ?_); rw [show n + n = 2 * n by omega]
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · exact ⟨fun h => ⟨cPair (r ja n) (r jh (2 * n)), rfl, h⟩, fun ⟨z, hz1, hz2⟩ => by rw [hz2, hz1]⟩
  · exact ⟨fun h => ⟨cPair (r jb n) (r jh (2 * n + 1)), rfl, h⟩, fun ⟨z, hz1, hz2⟩ => by rw [hz2,
    hz1]⟩
lemma hasSigmaScale_univ_piScale (hPD : ProjectiveDeterminacy) {k : ℕ} (hk : 2 ≤ k)
    {Q : Baire → Prop} (hQ : USigma k Q) (hSc : HasSigmaScale k Q) :
    HasPiScale (k + 1) (fun x => ∀ α : Baire, Q (interleave x α)) := by
  have hk1 : 1 ≤ k := by omega
  let P (x : Baire) : Prop := ∀ α : Baire, Q (interleave x α)
  rcases hSc with ⟨S, R, S_, hR, hS_, hEq⟩; have hlex_eq := lex_definable_aux hk1 S hEq
  have hlex_cx_swap := lex_pi_complexity hk1 hS_ hR
  set R_lt : ℕ → Baire → Baire → Prop := fun m x y => R m x y ∧ ¬ S_ m y x
  set S_lt : ℕ → Baire → Baire → Prop := fun m x y => S_ m x y ∧ ¬ R m y x
  set R_lex : ℕ → Baire → Baire → Prop := fun m x y =>
    R 0 x y ∧
      ((∃ i ≤ m, (∀ j < i, R j x y ∧ R j y x ∧ x j = y j) ∧
        (R_lt i x y ∨ (R i x y ∧ R i y x ∧ x i < y i))) ∨
       (∀ i ≤ m, R i x y ∧ R i y x ∧ x i = y i))
  set S_lex : ℕ → Baire → Baire → Prop := fun m x y =>
    S_ 0 x y ∧
      ((∃ i ≤ m, (∀ j < i, S_ j x y ∧ S_ j y x ∧ x j = y j) ∧
        (S_lt i x y ∨ (S_ i x y ∧ S_ i y x ∧ x i < y i))) ∨
       (∀ i ≤ m, S_ i x y ∧ S_ i y x ∧ x i = y i))
  have hRlex_cx : RSigma k R_lex := hlex_cx_swap.2.1
  have hSlex_cx : RPi k S_lex := hlex_cx_swap.1
  let payoffR (u : List ℕ) (x y : Baire) : Set Baire :=
    {p : Baire | ¬ R_lex u.length (interleave x (prepend u (evenB p)))
                                  (interleave y (prepend u (oddB p)))}
  let payoffS (u : List ℕ) (x y : Baire) : Set Baire :=
    {p : Baire | ¬ S_lex u.length (interleave x (prepend u (evenB p)))
                                  (interleave y (prepend u (oddB p)))}
  have hpayoff_eq : ∀ u x y, P y → payoffR u x y = payoffS u x y := by
    intro u x y hy; ext p; simp only [payoffR, payoffS, mem_ofPred_eq]
    have h1 := (hlex_eq.1 u.length (interleave x (prepend u (evenB p)))
      (interleave y (prepend u (oddB p))) (hy _)).1
    have h2 := (hlex_eq.1 u.length (interleave x (prepend u (evenB p)))
      (interleave y (prepend u (oddB p))) (hy _)).2
    exact not_congr (h1.symm.trans h2)
  have hpayoff_proj : ∀ u x y, IsProjective (payoffR u x y) := by
    intro u x y; rcases hRlex_cx with ⟨φ, _, hsat⟩
    have heq : payoffR u x y = ({p : Baire | LSat (fun _ => u.length)
        (fun j => if j = 0 then interleave x (prepend u (evenB p))
                  else interleave y (prepend u (oddB p))) φ})ᶜ := by
      ext p; simp only [payoffR, Set.mem_compl_iff, mem_ofPred_eq]
      exact not_congr (hsat (fun _ => u.length)
        (fun j => if j = 0 then interleave x (prepend u (evenB p))
                  else interleave y (prepend u (oddB p))))
    rw [heq]
    refine IsProjective.compl (lsat_isProjective φ (fun _ => continuous_const) (fun j => ?_))
    split_ifs
    · exact (continuous_interleave_left x).comp ((continuous_prepend u).comp continuous_evenB)
    · exact (continuous_interleave_left y).comp ((continuous_prepend u).comp continuous_oddB)
  have hdet : ∀ u x y, IsDetermined (payoffR u x y) := fun u x y => hPD _ (hpayoff_proj u x y)
  let leG (u : List ℕ) (x y : Baire) : Prop := ∃ τ : Strategy, IsWinningII (payoffR u x y) τ
  have hleG_iff : ∀ u x y, P x → P y →
      (leG u x y ↔ ∃ τ : Strategy, ∀ a : Baire,
        leLex S u.length (interleave x (prepend u a))
          (interleave y (prepend u (playII τ a)))) := by
    intro u x y hx hy
    refine exists_congr fun τ => (isWinningII_iff _ τ).trans (forall_congr' fun a => ?_)
    simp only [payoffR, mem_ofPred_eq, not_not, evenB_interleave, oddB_interleave]
    have h1 := (hlex_eq.1 u.length (interleave x (prepend u a))
      (interleave y (prepend u (playII τ a))) (hy _)).1
    exact h1.symm.trans (and_iff_right (hx _))
  have hwinI_iff : ∀ u x y, P x → P y →
      ((∃ σ : Strategy, IsWinningI (payoffR u x y) σ) ↔
       ∃ σ : Strategy, ∀ b : Baire,
         ltLex S u.length (interleave y (prepend u b))
           (interleave x (prepend u (playI σ b)))) := by
    intro u x y hx hy
    refine exists_congr fun σ => (isWinningI_iff _ σ).trans (forall_congr' fun b => ?_)
    simp only [payoffR, mem_ofPred_eq, evenB_interleave, oddB_interleave]
    have h1 : (Q (interleave x (prepend u (playI σ b))) ∧
        leLex S u.length (interleave x (prepend u (playI σ b))) (interleave y (prepend u b))) ↔
        R_lex u.length (interleave x (prepend u (playI σ b))) (interleave y (prepend u b)) :=
      (hlex_eq.1 u.length (interleave x (prepend u (playI σ b)))
        (interleave y (prepend u b)) (hy _)).1
    rw [← h1, not_and_or]; have hPx : P x := hx; constructor
    · rintro (hnp | hnle)
      · exact (hnp (hPx _)).elim
      · rcases leLex_total S u.length (hPx _) (hy _) with h | h
        · exact (hnle h).elim
        · exact (ltLex_iff S u.length (hy _) (hPx _)).mpr ⟨h, hnle⟩
    · intro hlt; exact Or.inr ((ltLex_iff S u.length (hy _) (hPx _)).mp hlt).2
  have hnot_both : ∀ A : Set Baire, ∀ σ τ, IsWinningI A σ → IsWinningII A τ → False :=
    fun _ σ τ hσ hτ => hτ σ (hσ τ)
  have hleG_refl : ∀ u x, P x → leG u x x := by
    intro u x hx; rw [hleG_iff u x x hx hx]; refine ⟨fun hist => hist.getLastD 0, fun a => ?_⟩
    have hcopy : playII (fun hist => hist.getLastD 0) a = a := by
      funext r; simp [playII, List.getLastD_eq_getLast?]
    rw [hcopy]
    rcases leLex_total S u.length (hx _) (hx _) with h | h <;> exact h
  have hleG_trans : ∀ u x y z, P x → P y → P z → leG u x y → leG u y z → leG u x z := by
    intro u x y z hx hy hz h1 h2; rw [hleG_iff u x y hx hy] at h1
    rw [hleG_iff u y z hy hz] at h2; rw [hleG_iff u x z hx hz]
    rcases h1 with ⟨τ₁, hτ₁⟩; rcases h2 with ⟨τ₂, hτ₂⟩
    let evens (hist : List ℕ) : Baire := fun i => hist.getD (2 * i) 0
    let τ₃ : Strategy := fun hist =>
      let r := hist.length / 2
      playII τ₂ (playII τ₁ (evens hist)) r
    have hcomp_eq : ∀ a : Baire, playII τ₃ a = playII τ₂ (playII τ₁ a) := by
      have hdep_II : ∀ (τ : Strategy) (a₁ a₂ : Baire) (r : ℕ),
          (∀ i ≤ r, a₁ i = a₂ i) →
          playIIP τ a₁ r = playIIP τ a₂ r ∧
          playII τ a₁ r = playII τ a₂ r := by
        intro τ a₁ a₂ r
        induction r with
        | zero =>
          intro h; refine ⟨rfl, ?_⟩; simp [playII, playIIP, h 0 (le_refl 0)]
        | succ r ih =>
          intro h; have ih' := ih (fun i hi => h i (le_trans hi (Nat.le_succ r)))
          have hp : playIIP τ a₁ (r + 1) = playIIP τ a₂ (r + 1) := by
            simp [playIIP, ih'.1, h r (Nat.le_succ r)]
          exact ⟨hp, by simp [playII, hp, h (r + 1) (le_refl _)]⟩
      intro a
      funext r
      rw [playII]; dsimp [τ₃]
      have hlen : (playIIP τ₃ a r ++ [a r]).length / 2 = r := by
        rw [length_append, playIIP_len]; simp; omega
      rw [hlen]
      have hev_eq : ∀ i ≤ r, evens (playIIP τ₃ a r ++ [a r]) i = a i := by
        have hpref_ev : ∀ m i, i < m → (playIIP τ₃ a m).getD (2 * i) 0 = a i := by
          intro m
          induction m with
          | zero => intro i hi; exact (Nat.not_lt_zero i hi).elim
          | succ m ihm =>
            intro i hi; rw [playIIP]
            rcases lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hl : 2 * i < (playIIP τ₃ a m).length := by
                rw [playIIP_len]; omega
              rw [getD_eq_getElem _ _ (by rw [length_append]; omega),
                  getElem_append_left hl, ← getD_eq_getElem _ _ hl]
              exact ihm i hlt
            · have hl : (playIIP τ₃ a i).length = 2 * i := playIIP_len _ _ _
              rw [getD_eq_getElem _ _ (by rw [length_append, hl]; simp),
                  getElem_append_right (by omega)]
              simp [hl]
        intro i hi; dsimp [evens]
        rcases lt_or_eq_of_le hi with hlt | rfl
        · have hl : 2 * i < (playIIP τ₃ a r).length := by
            rw [playIIP_len]; omega
          rw [getD_eq_getElem _ _ (by rw [length_append]; omega),
              getElem_append_left hl, ← getD_eq_getElem _ _ hl]
          exact hpref_ev r i hlt
        · have hl : (playIIP τ₃ a i).length = 2 * i := playIIP_len _ _ _
          rw [getD_eq_getElem _ _ (by rw [length_append, hl]; simp),
              getElem_append_right (by omega)]
          simp [hl]
      exact (hdep_II τ₂ _ _ r fun i hi => (hdep_II τ₁ _ _ i fun j hj =>
        hev_eq j (le_trans hj hi)).2).2
    refine ⟨τ₃, fun a => ?_⟩; rw [hcomp_eq a]
    exact leLex_trans S u.length (hx _) (hy _) (hz _) (hτ₁ a) (hτ₂ (playII τ₁ a))
  have hleG_total : ∀ u x y, P x → P y → leG u x y ∨ leG u y x := by
    intro u x y hx hy
    rcases hdet u x y with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
    · right; have hI := (hwinI_iff u x y hx hy).mp ⟨σ, hσ⟩
      rcases hI with ⟨σ', hσ'⟩; rw [hleG_iff u y x hy hx]
      let evens (hist : List ℕ) : Baire := fun i => hist.getD (2 * i) 0
      let τ' : Strategy := fun hist => playI σ' (evens hist) (hist.length / 2)
      have hdep_I : ∀ (b₁ b₂ : Baire) (r : ℕ), (∀ i < r, b₁ i = b₂ i) →
          playIP σ' b₁ r = playIP σ' b₂ r ∧
          playI σ' b₁ r = playI σ' b₂ r := by
        intro b₁ b₂ r
        induction r with
        | zero => intro _; exact ⟨rfl, rfl⟩
        | succ r ih =>
          intro h; have ih' := ih (fun i hi => h i (lt_trans hi (lt_succ_self r)))
          have hp : playIP σ' b₁ (r + 1) = playIP σ' b₂ (r + 1) := by
            simp [playIP, ih'.1, h r (lt_succ_self r)]
          exact ⟨hp, by simp [playI, hp]⟩
      have hτ'_eq : ∀ b : Baire, playII τ' b = playI σ' b := by
        intro b; funext r
        have hlen : (playIIP τ' b r ++ [b r]).length / 2 = r := by
          rw [length_append, playIIP_len]; simp; omega
        rw [playII, show ∀ h, τ' h = playI σ' (evens h) (h.length / 2) from fun _ => rfl, hlen]
        have hpref_ev : ∀ m i, i < m → (playIIP τ' b m).getD (2 * i) 0 = b i := by
          intro m; induction m with
          | zero => intro i hi; exact (Nat.not_lt_zero i hi).elim
          | succ m ihm =>
            intro i hi; rw [playIIP]
            rcases lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hl : 2 * i < (playIIP τ' b m).length := by
                rw [playIIP_len]; omega
              rw [getD_eq_getElem _ _ (by rw [length_append]; omega),
                  getElem_append_left hl, ← getD_eq_getElem _ _ hl]
              exact ihm i hlt
            · have hl : (playIIP τ' b i).length = 2 * i := playIIP_len _ _ _
              rw [getD_eq_getElem _ _ (by rw [length_append, hl]; simp),
                  getElem_append_right (by omega)]
              simp [hl]
        refine (hdep_I _ _ r fun i hi => ?_).2; dsimp [evens]
        have hl : 2 * i < (playIIP τ' b r).length := by rw [playIIP_len]; omega
        rw [getD_eq_getElem _ _ (by rw [length_append]; omega),
            getElem_append_left hl, ← getD_eq_getElem _ _ hl]
        exact hpref_ev r i hi
      refine ⟨τ', fun b => ?_⟩; rw [hτ'_eq b]; exact Or.inl (hσ' b)
    · exact Or.inl ⟨τ, hτ⟩
  have hleG_wf : ∀ u, WellFounded (fun a b : {z // P z} => leG u a.1 b.1 ∧ ¬ leG u b.1 a.1) := by
    intro u; apply wf_of_no_desc; rintro ⟨seq, hdec⟩
    have hwin : ∀ n, ∃ σ : Strategy, ∀ b : Baire,
        ltLex S u.length (interleave (seq (n + 1)).1 (prepend u b))
          (interleave (seq n).1 (prepend u (playI σ b))) := fun n => by
      rcases hdet u (seq n).1 (seq (n + 1)).1 with hI | hII
      · exact (hwinI_iff u _ _ (seq n).2 (seq (n + 1)).2).mp hI
      · exact ((hdec n).2 hII).elim
    choose σs hσs using hwin
    let histSeq : ℕ → ℕ → List ℕ :=
      Nat.rec (fun _ => []) (fun _ prev n => prev n ++ [σs n (prev n), σs (n + 1) (prev (n + 1))])
    let aSeq (n : ℕ) : Baire := fun r => σs n (histSeq r n)
    have hpref_eq : ∀ r n, histSeq r n = playIP (σs n) (aSeq (n + 1)) r := by
      intro r
      induction r with
      | zero => intro n; rfl
      | succ r ih =>
        intro n
        change histSeq r n ++ [σs n (histSeq r n), σs (n + 1) (histSeq r (n + 1))] =
          playIP (σs n) (aSeq (n + 1)) r ++
            [σs n (playIP (σs n) (aSeq (n + 1)) r), aSeq (n + 1) r]
        rw [ih n]
    have ha_eq : ∀ n, aSeq n = playI (σs n) (aSeq (n + 1)) := fun n => by
      funext r; dsimp [aSeq, playI]; rw [hpref_eq r n]
    have hlt_chain : ∀ n, ltLex S u.length
        (interleave (seq (n + 1)).1 (prepend u (aSeq (n + 1))))
        (interleave (seq n).1 (prepend u (aSeq n))) := fun n => by
      rw [ha_eq n]; exact hσs n (aSeq (n + 1))
    have hnot : ∀ z : {w // Q w}, ∀ n,
        (⟨interleave (seq n).1 (prepend u (aSeq n)), (seq n).2 _⟩ : {w // Q w}) ≠ z := by
      intro z
      induction z using (wf_ltLex S u.length).induction with
      | h z ih =>
        intro n hn
        exact ih ⟨interleave (seq (n + 1)).1 (prepend u (aSeq (n + 1))), (seq (n + 1)).2 _⟩
          (hn ▸ hlt_chain n) (n + 1) rfl
    exact hnot ⟨interleave (seq 0).1 (prepend u (aSeq 0)), (seq 0).2 _⟩ 0 rfl
  have hleG_limit : ∀ (xs : ℕ → Baire) (x : Baire),
      (∀ i, P (xs i)) →
      (∀ r, ∃ N, ∀ i ≥ N, xs i r = x r) →
      (∀ u : List ℕ, ∃ N, ∀ i ≥ N, ∀ j ≥ N, leG u (xs i) (xs j)) →
      P x ∧ ∀ (u₀ : List ℕ) (N₀ : ℕ),
        (∀ i ≥ N₀, ∀ j ≥ N₀, leG u₀ (xs i) (xs j)) → leG u₀ x (xs N₀) := by
    intro xs x hPxs hconv hstab
    have hmain : ∀ (u₀ : List ℕ) (N₀ : ℕ),
        (∀ i ≥ N₀, ∀ j ≥ N₀, leG u₀ (xs i) (xs j)) →
        ∃ τstar : Strategy, ∀ a : Baire,
          Q (interleave x (prepend u₀ a)) ∧
          leLex S u₀.length (interleave x (prepend u₀ a))
            (interleave (xs N₀) (prepend u₀ (playII τstar a))) := by
      intro u₀ N₀ hN₀
      have hidx_ex : ∀ v : List ℕ, ∃ M, (∀ i ≥ M, ∀ j ≥ M, leG v (xs i) (xs j)) ∧
          ∀ i ≥ M, ∀ r < v.length, xs i r = x r := by
        intro v; rcases hstab v with ⟨M₁, h1⟩
        have hfin : ∀ L, ∃ M, ∀ i ≥ M, ∀ r < L, xs i r = x r := by
          intro L; induction L with
          | zero => exact ⟨0, fun _ _ r hr => (Nat.not_lt_zero r hr).elim⟩
          | succ L ih =>
            rcases ih with ⟨A, hA⟩; rcases hconv L with ⟨B, hB⟩
            refine ⟨max A B, fun i hi r hr => ?_⟩
            rcases lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
            · exact hA i (le_trans (le_max_left _ _) hi) r hlt
            · exact hB i (le_trans (le_max_right _ _) hi)
        rcases hfin v.length with ⟨M₂, h2⟩
        exact ⟨max M₁ M₂,
          fun i hi j hj => h1 i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj),
               fun i hi => h2 i (le_trans (le_max_right _ _) hi)⟩
      let rawIdx (v : List ℕ) : ℕ := Classical.choose (hidx_ex v)
      have hrawSpec : ∀ v, (∀ i ≥ rawIdx v, ∀ j ≥ rawIdx v, leG v (xs i) (xs j)) ∧
          (∀ i ≥ rawIdx v, ∀ r < v.length,
            xs i r = x r) := fun v => Classical.choose_spec (hidx_ex v)
      let idxRev : List ℕ → ℕ :=
        List.rec N₀ (fun c prev rev_ih => max rev_ih (rawIdx (u₀ ++ (c :: prev).reverse)))
      let idxW (w : List ℕ) : ℕ := idxRev w.reverse; have hidxW_nil : idxW [] = N₀ := rfl
      have hidxW_append : ∀ w c,
        idxW (w ++ [c]) = max (idxW w) (rawIdx (u₀ ++ (w ++ [c]))) := fun w c => by
        simp [idxW, idxRev]
      have hidxW_le : ∀ w c, idxW w ≤ idxW (w ++ [c]) := fun w c => by
        rw [hidxW_append]; exact le_max_left _ _
      have hidxW_stab : ∀ w i j, idxW w ≤ i → idxW w ≤ j → leG (u₀ ++ w) (xs i) (xs j) := by
        intro w i j hi hj
        cases hw : w.reverse with
        | nil =>
          have hwnil : w = [] := List.reverse_eq_nil_iff.mp hw
          subst hwnil; simp [hidxW_nil] at hi hj ⊢; exact hN₀ i hi j hj
        | cons c rev =>
          have hraw : rawIdx (u₀ ++ w) ≤ idxW w := by
            dsimp [idxW]; rw [hw]; dsimp [idxRev]
            have hrev : (c :: rev).reverse = w := by rw [← hw, List.reverse_reverse]
            rw [hrev]; exact le_max_right _ _
          exact (hrawSpec (u₀ ++ w)).1 i (le_trans hraw hi) j (le_trans hraw hj)
      have hidxW_agree : ∀ w c, ∀ r < (u₀ ++ (w ++ [c])).length, xs (idxW (w ++ [c])) r = x r := by
        intro w c r hr
        have hraw : rawIdx (u₀ ++ (w ++ [c])) ≤ idxW (w ++ [c]) := by
          rw [hidxW_append]; exact le_max_right _ _
        exact (hrawSpec _).2 _ hraw r hr
      have hτW_ex : ∀ w c, ∃ τ : Strategy, ∀ a : Baire,
          leLex S (u₀ ++ w).length
            (interleave (xs (idxW (w ++ [c]))) (prepend (u₀ ++ w) a))
            (interleave (xs (idxW w)) (prepend (u₀ ++ w) (playII τ a))) := fun w c =>
        (hleG_iff (u₀ ++ w) _ _ (hPxs _) (hPxs _)).mp (hidxW_stab w _ _ (hidxW_le w c) (le_refl _))
      let τW (w : List ℕ) (c : ℕ) : Strategy := Classical.choose (hτW_ex w c)
      have hτW_spec : ∀ w c a,
          leLex S (u₀ ++ w).length
            (interleave (xs (idxW (w ++ [c]))) (prepend (u₀ ++ w) a))
            (interleave (xs (idxW w)) (prepend (u₀ ++ w) (playII (τW w c) a))) :=
        fun w c => Classical.choose_spec (hτW_ex w c)
      let stepPref (a : Baire) (j : ℕ) (prev : ℕ → List ℕ) (k : ℕ) : List ℕ :=
        let iSeq : Baire := fun m => if m = 0 then a k else (prev (k + 1)).getD (m - 1) 0
        prev k ++ [playII (τW (takeP a k) (a k)) iSeq j]
      let allPref (a : Baire) : ℕ → (ℕ → List ℕ) :=
        Nat.rec (fun _ => []) (fun j prev => stepPref a j prev)
      have hallPref_succ : ∀ a j, allPref a (j + 1) = stepPref a j (allPref a j) := fun _ _ => rfl
      let tailSeq (a : Baire) (k : ℕ) : Baire := fun j => (allPref a (j + 1) k).getD j 0
      have hlen_pref : ∀ a j k, (allPref a j k).length = j := by
        intro a j; induction j with
        | zero => intro _; rfl
        | succ j ih => intro k; rw [hallPref_succ]; simp [stepPref, ih k]
      have hpref_get : ∀ a m j k, j < m → (allPref a m k).getD j 0 = tailSeq a k j := by
        intro a m
        induction m with
        | zero => intro j _ hj; exact (Nat.not_lt_zero j hj).elim
        | succ m ih =>
          intro j k hj
          rcases lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · have hl : j < (allPref a m k).length := by rw [hlen_pref]; exact hlt
            change (allPref a m k ++ [_]).getD j 0 = _
            rw [getD_eq_getElem _ _ (by rw [length_append]; omega),
                getElem_append_left hl, ← getD_eq_getElem _ _ hl]
            exact ih j k hlt
          · rfl
      have hdep_II : ∀ (τ : Strategy) (a₁ a₂ : Baire) (r : ℕ),
          (∀ i ≤ r, a₁ i = a₂ i) → playII τ a₁ r = playII τ a₂ r := by
        intro τ a₁ a₂ r
        suffices h : ∀ m, (∀ i ≤ m, a₁ i = a₂ i) →
            playIIP τ a₁ m = playIIP τ a₂ m ∧
            playII τ a₁ m = playII τ a₂ m from fun hr => (h r hr).2
        intro m; induction m with
        | zero => intro h; exact ⟨rfl, by simp [playII, playIIP, h 0 (le_refl 0)]⟩
        | succ m ih =>
          intro h; have ih' := ih (fun i hi => h i (le_trans hi (Nat.le_succ m)))
          have hp : playIIP τ a₁ (m + 1) = playIIP τ a₂ (m + 1) := by
            simp [playIIP, ih'.1, h m (Nat.le_succ m)]
          exact ⟨hp, by simp [playII, hp, h (m + 1) (le_refl _)]⟩
      have htail_eq : ∀ a k, tailSeq a k =
          playII (τW (takeP a k) (a k)) (prepend [a k] (tailSeq a (k + 1))) := by
        intro a k; funext j; dsimp [tailSeq]; rw [hallPref_succ]; dsimp [stepPref]
        have hl : (allPref a j k).length = j := hlen_pref a j k
        rw [getD_eq_getElem _ _ (by rw [length_append, hl]; simp),
            getElem_append_right (by omega)]
        simp only [hl, Nat.sub_self, List.getElem_singleton]; apply hdep_II; intro m hm
        cases m with
        | zero => simp [prepend]
        | succ m' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, prepend,
            List.length_singleton,
            show ¬ (m' + 1 < 1) by omega, ↓reduceDIte]
          exact hpref_get a j m' (k + 1) (by omega)
      have hallPref_dep : ∀ j (a₁ a₂ : Baire) k, (∀ i < k + j, a₁ i = a₂ i) →
          allPref a₁ j k = allPref a₂ j k := by
        intro j; induction j with
        | zero => intro _ _ _ _; rfl
        | succ j ih =>
          intro a₁ a₂ k h; rw [hallPref_succ, hallPref_succ]; dsimp [stepPref]
          have h1 := ih a₁ a₂ k (fun i hi => h i (by omega))
          have h2 := ih a₁ a₂ (k + 1) (fun i hi => h i (by omega))
          have htp : takeP a₁ k = takeP a₂ k := by
            apply ext_getElem; · simp
            · intro i hi1 hi2; rw [takePrefix_getElem, takePrefix_getElem]
              exact h i (by simp at hi1; omega)
          have hak : a₁ k = a₂ k := h k (by omega); rw [h1, h2, htp, hak]
      let evens (hist : List ℕ) : Baire := fun i => hist.getD (2 * i) 0
      let τstar : Strategy := fun hist => tailSeq (evens hist) 0 (hist.length / 2)
      have hτstar_eq : ∀ a : Baire, playII τstar a = tailSeq a 0 := by
        intro a; funext r; rw [playII]; dsimp [τstar]
        have hlen : (playIIP τstar a r ++ [a r]).length / 2 = r := by
          rw [length_append, playIIP_len]; simp; omega
        rw [hlen]
        have hpref_ev : ∀ m i, i < m → (playIIP τstar a m).getD (2 * i) 0 = a i := by
          intro m; induction m with
          | zero => intro i hi; exact (Nat.not_lt_zero i hi).elim
          | succ m ihm =>
            intro i hi; rw [playIIP]
            rcases lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · have hl : 2 * i < (playIIP τstar a m).length := by
                rw [playIIP_len]; omega
              rw [getD_eq_getElem _ _ (by rw [length_append]; omega),
                  getElem_append_left hl, ← getD_eq_getElem _ _ hl]
              exact ihm i hlt
            · have hl : (playIIP τstar a i).length = 2 * i := playIIP_len _ _ _
              rw [getD_eq_getElem _ _ (by rw [length_append, hl]; simp),
                  getElem_append_right (by omega)]
              simp [hl]
        have hagree : ∀ i < 0 + (r + 1), evens (playIIP τstar a r ++ [a r]) i = a i := by
          intro i hi; dsimp [evens]
          rcases lt_succ_iff_lt_or_eq.mp (by omega : i < r + 1) with hlt | rfl
          · have hl : 2 * i < (playIIP τstar a r).length := by
              rw [playIIP_len]; omega
            rw [getD_eq_getElem _ _ (by rw [length_append]; omega),
                getElem_append_left hl, ← getD_eq_getElem _ _ hl]
            exact hpref_ev r i hlt
          · have hl : (playIIP τstar a i).length = 2 * i := playIIP_len _ _ _
            rw [getD_eq_getElem _ _ (by rw [length_append, hl]; simp),
                getElem_append_right (by omega)]
            simp [hl]
        dsimp [tailSeq]; rw [hallPref_dep (r + 1) _ a 0 hagree]
      refine ⟨τstar, fun a => ?_⟩; rw [hτstar_eq a]
      let β (k : ℕ) : Baire := prepend (u₀ ++ takeP a k) (tailSeq a k)
      let zSeq (k : ℕ) : Baire := interleave (xs (idxW (takeP a k))) (β k)
      have hzP : ∀ k, Q (zSeq k) := fun k => hPxs _ _
      have htp_succ : ∀ k, takeP a (k + 1) = takeP a k ++ [a k] := fun k => by
        apply ext_getElem; · simp
        · intro i hi1 hi2; rw [takePrefix_getElem]
          by_cases h : i < k
          · have hi' : i < (takeP a k).length := by rw [takePrefix_length]; exact h
            rw [getElem_append_left hi', takePrefix_getElem]
          · have heq : i = k := by simp at hi1; omega
            subst heq; rw [getElem_append_right (by rw [takePrefix_length])]
            simp [takePrefix_length]
      have hβ_succ : ∀ k,
        β (k + 1) = prepend (u₀ ++ takeP a k) (prepend [a k] (tailSeq a (k + 1))) := by
        intro k; funext n; dsimp [β, prepend]; rw [htp_succ k, ← append_assoc]
        by_cases h1 : n < (u₀ ++ takeP a k).length
        · have h2 : n < (u₀ ++ takeP a k ++ [a k]).length := by
            rw [length_append, List.length_singleton]; omega
          rw [dif_pos h2, dif_pos h1, getElem_append_left h1]
        · by_cases h2 : n < (u₀ ++ takeP a k ++ [a k]).length
          · have heq : n = (u₀ ++ takeP a k).length := by
              rw [length_append, List.length_singleton] at h2; omega
            rw [dif_pos h2, dif_neg h1, getElem_append_right (Nat.le_of_not_lt h1)]; simp [heq]
          · have hsub : ¬ n - (u₀ ++ takeP a k).length < 1 := by
              rw [length_append, List.length_singleton] at h2; omega
            rw [dif_neg h2, dif_neg h1, dif_neg hsub]
            congr 1; rw [length_append, List.length_singleton]; omega
      have hdec : ∀ k, leLex S (u₀.length + k) (zSeq (k + 1)) (zSeq k) := fun k => by
        have hspec := hτW_spec (takeP a k) (a k) (prepend [a k] (tailSeq a (k + 1)))
        rw [← htp_succ k, ← htail_eq a k, ← hβ_succ k] at hspec
        simpa [zSeq, β, length_append, takePrefix_length] using hspec
      have hdec' : ∀ k ≥ 0, leLex S k (zSeq (k + 1)) (zSeq k) := fun k _ =>
        leLex_refine S (by omega : k ≤ u₀.length + k) (hdec k)
      have hstab_z := leLex_nonincreasing_stabilizes S hzP hdec'
      have hz_conv : ∀ r, ∃ M, ∀ k ≥ M, zSeq k r = interleave x (prepend u₀ a) r := by
        intro r
        by_cases hr : r % 2 = 0
        · refine ⟨r / 2 + 1, fun k hk => ?_⟩
          have hkx : xs (idxW (takeP a k)) (r / 2) = x (r / 2) := by
            cases k with
            | zero => omega
            | succ k' =>
              rw [htp_succ k']
              exact hidxW_agree (takeP a k') (a k') (r / 2)
                (by rw [length_append, length_append, takePrefix_length]; simp; omega)
          simp [zSeq, interleave, hr, hkx]
        · refine ⟨r / 2 + 1, fun k hk => ?_⟩
          have hβ_eq : β k (r / 2) = prepend u₀ a (r / 2) := by
            dsimp [β, prepend]
            have hlt : r / 2 < (u₀ ++ takeP a k).length := by
              rw [length_append, takePrefix_length]; omega
            rw [dif_pos hlt]
            by_cases hu : r / 2 < u₀.length
            · rw [dif_pos hu, getElem_append_left hu]
            · rw [dif_neg hu, getElem_append_right (Nat.le_of_not_lt hu), takePrefix_getElem]
          simp [zSeq, interleave, hr, hβ_eq]
      have hz_norm : ∀ m, ∃ M, ∀ i ≥ M, ∀ j ≥ M, S.le m (zSeq i) (zSeq j) := by
        intro m; rcases hstab_z m with ⟨M, _, hM⟩
        have hstep : ∀ {p q}, M ≤ p → p ≤ q → eqNorm S m (zSeq q) (zSeq p) := by
          intro p q hp hpq
          induction hpq with
          | refl => exact ⟨S.refl (hzP p), S.refl (hzP p)⟩
          | step hle ih =>
            have h1 := (hM _ (le_trans hp hle)).1
            exact ⟨S.trans m _ _ _ (hzP _) (hzP _) (hzP _) h1.1 ih.1,
                   S.trans m _ _ _ (hzP _) (hzP _) (hzP _) ih.2 h1.2⟩
        refine ⟨M, fun i hi j hj => ?_⟩
        rcases le_total i j with hij | hji
        · exact (hstep hi hij).2
        · exact (hstep hj hji).1
      rcases S.limit zSeq (interleave x (prepend u₀ a)) hzP hz_conv hz_norm with ⟨hQx_a, hLimLe⟩
      have hz0 : zSeq 0 = interleave (xs N₀) (prepend u₀ (tailSeq a 0)) := by
        simp [zSeq, β, takeP, hidxW_nil]
      refine ⟨hQx_a, ?_⟩; rw [← hz0]
      have hK_ex : ∃ K, ∀ r ≤ u₀.length,
          (∀ i ≥ K, ∀ j ≥ K, S.le r (zSeq i) (zSeq j)) ∧
          zSeq K r = interleave x (prepend u₀ a) r := by
        have hfin : ∀ L, ∃ K, ∀ r < L,
            (∀ i ≥ K, ∀ j ≥ K, S.le r (zSeq i) (zSeq j)) ∧
            (∀ i ≥ K, zSeq i r = interleave x (prepend u₀ a) r) := by
          intro L; induction L with
          | zero => exact ⟨0, fun r hr => (Nat.not_lt_zero r hr).elim⟩
          | succ L ih =>
            rcases ih with ⟨K₁, h1⟩; rcases hz_norm L with ⟨K₂, h2⟩
            rcases hz_conv L with ⟨K₃, h3⟩; let K := max K₁ (max K₂ K₃)
            refine ⟨K, fun r hr => ?_⟩
            rcases lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
            · exact ⟨fun i hi j hj => (h1 r hlt).1 i (le_trans (le_max_left _ _) hi)
                j (le_trans (le_max_left _ _) hj),
                fun i hi => (h1 r hlt).2 i (le_trans (le_max_left _ _) hi)⟩
            · exact ⟨fun i hi j hj =>
              h2 i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hi)
                j (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj),
                fun i hi => h3 i (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hi)⟩
        rcases hfin (u₀.length + 1) with ⟨K, hK⟩
        exact ⟨K, fun r hr => ⟨(hK r (Nat.lt_succ_of_le hr)).1,
          (hK r (Nat.lt_succ_of_le hr)).2 K (le_refl K)⟩⟩
      rcases hK_ex with ⟨K, hK⟩
      have hle_xK : leLex S u₀.length (interleave x (prepend u₀ a)) (zSeq K) := by
        have hle_r : ∀ r ≤ u₀.length, S.le r (interleave x (prepend u₀ a)) (zSeq K) ∧
            interleave x (prepend u₀ a) r = zSeq K r := fun r hr =>
          ⟨hLimLe r K (hK r hr).1, (hK r hr).2.symm⟩
        by_cases hall : ∀ r ≤ u₀.length, S.le r (zSeq K) (interleave x (prepend u₀ a))
        · exact Or.inr fun r hr => ⟨⟨(hle_r r hr).1, hall r hr⟩, (hle_r r hr).2⟩
        · have hex : ∃ r, r ≤ u₀.length ∧ ¬ S.le r (zSeq K) (interleave x (prepend u₀ a)) := by
            rw [not_forall] at hall; rcases hall with ⟨r, hr⟩
            rw [Classical.not_imp] at hr; exact ⟨r, hr⟩
          let r₀ := Nat.find hex; rcases Nat.find_spec hex with ⟨hr₀, hnr₀⟩
          refine Or.inl ⟨r₀, hr₀, fun j hj => ?_, Or.inl ⟨(hle_r r₀ hr₀).1, hnr₀⟩⟩
          have hge : S.le j (zSeq K) (interleave x (prepend u₀ a)) := by
            by_contra hnj; exact Nat.find_min hex hj ⟨le_trans (le_of_lt hj) hr₀, hnj⟩
          exact ⟨⟨(hle_r j (le_trans (le_of_lt hj) hr₀)).1, hge⟩,
                 (hle_r j (le_trans (le_of_lt hj) hr₀)).2⟩
      have hle_K0 : leLex S u₀.length (zSeq K) (zSeq 0) := by
        clear hK hle_xK
        induction K with
        | zero => rcases leLex_total S u₀.length (hzP 0) (hzP 0) with h | h <;> exact h
        | succ m ihm =>
          exact leLex_trans S u₀.length (hzP (m + 1)) (hzP m) (hzP 0)
            (leLex_refine S (by omega : u₀.length ≤ u₀.length + m) (hdec m)) ihm
      exact leLex_trans S u₀.length hQx_a (hzP K) (hzP 0) hle_xK hle_K0
    rcases hstab [] with ⟨Nnil, hNnil⟩; rcases hmain [] Nnil hNnil with ⟨_, hnil⟩
    have hPx : P x := fun α => by
      have h1 := (hnil α).1; have hpn : prepend [] α = α := by funext n; simp [prepend]
      rwa [hpn] at h1
    refine ⟨hPx, fun u₀ N₀ hN₀ => ?_⟩; rcases hmain u₀ N₀ hN₀ with ⟨τstar, hτstar⟩
    exact (hleG_iff u₀ x (xs N₀) hPx (hPxs N₀)).mpr ⟨τstar, fun a => (hτstar a).2⟩
  let leP (m : ℕ) (x y : Baire) : Prop :=
    (leG [] x y ∧ ¬ leG [] y x) ∨ (leG [] x y ∧ leG [] y x ∧ leG (decL m) x y)
  have hleP_total : ∀ m x y, P x → P y → leP m x y ∨ leP m y x := by
    intro m x y hx hy
    rcases hleG_total [] x y hx hy with h1 | h1
    · by_cases h2 : leG [] y x
      · rcases hleG_total (decL m) x y hx hy with hm | hm
        · exact Or.inl (Or.inr ⟨h1, h2, hm⟩)
        · exact Or.inr (Or.inr ⟨h2, h1, hm⟩)
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · by_cases h2 : leG [] x y
      · rcases hleG_total (decL m) x y hx hy with hm | hm
        · exact Or.inl (Or.inr ⟨h2, h1, hm⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, hm⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
  have hleP_trans : ∀ m x y z, P x → P y → P z → leP m x y → leP m y z → leP m x z := by
    intro m x y z hx hy hz h1 h2
    rcases h1 with ⟨h1, hn1⟩ | ⟨h1a, h1b, hm1⟩ <;> rcases h2 with ⟨h2, hn2⟩ | ⟨h2a, h2b, hm2⟩
    · exact Or.inl ⟨hleG_trans [] x y z hx hy hz h1 h2,
      fun hzx => hn1 (hleG_trans [] y z x hy hz hx h2 hzx)⟩
    · exact Or.inl ⟨hleG_trans [] x y z hx hy hz h1 h2a,
      fun hzx => hn1 (hleG_trans [] y z x hy hz hx h2a hzx)⟩
    · exact Or.inl ⟨hleG_trans [] x y z hx hy hz h1a h2,
      fun hzx => hn2 (hleG_trans [] z x y hz hx hy hzx h1a)⟩
    · exact Or.inr ⟨hleG_trans [] x y z hx hy hz h1a h2a, hleG_trans [] z y x hz hy hx h2b h1b,
        hleG_trans (decL m) x y z hx hy hz hm1 hm2⟩
  have hleP_wf : ∀ m, WellFounded (fun a b : {z // P z} => leP m a.1 b.1 ∧ ¬ leP m b.1 a.1) := by
    intro m; apply wf_of_no_desc; rintro ⟨seq, hdec⟩
    have hle0 : ∀ n, leG [] (seq (n + 1)).1 (seq n).1 := fun n => by
      rcases (hdec n).1 with ⟨h, _⟩ | ⟨h, _, _⟩ <;> exact h
    have hstab0 : ∃ N, ∀ n ≥ N, leG [] (seq n).1 (seq (n + 1)).1 := by
      by_contra hno
      have hstep : ∀ N, ∃ n ≥ N, ¬ leG [] (seq n).1 (seq (n + 1)).1 := by
        intro N; rw [not_exists] at hno; have h := hno N; rw [not_forall] at h
        rcases h with ⟨n, hn⟩; rw [Classical.not_imp] at hn; exact ⟨n, hn⟩
      have hmono : ∀ {a b}, a ≤ b → leG [] (seq b).1 (seq a).1 := by
        intro a b hab; induction hab with
        | refl => exact hleG_refl [] _ (seq a).2
        | step _ ih => exact hleG_trans [] _ _ _ (seq _).2 (seq _).2 (seq _).2 (hle0 _) ih
      let idx : ℕ → ℕ := Nat.rec 0 (fun _ prev => Classical.choose (hstep prev) + 1)
      have hlt : ∀ r, leG [] (seq (idx (r + 1))).1 (seq (idx r)).1 ∧
          ¬ leG [] (seq (idx r)).1 (seq (idx (r + 1))).1 := fun r => by
        have hs := Classical.choose_spec (hstep (idx r))
        refine ⟨hleG_trans [] _ _ _ (seq _).2 (seq _).2 (seq _).2 (hle0 _) (hmono hs.1), fun hge =>
          hs.2 (hleG_trans [] _ _ _ (seq _).2 (seq _).2 (seq _).2 (hmono hs.1) hge)⟩
      have hnot : ∀ z : {w // P w}, ∀ r, seq (idx r) ≠ z := by
        intro z; induction z using (hleG_wf []).induction with
        | h z ih => intro r hr; exact ih (seq (idx (r + 1))) (hr ▸ hlt r) (r + 1) rfl
      exact hnot (seq (idx 0)) 0 rfl
    rcases hstab0 with ⟨N, hN⟩
    have hlt_m : ∀ r, leG (decL m) (seq (N + r + 1)).1 (seq (N + r)).1 ∧
        ¬ leG (decL m) (seq (N + r)).1 (seq (N + r + 1)).1 := fun r => by
      have hge := hN (N + r) (by omega)
      rcases (hdec (N + r)).1 with ⟨_, hng⟩ | ⟨h1, _, hm⟩
      · exact (hng hge).elim
      · exact ⟨hm, fun hm' => (hdec (N + r)).2 (Or.inr ⟨hge, h1, hm'⟩)⟩
    have hnot : ∀ z : {w // P w}, ∀ r, seq (N + r) ≠ z := by
      intro z; induction z using (hleG_wf (decL m)).induction with
      | h z ih => intro r hr; exact ih (seq (N + (r + 1))) (hr ▸ hlt_m r) (r + 1) rfl
    exact hnot (seq (N + 0)) 0 rfl
  have hleP_limit : ∀ (xs : ℕ → Baire) (x : Baire),
      (∀ i, P (xs i)) →
      (∀ r, ∃ N, ∀ i ≥ N, xs i r = x r) →
      (∀ m, ∃ N, ∀ i ≥ N, ∀ j ≥ N, leP m (xs i) (xs j)) →
      P x ∧ ∀ m N, (∀ i ≥ N, ∀ j ≥ N, leP m (xs i) (xs j)) → leP m x (xs N) := by
    intro xs x hPxs hconv hstab
    have hstabG : ∀ u : List ℕ, ∃ N, ∀ i ≥ N, ∀ j ≥ N, leG u (xs i) (xs j) := fun u => by
      rcases hstab (encL u) with ⟨N, hN⟩; refine ⟨N, fun i hi j hj => ?_⟩
      have h1 := hN i hi j hj; have h2 := hN j hj i hi
      rcases h1 with ⟨_, hn⟩ | ⟨_, _, hm⟩
      · rcases h2 with ⟨h2, _⟩ | ⟨h2, _, _⟩ <;> exact (hn h2).elim
      · rwa [decL_encL] at hm
    rcases hleG_limit xs x hPxs hconv hstabG with ⟨hPx, hLimG⟩; refine ⟨hPx, fun m N hN => ?_⟩
    have hN0 : ∀ i ≥ N, ∀ j ≥ N, leG [] (xs i) (xs j) := fun i hi j hj => by
      rcases hN i hi j hj with ⟨h, _⟩ | ⟨h, _, _⟩ <;> exact h
    have hNm : ∀ i ≥ N, ∀ j ≥ N, leG (decL m) (xs i) (xs j) := fun i hi j hj => by
      rcases hN i hi j hj with ⟨_, hn⟩ | ⟨_, _, hm⟩
      · exact (hn (hN0 j hj i hi)).elim
      · exact hm
    have h0 := hLimG [] N hN0; have hm := hLimG (decL m) N hNm
    by_cases h0' : leG [] (xs N) x
    · exact Or.inr ⟨h0, h0', hm⟩
    · exact Or.inl ⟨h0, h0'⟩
  have hWinI_cx : RSigma (k + 1) (fun m x y => ∃ σ : Strategy,
    IsWinningI (payoffR (decL m) x y) σ) := by
    have hnotR : LPi k (fun v r =>
      ¬ R_lex (v 1) (interleave (r 0) (r 5)) (interleave (r 1) (r 6))) := by
      have h0 : LSigma k (fun v r => R_lex (v 1) (r 7) (r 8)) :=
        (((hRlex_cx.comp_update_nat 0 1).comp_update_real 0 7).comp_update_real 1 8).iff_ext fun _ _
          => by simp
      exact ((h0.comp_interleave hk1 7 0 5).comp_interleave hk1 8 1 6).not.iff_ext fun _ _ =>
        by simp
    have hlen_d : LSigma k (fun v _ => (decL (v 0)).length = v 1) :=
      (ldelta1_listLen 0 1).to_sigma hk1
    have htr_d : LSigma k (fun _ r => IsPlayTraceI (r 2) (r 3) (r 4) (r 9)) :=
      (isPlayTraceI_arith 2 3 4 9).mono (Nat.zero_le k)
    have hp1_d : LSigma k (fun v r => r 5 = prepend (decL (v 0)) (r 4)) :=
      (ldelta1_prepend 0 4 5).to_sigma hk1
    have hp2_d : LSigma k (fun v r => r 6 = prepend (decL (v 0)) (r 3)) :=
      (ldelta1_prepend 0 3 6).to_sigma hk1
    have himp := LPi.imp (hlen_d.and (htr_d.and (hp1_d.and hp2_d))) hnotR
    have hall_len := LPi.allNat 1 himp
    obtain ⟨k', hk'⟩ := exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hall_reals : LPi k (fun v r => ∀ b a h α β,
        ∀ len, ((decL (v 0)).length = len ∧ IsPlayTraceI (r 2) b a h ∧
          α = prepend (decL (v 0)) a ∧ β = prepend (decL (v 0)) b) →
          ¬ R_lex len (interleave (r 0) α) (interleave (r 1) β)) := by
      subst hk'; have h1 := LPi.contract_allReal 6 hall_len
      have h2 := LPi.contract_allReal 5 h1; have h3 := LPi.contract_allReal 9 h2
      have h4 := LPi.contract_allReal 4 h3; have h5 := LPi.contract_allReal 3 h4
      refine h5.iff_ext fun v r => ?_; simp [uNe (by omega : 0 ≠ 3), uNe (by omega : 5 ≠ 6)]
    refine (LSigma.exReal 2 hall_reals).iff_ext fun v r => ?_
    simp only [uNe (by omega : 0 ≠ 2), uNe (by omega : 1 ≠ 2), update_self]; constructor
    · rintro ⟨s, hs⟩; refine ⟨decStrat s, (isWinningI_iff _ _).mpr fun b => ?_⟩
      rcases playTraceI_exists s b with ⟨h, hh⟩
      have hbad := hs b (playI (decStrat s) b) h
        (prepend (decL (v 0)) (playI (decStrat s) b))
        (prepend (decL (v 0)) b) (decL (v 0)).length ⟨rfl, hh, rfl, rfl⟩
      simpa [payoffR, evenB_interleave, oddB_interleave] using hbad
    · rintro ⟨σ, hσ⟩; refine ⟨encodeStrategy σ, ?_⟩; rintro b a h α β len ⟨rfl, hh, rfl, rfl⟩
      have ha : a = playI σ b := by rw [playTraceI_unique hh, decodeStrategy_encodeStrategy]
      rw [ha]; have h1 := (isWinningI_iff _ σ).mp hσ b
      simpa [payoffR, evenB_interleave, oddB_interleave] using h1
  have hWinII_cx : RSigma (k + 1) (fun m x y => ∃ τ : Strategy,
    IsWinningII (payoffS (decL m) x y) τ) := by
    have hS_int : LPi k (fun v r =>
      S_lex (v 1) (interleave (r 0) (r 5)) (interleave (r 1) (r 6))) := by
      have h0 : LPi k (fun v r => S_lex (v 1) (r 7) (r 8)) :=
        (((hSlex_cx.comp_update_nat 0 1).comp_update_real 0 7).comp_update_real 1 8).iff_ext fun _ _
          => by simp
      exact ((h0.comp_interleave hk1 7 0 5).comp_interleave hk1 8 1 6).iff_ext fun _ _ => by simp
    have hlen_d : LSigma k (fun v _ => (decL (v 0)).length = v 1) :=
      (ldelta1_listLen 0 1).to_sigma hk1
    have htr_d : LSigma k (fun _ r => IsPlayTraceII (r 2) (r 3) (r 4) (r 9)) :=
      (isPlayTraceII_arith 2 3 4 9).mono (Nat.zero_le k)
    have hp1_d : LSigma k (fun v r => r 5 = prepend (decL (v 0)) (r 3)) :=
      (ldelta1_prepend 0 3 5).to_sigma hk1
    have hp2_d : LSigma k (fun v r => r 6 = prepend (decL (v 0)) (r 4)) :=
      (ldelta1_prepend 0 4 6).to_sigma hk1
    have himp := LPi.imp (hlen_d.and (htr_d.and (hp1_d.and hp2_d))) hS_int
    have hall_len := LPi.allNat 1 himp
    obtain ⟨k', hk'⟩ := exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hall_reals : LPi k (fun v r => ∀ a b h α β,
        ∀ len, ((decL (v 0)).length = len ∧ IsPlayTraceII (r 2) a b h ∧
          α = prepend (decL (v 0)) a ∧ β = prepend (decL (v 0)) b) →
          S_lex len (interleave (r 0) α) (interleave (r 1) β)) := by
      subst hk'; have h1 := LPi.contract_allReal 6 hall_len
      have h2 := LPi.contract_allReal 5 h1; have h3 := LPi.contract_allReal 9 h2
      have h4 := LPi.contract_allReal 4 h3; have h5 := LPi.contract_allReal 3 h4
      refine h5.iff_ext fun v r => ?_; simp [uNe (by omega : 0 ≠ 3), uNe (by omega : 5 ≠ 6)]
    refine (LSigma.exReal 2 hall_reals).iff_ext fun v r => ?_
    simp only [uNe (by omega : 0 ≠ 2), uNe (by omega : 1 ≠ 2), update_self]; constructor
    · rintro ⟨t, ht⟩; refine ⟨decStrat t, (isWinningII_iff _ _).mpr fun a => ?_⟩
      rcases playTraceII_exists t a with ⟨h, hh⟩
      have hgood := ht a (playII (decStrat t) a) h
        (prepend (decL (v 0)) a)
        (prepend (decL (v 0)) (playII (decStrat t) a))
        (decL (v 0)).length ⟨rfl, hh, rfl, rfl⟩
      simpa [payoffS, evenB_interleave, oddB_interleave] using hgood
    · rintro ⟨τ, hτ⟩; refine ⟨encodeStrategy τ, ?_⟩; rintro a b h α β len ⟨rfl, hh, rfl, rfl⟩
      have hb : b = playII τ a := by rw [playTraceII_unique hh, decodeStrategy_encodeStrategy]
      rw [hb]; have h1 := (isWinningII_iff _ τ).mp hτ a
      simpa [payoffS, evenB_interleave, oddB_interleave] using h1
  have hdec0 : decL 0 = [] := by simp [decL]
  have hWinI0 : LSigma (k + 1) (fun _ r => ∃ σ, IsWinningI (payoffR [] (r 0) (r 1)) σ) := by
    have h0 : LSigma (k + 1) (fun v _ => v 1 = 0) :=
      (LDelta1.of_arith ⟨.eq (.nvar 1) (.const 0), trivial, fun _ _ => Iff.rfl⟩).to_sigma (by omega)
    exact (LSigma.exNat 1 (h0.and (hWinI_cx.comp_update_nat 0 1))).iff_ext fun v r =>
      by simp [hdec0]
  have hWinII0 : LSigma (k + 1) (fun _ r => ∃ τ, IsWinningII (payoffS [] (r 0) (r 1)) τ) := by
    have h0 : LSigma (k + 1) (fun v _ => v 1 = 0) :=
      (LDelta1.of_arith ⟨.eq (.nvar 1) (.const 0), trivial, fun _ _ => Iff.rfl⟩).to_sigma (by omega)
    exact (LSigma.exNat 1 (h0.and (hWinII_cx.comp_update_nat 0 1))).iff_ext fun v r =>
      by simp [hdec0]
  have hWinI0_sw : LSigma (k + 1) (fun _ r => ∃ σ, IsWinningI (payoffR [] (r 1) (r 0)) σ) :=
    (((hWinI0.comp_update_real 0 2).comp_update_real 1 0).comp_update_real 2 1).iff_ext fun _ _ =>
      by simp
  have hWinII0_sw : LSigma (k + 1) (fun _ r => ∃ τ, IsWinningII (payoffS [] (r 1) (r 0)) τ) :=
    (((hWinII0.comp_update_real 0 2).comp_update_real 1 0).comp_update_real 2 1).iff_ext fun _ _ =>
      by simp
  have hP_cx : UPi (k + 1) P := by
    have hQint : LSigma k (fun _ r => Q (interleave (r 0) (r 2))) :=
      (hQ.comp_interleave hk1 0 0 2).iff_ext fun _ _ => by simp
    exact (LPi.allReal 2 hQint).iff_ext fun _ _ => by
      simp [P]
  let Rstar_le (m : ℕ) (x y : Baire) : Prop :=
    P x ∧ ¬ (∃ σ, IsWinningI (payoffR [] x y) σ) ∧
      (¬ (∃ τ, IsWinningII (payoffS [] y x) τ) ∨ ¬ (∃ σ, IsWinningI (payoffR (decL m) x y) σ))
  let Sstar_le (m : ℕ) (x y : Baire) : Prop :=
    (∃ τ, IsWinningII (payoffS [] x y) τ) ∧
      ((∃ σ, IsWinningI (payoffR [] y x) σ) ∨ (∃ τ, IsWinningII (payoffS (decL m) x y) τ))
  have hRstar_cx : RPi (k + 1) Rstar_le :=
    hP_cx.and (hWinI0.not.and (hWinII0_sw.not.or hWinI_cx.not))
  have hSstar_cx : RSigma (k + 1) Sstar_le :=
    hWinII0.and (hWinI0_sw.or hWinII_cx)
  let SP : Scale P := ⟨leP, hleP_total, hleP_trans, hleP_wf, hleP_limit⟩
  refine ⟨SP, Rstar_le, Sstar_le, hRstar_cx, hSstar_cx, fun m x y hy => ?_⟩
  have hps_xy : ∀ u, payoffS u x y = payoffR u x y := fun u => (hpayoff_eq u x y hy).symm
  have hnot_II_nil : ¬ P x → ¬ ∃ τ, IsWinningII (payoffS [] x y) τ := by
    rintro hnx ⟨τ, hτ⟩; dsimp [P] at hnx; rw [not_forall] at hnx
    rcases hnx with ⟨α₀, hα₀⟩; have h1 := (isWinningII_iff _ τ).mp hτ α₀
    simp only [payoffS, mem_ofPred_eq, not_not, evenB_interleave, oddB_interleave,
      List.length_nil] at h1
    exact hα₀ ((hlex_eq.1 0 (interleave x α₀) (interleave y (playII τ α₀)) (hy _)).2.mpr h1).1
  have hiff_xy : ∀ u, P x → ((¬ ∃ σ, IsWinningI (payoffR u x y) σ) ↔ leG u x y) := fun u _ =>
    ⟨fun hn => (hdet u x y).resolve_left hn, fun ⟨τ, hτ⟩ ⟨σ, hσ⟩ => hnot_both _ σ τ hσ hτ⟩
  have hiff_yx : ∀ u, P x → ((∃ σ, IsWinningI (payoffR u y x) σ) ↔ ¬ leG u y x) := fun u _ =>
    ⟨fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ => hnot_both _ σ τ hσ hτ, fun hn => (hdet u y x).resolve_right hn⟩
  constructor
  · constructor
    · rintro ⟨hx, hle⟩; have hps_yx := (hpayoff_eq [] y x hx).symm; refine ⟨hx, ?_, ?_⟩
      · rcases hle with ⟨h0, _⟩ | ⟨h0, _, _⟩ <;> exact (hiff_xy [] hx).mpr h0
      · rcases hle with ⟨_, hn0⟩ | ⟨_, _, hm⟩
        · left; rw [hps_yx]; exact hn0
        · right; exact (hiff_xy (decL m) hx).mpr hm
    · rintro ⟨hx, h1, h2⟩; have hps_yx := (hpayoff_eq [] y x hx).symm
      have h0 : leG [] x y := (hiff_xy [] hx).mp h1; refine ⟨hx, ?_⟩
      rcases h2 with hn0 | hm
      · rw [hps_yx] at hn0; exact Or.inl ⟨h0, hn0⟩
      · by_cases hyx : leG [] y x
        · exact Or.inr ⟨h0, hyx, (hiff_xy (decL m) hx).mp hm⟩
        · exact Or.inl ⟨h0, hyx⟩
  · constructor
    · rintro ⟨hx, hle⟩; refine ⟨?_, ?_⟩
      · rw [hps_xy []]; rcases hle with ⟨h0, _⟩ | ⟨h0, _, _⟩ <;> exact h0
      · rcases hle with ⟨_, hn0⟩ | ⟨_, _, hm⟩
        · left; exact (hiff_yx [] hx).mpr hn0
        · right; rw [hps_xy (decL m)]; exact hm
    · rintro ⟨h1, h2⟩; have hx : P x := by by_contra hnx; exact hnot_II_nil hnx h1
      rw [hps_xy []] at h1; refine ⟨hx, ?_⟩
      rcases h2 with hI | hII
      · exact Or.inl ⟨h1, (hiff_yx [] hx).mp hI⟩
      · rw [hps_xy (decL m)] at hII
        by_cases hyx : leG [] y x
        · exact Or.inr ⟨h1, hyx, hII⟩
        · exact Or.inl ⟨h1, hyx⟩

/-! #### 4.5. Scale Induction and Projective Basis Theorem -/
lemma lsigma_setNatZero {k : ℕ} (M : ℕ) {P : (ℕ → ℕ) → (ℕ → Baire) → Prop} (hP : LSigma k P) :
    LSigma k (fun v r => P (fun i => if i < M then 0 else v i) r) := by
  induction M generalizing P with
  | zero => exact hP.iff_ext fun v r => by simp
  | succ M ih =>
    have h0 : LSigma k (fun v _ => v M = 0) :=
      (show LSigma 0 (fun v _ => v M = 0) from
        ⟨.eq (.nvar M) (.const 0), trivial, fun _ _ => Iff.rfl⟩).mono (Nat.zero_le k)
    have hstep := LSigma.exNat M (h0.and hP); have h1 := ih hstep
    refine h1.iff_ext fun v r => ?_; constructor
    · rintro ⟨n, hn, hPn⟩; have hn0 : n = 0 := by simpa using hn
      subst hn0
      have heq : update (fun i => if i < M then 0 else v i) M 0 =
          fun i => if i < M + 1 then 0 else v i := by
        funext i
        by_cases h : i = M
        · subst h; simp
        · rw [uNe h]
          by_cases hlt : i < M
          · simp [hlt, lt_succ_of_lt hlt]
          · have hlt2 : ¬ i < M + 1 := by omega
            simp [hlt, hlt2]
      rwa [heq] at hPn
    · intro h; refine ⟨0, by simp, ?_⟩
      have heq : update (fun i => if i < M then 0 else v i) M 0 =
          fun i => if i < M + 1 then 0 else v i := by
        funext i
        by_cases h' : i = M
        · subst h'; simp
        · rw [uNe h']
          by_cases hlt : i < M
          · simp [hlt, lt_succ_of_lt hlt]
          · have hlt2 : ¬ i < M + 1 := by omega
            simp [hlt, hlt2]
      rwa [heq]
lemma lsigma_setRealZero {k : ℕ} (hk : 1 ≤ k) (M : ℕ) {P : (ℕ → ℕ) → (ℕ → Baire) → Prop}
    (hP : LSigma k P) :
    LSigma k (fun v r => P v (fun m => if m < M then (fun _ => 0) else r m)) := by
  obtain ⟨k', rfl⟩ := exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction M generalizing P with
  | zero => exact hP.iff_ext fun v r => by simp
  | succ M ih =>
    have h0 : LSigma (k' + 1) (fun _ r => ∀ n, r M n = 0) :=
      (show LSigma 0 (fun _ r => ∀ n, r M n = 0) from
        ⟨.allNat 0 (.eq (.app M (.nvar 0)) (.const 0)), trivial,
          fun v r => by simp [LSat, LEval]⟩).mono (Nat.zero_le _)
    have hstep := LSigma.contract_exReal M k' (h0.and hP); have h1 := ih hstep
    refine h1.iff_ext fun v r => ?_; constructor
    · rintro ⟨y, hy, hPy⟩; have hy0 : y = fun _ => 0 := funext fun n => by simpa using hy n
      subst hy0
      have heq : update (fun m => if m < M then (fun _ => 0) else r m) M (fun _ => 0) =
          fun m => if m < M + 1 then (fun _ => 0) else r m := by
        funext m
        by_cases h : m = M
        · subst h; simp
        · rw [uNe h]
          by_cases hlt : m < M
          · simp [hlt, lt_succ_of_lt hlt]
          · have hlt2 : ¬ m < M + 1 := by omega
            simp [hlt, hlt2]
      rwa [heq] at hPy
    · intro h; refine ⟨fun _ => 0, fun n => by simp, ?_⟩
      have heq : update (fun m => if m < M then (fun _ => 0) else r m) M (fun _ => 0) =
          fun m => if m < M + 1 then (fun _ => 0) else r m := by
        funext m
        by_cases h' : m = M
        · subst h'; simp
        · rw [uNe h']
          by_cases hlt : m < M
          · simp [hlt, lt_succ_of_lt hlt]
          · have hlt2 : ¬ m < M + 1 := by omega
            simp [hlt, hlt2]
      rwa [heq]
lemma upi_succ_eq_forall {k : ℕ} (hk : 1 ≤ k) {P : Baire → Prop} (hP : UPi (k + 1) P) :
    ∃ Q : Baire → Prop, USigma k Q ∧ ∀ x, P x ↔ ∀ α : Baire, Q (interleave x α) := by
  rcases hP with ⟨φ, hφ, hsat⟩
  cases φ with
  | allReal j ψ =>
    let r₀ : ℕ → Baire := fun _ _ => 0
    let Q (z : Baire) : Prop :=
      LSat (fun _ => 0) (update (update r₀ 0 (evenB z)) j (oddB z)) ψ
    have hiff : ∀ x, P x ↔ ∀ α : Baire, Q (interleave x α) := by
      intro x; have hs := hsat (fun _ => 0) (update r₀ 0 x)
      simp only [update_self, LSat] at hs; refine hs.trans (forall_congr' fun α => ?_)
      simp [Q, evenB_interleave, oddB_interleave]
    obtain ⟨k', rfl⟩ := exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hψ0 : LSigma (k' + 1) (fun v r => LSat v r ψ) := ⟨ψ, hφ, fun _ _ => Iff.rfl⟩
    have hψ1 : LSigma (k' + 1) (fun _ r => LSat (fun _ => 0) r ψ) :=
      (lsigma_setNatZero ψ.maxNat hψ0).iff_ext fun v r =>
        lsat_congr (fun i hi => by simp [hi]) (fun _ _ => rfl)
    let M := max ψ.maxReal (j + 1) + 1; let j1 := M + 1; let j2 := M + 2
    have hψ2 : LSigma (k' + 1) (fun _ r =>
        LSat (fun _ => 0) (update (update r 0 (r j1)) j (r j2)) ψ) := by
      have h1 := (hψ1.comp_update_real j j2).comp_update_real 0 j1
      refine h1.iff_ext fun v r => ?_; simp
    have hev : LSigma (k' + 1) (fun _ r => ∀ n, r j1 n = r M (n + n)) :=
      (show LSigma 0 (fun _ r => ∀ n, r j1 n = r M (n + n)) from
        ⟨.allNat 0 (.eq (.app j1 (.nvar 0)) (.app M (.add (.nvar 0) (.nvar 0)))), trivial,
          fun v r => by simp [LSat, LEval]⟩).mono (Nat.zero_le _)
    have hod : LSigma (k' + 1) (fun _ r => ∀ n, r j2 n = r M (n + n + 1)) :=
      (show LSigma 0 (fun _ r => ∀ n, r j2 n = r M (n + n + 1)) from
        ⟨.allNat 0 (.eq (.app j2 (.nvar 0)) (.app M (.add (.add (.nvar 0) (.nvar 0)) (.const 1)))),
          trivial, fun v r => by simp [LSat, LEval]⟩).mono (Nat.zero_le _)
    have hψ3 : LSigma (k' + 1) (fun _ r =>
        LSat (fun _ => 0) (update (update r 0 (evenB (r M))) j (oddB (r M))) ψ) := by
      have hc := LSigma.contract_exReal j1 k' (LSigma.contract_exReal j2 k' (hev.and (hod.and hψ2)))
      refine hc.iff_ext fun v r => ?_; constructor
      · rintro ⟨y1, y2, h1, h2, hsat'⟩
        have hy1 : y1 = evenB (r M) := funext fun n => by
          have := h1 n
          simp only [uNe (by omega : j1 ≠ j2), uNe (by omega : M ≠ j2),
            uNe (by omega : M ≠ j1), update_self] at this
          simpa [evenB, show 2 * n = n + n by omega] using this
        have hy2 : y2 = oddB (r M) := funext fun n => by
          have := h2 n
          simp only [uNe (by omega : M ≠ j2), uNe (by omega : M ≠ j1), update_self] at this
          simpa [oddB, show 2 * n + 1 = n + n + 1 by omega] using this
        subst hy1; subst hy2; refine (lsat_congr (fun _ _ => rfl) fun m hm => ?_).mp hsat'
        by_cases hmj : m = j
        · subst hmj; simp [update_self]
        · rw [uNe hmj, uNe hmj]
          by_cases hm0 : m = 0
          · subst hm0; simp [uNe (by omega : j1 ≠ j2), update_self]
          · simp [uNe hm0, uNe (by omega : m ≠ j1), uNe (by omega : m ≠ j2)]
      · intro hsat'; refine ⟨evenB (r M), oddB (r M), fun n => ?_, fun n => ?_, ?_⟩
        · simp [evenB, uNe (by omega : j1 ≠ j2), uNe (by omega : M ≠ j2),
                uNe (by omega : M ≠ j1), show 2 * n = n + n by omega]
        · simp [oddB, uNe (by omega : M ≠ j2),
                uNe (by omega : M ≠ j1), show 2 * n + 1 = n + n + 1 by omega]
        · refine (lsat_congr (fun _ _ => rfl) fun m hm => ?_).mpr hsat'
          by_cases hmj : m = j
          · subst hmj; simp [update_self]
          · rw [uNe hmj, uNe hmj]
            by_cases hm0 : m = 0
            · subst hm0; simp [uNe (by omega : j1 ≠ j2), update_self]
            · simp [uNe hm0, uNe (by omega : m ≠ j1), uNe (by omega : m ≠ j2)]
    have hψ4 : LSigma (k' + 1) (fun _ r => Q (r M)) := by
      refine (lsigma_setRealZero (by omega) M hψ3).iff_ext fun v r => ?_
      have hM : ¬ M < M := Nat.lt_irrefl M; simp only [hM, ↓reduceIte]
      refine lsat_congr (fun _ _ => rfl) fun m hm => ?_; have hmM : m < M := by omega
      by_cases hmj : m = j
      · subst hmj; simp
      · rw [uNe hmj, uNe hmj]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · simp [uNe hm0, hmM, r₀]
    have hQ_cx : USigma (k' + 1) Q := (hψ4.comp_update_real M 0).iff_ext fun _ _ => by simp
    exact ⟨Q, hQ_cx, hiff⟩
  | _ => exact hφ.elim
lemma usigma_succ_eq_exists {k : ℕ} (hk : 1 ≤ k) {Q : Baire → Prop} (hQ : USigma (k + 1) Q) :
    ∃ P : Baire → Prop, UPi k P ∧ ∀ x, Q x ↔ ∃ α : Baire, P (interleave x α) := by
  rcases upi_succ_eq_forall hk (show UPi (k + 1) (fun x => ¬ Q x) from hQ.not) with ⟨P0, hP0, hiff⟩
  refine ⟨fun z => ¬ P0 z, hP0.not, fun x => ?_⟩; have h := not_congr (hiff x)
  rw [not_not, not_forall] at h; exact h
lemma scale_induction (hPD : ProjectiveDeterminacy) :
    ∀ n : ℕ,
      (∀ P, UPi (2 * n + 1) P → HasPiScale (2 * n + 1) P) ∧
      (∀ Q, USigma (2 * n + 2) Q → HasSigmaScale (2 * n + 2) Q) := by
  intro n
  induction n with
  | zero =>
    have h1 : ∀ P, UPi 1 P → HasPiScale 1 P := fun P hP => upi1_hasScale hP
    refine ⟨h1, fun Q hQ => ?_⟩
    rcases usigma_succ_eq_exists (k := 1) (le_refl 1) hQ with ⟨P, hP, hiff⟩
    have hsc := hasPiScale_proj_sigmaScale (le_refl 1) hP (h1 P hP)
    have heq : (fun x => ∃ α : Baire, P (interleave x α)) = Q :=
      funext fun x => propext (hiff x).symm
    rwa [heq] at hsc
  | succ n ih =>
    have h1 : ∀ P, UPi (2 * (n + 1) + 1) P → HasPiScale (2 * (n + 1) + 1) P := by
      intro P hP; have hP' : UPi ((2 * n + 2) + 1) P := hP
      rcases upi_succ_eq_forall (by omega : 1 ≤ 2 * n + 2) hP' with ⟨Q, hQ, hiff⟩
      have hsc := hasSigmaScale_univ_piScale hPD (by omega : 2 ≤ 2 * n + 2) hQ (ih.2 Q hQ)
      have heq : (fun x => ∀ α : Baire, Q (interleave x α)) = P :=
        funext fun x => propext (hiff x).symm
      rwa [heq] at hsc
    refine ⟨h1, fun Q hQ => ?_⟩; have hQ' : USigma ((2 * (n + 1) + 1) + 1) Q := hQ
    rcases usigma_succ_eq_exists (by omega : 1 ≤ 2 * (n + 1) + 1) hQ' with ⟨P, hP, hiff⟩
    have hsc := hasPiScale_proj_sigmaScale (by omega : 1 ≤ 2 * (n + 1) + 1) hP (h1 P hP)
    have heq : (fun x => ∃ α : Baire, P (interleave x α)) = Q :=
      funext fun x => propext (hiff x).symm
    rwa [heq] at hsc
lemma projective_basis (hPD : ProjectiveDeterminacy) {n : ℕ} {Q : Baire → Prop}
    (hQ : USigma (2 * n + 2) Q) (hne : ∃ x, Q x) :
    ∃ (y₀ : Baire) (ψ : LForm), Q y₀ ∧ ∀ v r, LSat v r ψ ↔ r 0 = y₀ := by
  have hk1 : 1 ≤ 2 * n + 1 := by omega
  rcases usigma_succ_eq_exists hk1 hQ with ⟨P, hP, hQP⟩
  have hPne : ∃ z, P z := by
    rcases hne with ⟨x, hx⟩; rcases (hQP x).mp hx with ⟨y, hy⟩; exact ⟨interleave x y, hy⟩
  rcases (scale_induction hPD n).1 P hP with ⟨S, R, S_, hR, hS_, hEq⟩
  have hmin_ex : ∀ m, ∃ z, P z ∧ ∀ w, P w → leLex S m z w := fun m =>
    exists_min_leLex S m (fun _ h => h) hPne
  choose zs hzs using hmin_ex
  have hPzs : ∀ m, P (zs m) := fun m => (hzs m).1
  have hzs_stab : ∀ m i, m ≤ i → ∀ r ≤ m, eqNorm S r (zs i) (zs m) ∧ zs i r = zs m r := by
    intro m i hmi
    have h1 : leLex S m (zs i) (zs m) := leLex_refine S hmi ((hzs i).2 (zs m) (hPzs m))
    have h2 : leLex S m (zs m) (zs i) := (hzs m).2 (zs i) (hPzs i)
    rcases h1 with hlt | heq
    · exact (((ltLex_iff S m (hPzs i) (hPzs m)).mp hlt).2 h2).elim
    · exact heq
  let zStar : Baire := fun r => zs r r
  have hz_conv : ∀ r, ∃ M, ∀ i ≥ M, zs i r = zStar r := fun r =>
    ⟨r, fun i hi => (hzs_stab r i hi r (le_refl r)).2⟩
  have hz_norm : ∀ m, ∃ M, ∀ i ≥ M, ∀ j ≥ M, S.le m (zs i) (zs j) := fun m =>
    ⟨m, fun i hi j hj =>
      S.trans m _ _ _ (hPzs i) (hPzs m) (hPzs j)
        (hzs_stab m i hi m (le_refl m)).1.1 (hzs_stab m j hj m (le_refl m)).1.2⟩
  rcases S.limit zs zStar hPzs hz_conv hz_norm with ⟨hPzStar, hLimLe⟩
  have hzStar_min : ∀ m w, P w → leLex S m zStar w := by
    intro m w hw
    have hle_m : leLex S m zStar (zs m) := by
      have hr_le : ∀ r ≤ m, S.le r zStar (zs m) ∧ zStar r = zs m r := fun r hr =>
        ⟨hLimLe r m (fun i hi j hj =>
          S.trans r _ _ _ (hPzs i) (hPzs r) (hPzs j)
            (hzs_stab r i (le_trans hr hi) r (le_refl r)).1.1
            (hzs_stab r j (le_trans hr hj) r (le_refl r)).1.2),
         (hzs_stab r m hr r (le_refl r)).2.symm⟩
      by_cases hall : ∀ r ≤ m, S.le r (zs m) zStar
      · exact Or.inr fun r hr => ⟨⟨(hr_le r hr).1, hall r hr⟩, (hr_le r hr).2⟩
      · have hex : ∃ r, r ≤ m ∧ ¬ S.le r (zs m) zStar := by
          rw [not_forall] at hall; rcases hall with ⟨r, hr⟩
          rw [Classical.not_imp] at hr; exact ⟨r, hr⟩
        let r₀ := Nat.find hex; rcases Nat.find_spec hex with ⟨hr₀, hnr₀⟩
        refine Or.inl ⟨r₀, hr₀, fun j hj => ?_, Or.inl ⟨(hr_le r₀ hr₀).1, hnr₀⟩⟩
        have hge : S.le j (zs m) zStar := by
          by_contra hnj; exact Nat.find_min hex hj ⟨le_trans (le_of_lt hj) hr₀, hnj⟩
        exact ⟨⟨(hr_le j (le_trans (le_of_lt hj) hr₀)).1, hge⟩,
               (hr_le j (le_trans (le_of_lt hj) hr₀)).2⟩
    exact leLex_trans S m hPzStar (hPzs m) hw hle_m ((hzs m).2 w hw)
  have hlex_eq := lex_definable_aux hk1 S hEq; have hlex_cx := lex_pi_complexity hk1 hR hS_
  set R_lt : ℕ → Baire → Baire → Prop := fun m x y => R m x y ∧ ¬ S_ m y x
  set S_lt : ℕ → Baire → Baire → Prop := fun m x y => S_ m x y ∧ ¬ R m y x
  set R_lex : ℕ → Baire → Baire → Prop := fun m x y =>
    R 0 x y ∧
      ((∃ i ≤ m, (∀ j < i, R j x y ∧ R j y x ∧ x j = y j) ∧
        (R_lt i x y ∨ (R i x y ∧ R i y x ∧ x i < y i))) ∨
       (∀ i ≤ m, R i x y ∧ R i y x ∧ x i = y i))
  set S_lex : ℕ → Baire → Baire → Prop := fun m x y =>
    S_ 0 x y ∧
      ((∃ i ≤ m, (∀ j < i, S_ j x y ∧ S_ j y x ∧ x j = y j) ∧
        (S_lt i x y ∨ (S_ i x y ∧ S_ i y x ∧ x i < y i))) ∨
       (∀ i ≤ m, S_ i x y ∧ S_ i y x ∧ x i = y i))
  set S_lex_lt : ℕ → Baire → Baire → Prop := fun m x y => S_lex m x y ∧ ¬ R_lex m y x
  have hSlex_lt_cx : RSigma (2 * n + 1) S_lex_lt := hlex_cx.2.2.2
  have hzStar_char : ∀ z : Baire, z = zStar ↔ P z ∧ ∀ m w, ¬ S_lex_lt m w z := by
    intro z; constructor
    · rintro rfl; refine ⟨hPzStar, fun m w hlt => ?_⟩
      rcases (hlex_eq.2 m w zStar hPzStar).2.mpr hlt with ⟨hw, hlt'⟩
      exact ((ltLex_iff S m hw hPzStar).mp hlt').2 (hzStar_min m w hw)
    · rintro ⟨hz, hmin⟩
      funext m
      have hle1 : leLex S m z zStar := by
        rcases leLex_total S m hz hPzStar with h | h
        · exact h
        · by_contra hn
          have hlt : ltLex S m zStar z := (ltLex_iff S m hPzStar hz).mpr ⟨h, hn⟩
          exact hmin m zStar ((hlex_eq.2 m zStar z hz).2.mp ⟨hPzStar, hlt⟩)
      have hle2 : leLex S m zStar z := hzStar_min m z hz
      rcases hle1 with hlt | heq
      · exact (((ltLex_iff S m hz hPzStar).mp hlt).2 hle2).elim
      · exact (heq m (le_refl m)).2
  have hzStar_cx : UPi (2 * n + 1) (fun z => z = zStar) := by
    have hsw : LPi (2 * n + 1) (fun v r => ¬ S_lex_lt (v 0) (r 1) (r 0)) :=
      (((hSlex_lt_cx.not.comp_update_real 0 2).comp_update_real 1 0).comp_update_real 2 1).iff_ext
        fun _ _ => by simp
    have hall : LPi (2 * n + 1) (fun _ r => ∀ m w, ¬ S_lex_lt m w (r 0)) := by
      have h1 := LPi.allNat 0 (LPi.contract_allReal 1 hsw); refine h1.iff_ext fun v r => ?_; simp
    exact (hP.and hall).iff_ext fun _ r => (hzStar_char (r 0)).symm
  let y₀ : Baire := evenB zStar
  have hQy₀ : Q y₀ := (hQP y₀).mpr ⟨oddB zStar, by rw [interleave_evenB_oddB]; exact hPzStar⟩
  rcases hzStar_cx.comp_update_real 0 1 with ⟨φz, _, hφz⟩
  have hφz' : ∀ v r, LSat v r φz ↔ r 1 = zStar := fun v r => by
    have := hφz v r; simpa using this.symm
  let ψ : LForm :=
    .exReal 1 (.and (.allNat 0 (.eq (.app 0 (.nvar 0)) (.app 1 (.add (.nvar 0) (.nvar 0))))) φz)
  refine ⟨y₀, ψ, hQy₀, fun v r => ?_⟩
  simp only [ψ, LSat, LEval, hφz', uNe (by omega : 0 ≠ 1), update_self]; constructor
  · rintro ⟨z, hz1, rfl⟩
    funext k
    simpa [y₀, evenB, show 2 * k = k + k by omega] using hz1 k
  · intro hr0
    exact ⟨zStar, fun k => by rw [hr0]; simp [y₀, evenB, show 2 * k = k + k by omega], rfl⟩

/-! ### Section 5: Second-Order Logic Basics, Graph Coding `A_graph`, and Translations -/

/-! #### 5.1. Isomorphism Invariance, Closedness, and Countability of SOL -/
def StructIso {σ : FinSig} {A B : Type} (S : Struct σ A) (T : Struct σ B) (e : A ≃ B) : Prop :=
  (∀ i v, S.rel i v ↔ T.rel i (e ∘ v)) ∧ (∀ j v, e (S.func j v) = T.func j (e ∘ v))
def trStr {σ : FinSig} {A B : Type} (S : Struct σ A) (e : A ≃ B) : Struct σ B where
  rel := fun i v => S.rel i (e.symm ∘ v)
  func := fun j v => e (S.func j (e.symm ∘ v))
lemma iso_tr {σ : FinSig} {A B : Type} (S : Struct σ A) (e : A ≃ B) :
    StructIso S (trStr S e) e := by
  refine ⟨fun i v => ?_, fun j v => ?_⟩
  · have h : e.symm ∘ (e ∘ v) = v := funext fun k => e.symm_apply_apply (v k); simp [trStr, h]
  · have h : e.symm ∘ (e ∘ v) = v := funext fun k => e.symm_apply_apply (v k); simp [trStr, h]
lemma structIso_of_binIso {A B : Type} {S : Struct binSig A} {T : Struct binSig B}
    (h : BinIso S T) : ∃ e : A ≃ B, StructIso S T e := by
  rcases h with ⟨e, he⟩; refine ⟨e, fun i v => ?_, fun j => j.elim0⟩
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  have hv : v = ![v 0, v 1] := by funext k; fin_cases k <;> rfl
  have hev : e ∘ v = ![e (v 0), e (v 1)] := by funext k; fin_cases k <;> rfl
  rw [hev, hv]; exact he (v 0) (v 1)
def mapRelEnv {A B : Type} (e : A ≃ B) (vRel : (r : ℕ) → ℕ → (Fin r → A) → Prop) :
    (r : ℕ) → ℕ → (Fin r → B) → Prop :=
  fun r k v => vRel r k (e.symm ∘ v)
def mapFunEnv {A B : Type} (e : A ≃ B) (vFun : (r : ℕ) → ℕ → (Fin r → A) → A) :
    (r : ℕ) → ℕ → (Fin r → B) → B :=
  fun r k v => e (vFun r k (e.symm ∘ v))
lemma mapRelEnv_update {A B : Type} (e : A ≃ B) (vRel : (r : ℕ) → ℕ → (Fin r → A) → Prop)
    (r k : ℕ) (R : (Fin r → A) → Prop) :
    mapRelEnv e (fun r' => if h : r' = r then h ▸ update (vRel r) k R else vRel r') =
      fun r' => if h : r' = r then
        h ▸ update (mapRelEnv e vRel r) k (fun v => R (e.symm ∘ v))
      else mapRelEnv e vRel r' := by
  funext r' k' v
  by_cases h : r' = r
  · subst h
    by_cases hk : k' = k <;> simp [mapRelEnv, hk]
  · simp [mapRelEnv, h]
lemma mapFunEnv_update {A B : Type} (e : A ≃ B) (vFun : (r : ℕ) → ℕ → (Fin r → A) → A)
    (r k : ℕ) (F : (Fin r → A) → A) :
    mapFunEnv e (fun r' => if h : r' = r then h ▸ update (vFun r) k F else vFun r') =
      fun r' => if h : r' = r then
        h ▸ update (mapFunEnv e vFun r) k (fun v => e (F (e.symm ∘ v)))
      else mapFunEnv e vFun r' := by
  funext r' k' v
  by_cases h : r' = r
  · subst h
    by_cases hk : k' = k <;> simp [mapFunEnv, hk]
  · simp [mapFunEnv, h]
lemma evalTerm_iso {σ : FinSig} {A B : Type} {S : Struct σ A} {T : Struct σ B} {e : A ≃ B}
    (hIso : StructIso S T e) (vObj : ℕ → A) (vFun : (r : ℕ) → ℕ → (Fin r → A) → A)
    (t : SOLTerm σ) :
    e (evalTerm S vObj vFun t) = evalTerm T (e ∘ vObj) (mapFunEnv e vFun) t := by
  induction t with
  | var k => rfl
  | func j args ih =>
    dsimp [evalTerm]; rw [hIso.2 j]
    congr 1; funext i; exact ih i
  | funVar r k args ih =>
    dsimp [evalTerm, mapFunEnv]
    congr 1; congr 1; funext i
    change evalTerm S vObj vFun (args i) =
      e.symm (evalTerm T (e ∘ vObj) (mapFunEnv e vFun) (args i))
    rw [← ih i, e.symm_apply_apply]
lemma sat_iso {σ : FinSig} {A B : Type} {S : Struct σ A} {T : Struct σ B} {e : A ≃ B}
    (hIso : StructIso S T e) (φ : SOLFormula σ) :
    ∀ (vObj : ℕ → A) (vRel : (r : ℕ) → ℕ → (Fin r → A) → Prop)
      (vFun : (r : ℕ) → ℕ → (Fin r → A) → A),
      Sat S vObj vRel vFun φ ↔ Sat T (e ∘ vObj) (mapRelEnv e vRel) (mapFunEnv e vFun) φ := by
  induction φ with
  | eq t₁ t₂ =>
    intro vObj vRel vFun; simp only [Sat, ← evalTerm_iso hIso, e.apply_eq_iff_eq]
  | rel i args =>
    intro vObj vRel vFun; dsimp [Sat]; rw [hIso.1 i]
    have heq : (e ∘ fun idx => evalTerm S vObj vFun (args idx)) =
        (fun idx => evalTerm T (e ∘ vObj) (mapFunEnv e vFun) (args idx)) :=
      funext fun idx => evalTerm_iso hIso vObj vFun (args idx)
    rw [heq]
  | relVar r k args =>
    intro vObj vRel vFun; dsimp [Sat, mapRelEnv]
    have heq : (e.symm ∘ fun idx => evalTerm T (e ∘ vObj) (mapFunEnv e vFun) (args idx)) =
        (fun idx => evalTerm S vObj vFun (args idx)) :=
      funext fun idx => by
        change e.symm (evalTerm T (e ∘ vObj) (mapFunEnv e vFun) (args idx)) = _
        rw [← evalTerm_iso hIso, e.symm_apply_apply]
    rw [heq]
  | not ψ ih => intro vObj vRel vFun; exact not_congr (ih vObj vRel vFun)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro vObj vRel vFun; exact and_congr (ih₁ vObj vRel vFun) (ih₂ vObj vRel vFun)
  | allObj k ψ ih =>
    intro vObj vRel vFun; dsimp [Sat]; constructor
    · intro h b
      have hupd : e ∘ update vObj k (e.symm b) = update (e ∘ vObj) k b := by
        funext m; by_cases hm : m = k <;> simp [Function.comp_def, hm]
      rw [← hupd]; exact (ih _ vRel vFun).mp (h (e.symm b))
    · intro h a
      have hupd : e ∘ update vObj k a = update (e ∘ vObj) k (e a) := by
        funext m; by_cases hm : m = k <;> simp [Function.comp_def, hm]
      exact (ih _ vRel vFun).mpr (hupd ▸ h (e a))
  | allRel r k ψ ih =>
    intro vObj vRel vFun; dsimp [Sat]; constructor
    · intro h R'; let R : (Fin r → A) → Prop := fun v => R' (e ∘ v)
      have h1 := (ih vObj _ vFun).mp (h R); rw [mapRelEnv_update] at h1
      have hR : (fun v => R (e.symm ∘ v)) = R' := by
        funext v; simp [R, Function.comp_def]
      rwa [hR] at h1
    · intro h R; have h1 := h (fun v => R (e.symm ∘ v))
      rw [← mapRelEnv_update] at h1; exact (ih vObj _ vFun).mpr h1
  | allFun r k ψ ih =>
    intro vObj vRel vFun; dsimp [Sat]; constructor
    · intro h F'; let F : (Fin r → A) → A := fun v => e.symm (F' (e ∘ v))
      have h1 := (ih vObj vRel _).mp (h F); rw [mapFunEnv_update] at h1
      have hF : (fun v => e (F (e.symm ∘ v))) = F' := by
        funext v; simp [F, Function.comp_def]
      rwa [hF] at h1
    · intro h F; have h1 := h (fun v => e (F (e.symm ∘ v)))
      rw [← mapFunEnv_update] at h1; exact (ih vObj vRel _).mpr h1
lemma models_iso {σ : FinSig} {A B : Type} {S : Struct σ A} {T : Struct σ B} {e : A ≃ B}
    (hIso : StructIso S T e) (φ : SOLFormula σ) : Models S φ ↔ Models T φ := by
  constructor
  · intro h vObj vRel vFun
    have h1 := (sat_iso hIso φ (e.symm ∘ vObj) (mapRelEnv e.symm vRel) (mapFunEnv e.symm vFun)).mp
      (h _ _ _)
    have ho : e ∘ (e.symm ∘ vObj) = vObj := funext fun k => e.apply_symm_apply _
    have hr : mapRelEnv e (mapRelEnv e.symm vRel) = vRel := by
      funext r k v; dsimp [mapRelEnv]; congr 1; funext i; exact e.apply_symm_apply _
    have hf : mapFunEnv e (mapFunEnv e.symm vFun) = vFun := by
      funext r k v; dsimp [mapFunEnv]
      have : (e ∘ (e.symm ∘ v)) = v := funext fun i => e.apply_symm_apply _
      rw [this, e.apply_symm_apply]
    rwa [ho, hr, hf] at h1
  · intro h vObj vRel vFun; exact (sat_iso hIso φ vObj vRel vFun).mpr (h _ _ _)
lemma binIso_solEquiv {A B : Type} {S : Struct binSig A} {T : Struct binSig B}
    (h : BinIso S T) : SOLEquiv S T := by
  rcases structIso_of_binIso h with ⟨e, he⟩; intro φ _; exact models_iso he φ
lemma evalTerm_eq_of_agree {σ : FinSig} {M : Type} (S : Struct σ M)
    {bObj : Finset ℕ} {bFun : Finset (ℕ × ℕ)} {t : SOLTerm σ} (ht : termClosed bObj bFun t)
    {vObj vObj' : ℕ → M} {vFun vFun' : (r : ℕ) → ℕ → (Fin r → M) → M}
    (hObj : ∀ k ∈ bObj, vObj k = vObj' k)
    (hFun : ∀ r k, (r, k) ∈ bFun → vFun r k = vFun' r k) :
    evalTerm S vObj vFun t = evalTerm S vObj' vFun' t := by
  induction t with
  | var k => exact hObj k ht
  | func j args ih =>
    dsimp [evalTerm]; congr 1; funext i; exact ih i (ht i)
  | funVar r k args ih =>
    dsimp [evalTerm]; rw [hFun r k ht.1]
    congr 1; funext i; exact ih i (ht.2 i)
lemma sat_eq_of_agree {σ : FinSig} {M : Type} (S : Struct σ M) (φ : SOLFormula σ) :
    ∀ {bObj : Finset ℕ} {bRel bFun : Finset (ℕ × ℕ)},
      formulaClosed bObj bRel bFun φ →
      ∀ {vObj vObj' : ℕ → M}
        {vRel vRel' : (r : ℕ) → ℕ → (Fin r → M) → Prop}
        {vFun vFun' : (r : ℕ) → ℕ → (Fin r → M) → M},
        (∀ k ∈ bObj, vObj k = vObj' k) →
        (∀ r k, (r, k) ∈ bRel → vRel r k = vRel' r k) →
        (∀ r k, (r, k) ∈ bFun → vFun r k = vFun' r k) →
        (Sat S vObj vRel vFun φ ↔ Sat S vObj' vRel' vFun' φ) := by
  induction φ with
  | eq t₁ t₂ =>
    intro bObj bRel bFun h vObj vObj' vRel vRel' vFun vFun' ho _ hf
    simp only [Sat, evalTerm_eq_of_agree S h.1 ho hf, evalTerm_eq_of_agree S h.2 ho hf]
  | rel i args =>
    intro bObj bRel bFun h vObj vObj' vRel vRel' vFun vFun' ho _ hf; dsimp [Sat]
    have heq : (fun idx => evalTerm S vObj vFun (args idx)) =
        (fun idx => evalTerm S vObj' vFun' (args idx)) :=
      funext fun idx => evalTerm_eq_of_agree S (h idx) ho hf
    rw [heq]
  | relVar r k args =>
    intro bObj bRel bFun h vObj vObj' vRel vRel' vFun vFun' ho hr hf; dsimp [Sat]; rw [hr r k h.1]
    have heq : (fun idx => evalTerm S vObj vFun (args idx)) =
        (fun idx => evalTerm S vObj' vFun' (args idx)) :=
      funext fun idx => evalTerm_eq_of_agree S (h.2 idx) ho hf
    rw [heq]
  | not ψ ih =>
    intro bObj bRel bFun h vObj vObj' vRel vRel' vFun vFun' ho hr hf
    exact not_congr (ih h ho hr hf)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro bObj bRel bFun h vObj vObj' vRel vRel' vFun vFun' ho hr hf
    exact and_congr (ih₁ h.1 ho hr hf) (ih₂ h.2 ho hr hf)
  | allObj k ψ ih =>
    intro bObj bRel bFun h vObj vObj' vRel vRel' vFun vFun' ho hr hf
    refine forall_congr' fun a => ih h (fun m hm => ?_) hr hf
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · simp
    · by_cases hmk : m = k
      · subst hmk; simp
      · simp [uNe hmk, ho m hm']
  | allRel r k ψ ih =>
    intro bObj bRel bFun h vObj vObj' vRel vRel' vFun vFun' ho hr hf
    refine forall_congr' fun R => ih h ho (fun r' k' hm => ?_) hf
    rcases Finset.mem_insert.mp hm with heq | hm'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
    · by_cases hrr : r' = r
      · subst hrr
        by_cases hkk : k' = k
        · subst hkk; simp
        · simp [uNe hkk, hr r' k' hm']
      · simp [hrr, hr r' k' hm']
  | allFun r k ψ ih =>
    intro bObj bRel bFun h vObj vObj' vRel vRel' vFun vFun' ho hr hf
    refine forall_congr' fun F => ih h ho hr (fun r' k' hm => ?_)
    rcases Finset.mem_insert.mp hm with heq | hm'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
    · by_cases hrr : r' = r
      · subst hrr
        by_cases hkk : k' = k
        · subst hkk; simp
        · simp [uNe hkk, hf r' k' hm']
      · simp [hrr, hf r' k' hm']
lemma models_iff_sat {σ : FinSig} {M : Type} (S : Struct σ M) {φ : SOLFormula σ}
    (hSent : IsSentence φ) (a₀ : M) :
    Models S φ ↔ Sat S (fun _ => a₀) (fun _ _ _ => False) (fun _ _ _ => a₀) φ :=
  ⟨fun h => h _ _ _, fun h vObj vRel vFun =>
    (sat_eq_of_agree S φ hSent (fun _ hm => (notMem_empty _ hm).elim)
      (fun _ _ hm => (notMem_empty _ hm).elim)
      (fun _ _ hm => (notMem_empty _ hm).elim)).mp h⟩
lemma encodeList_inj : Function.Injective encL := fun a b h => by
  have := congrArg decL h; simpa [decL_encL] using this
def encSOLTerm {σ : FinSig} : SOLTerm σ → ℕ
  | .var k => cPair 0 k
  | .func j args =>
    cPair 1 (cPair j.1 (encL (List.ofFn fun i => encSOLTerm (args i))))
  | .funVar r k args =>
    cPair 2 (cPair r (cPair k (encL (List.ofFn fun i => encSOLTerm (args i)))))
lemma encSOLTerm_inj {σ : FinSig} : Function.Injective (encSOLTerm (σ := σ)) := by
  intro t₁
  induction t₁ with
  | var k₁ =>
    intro t₂ h
    cases t₂ with
    | var k₂ => exact congrArg SOLTerm.var (cPair_inj h).2
    | func _ _ => exact (by have := (cPair_inj h).1; omega)
    | funVar _ _ _ => exact (by have := (cPair_inj h).1; omega)
  | func j₁ a₁ ih =>
    intro t₂ h
    cases t₂ with
    | var _ => exact (by have := (cPair_inj h).1; omega)
    | func j₂ a₂ =>
      have h1 := cPair_inj (cPair_inj h).2; have hj : j₁ = j₂ := Fin.ext h1.1; subst hj
      have hl : List.ofFn (fun i => encSOLTerm (a₁ i)) = List.ofFn (fun i => encSOLTerm (a₂ i)) :=
        encodeList_inj h1.2
      have ha : a₁ = a₂ := funext fun i => ih i (congrFun (List.ofFn_inj.mp hl) i); rw [ha]
    | funVar _ _ _ => exact (by have := (cPair_inj h).1; omega)
  | funVar r₁ k₁ a₁ ih =>
    intro t₂ h
    cases t₂ with
    | var _ => exact (by have := (cPair_inj h).1; omega)
    | func _ _ => exact (by have := (cPair_inj h).1; omega)
    | funVar r₂ k₂ a₂ =>
      have h1 := cPair_inj (cPair_inj h).2; have hr : r₁ = r₂ := h1.1
      subst hr; have h2 := cPair_inj h1.2; have hk : k₁ = k₂ := h2.1; subst hk
      have hl : List.ofFn (fun i => encSOLTerm (a₁ i)) = List.ofFn (fun i => encSOLTerm (a₂ i)) :=
        encodeList_inj h2.2
      have ha : a₁ = a₂ := funext fun i => ih i (congrFun (List.ofFn_inj.mp hl) i); rw [ha]
def encSOLForm {σ : FinSig} : SOLFormula σ → ℕ
  | .eq t₁ t₂ => cPair 0 (cPair (encSOLTerm t₁) (encSOLTerm t₂))
  | .rel i args =>
    cPair 1 (cPair i.1 (encL (List.ofFn fun idx => encSOLTerm (args idx))))
  | .relVar r k args =>
    cPair 2 (cPair r (cPair k (encL (List.ofFn fun idx => encSOLTerm (args idx)))))
  | .not φ => cPair 3 (encSOLForm φ)
  | .and φ ψ => cPair 4 (cPair (encSOLForm φ) (encSOLForm ψ))
  | .allObj k φ => cPair 5 (cPair k (encSOLForm φ))
  | .allRel r k φ => cPair 6 (cPair r (cPair k (encSOLForm φ)))
  | .allFun r k φ => cPair 7 (cPair r (cPair k (encSOLForm φ)))
lemma encSOLForm_inj {σ : FinSig} : Function.Injective (encSOLForm (σ := σ)) := by
  intro φ₁
  induction φ₁ with
  | eq t₁ t₂ =>
    intro φ₂ h; cases φ₂ with
    | eq s₁ s₂ =>
      have h1 := cPair_inj (cPair_inj h).2; rw [encSOLTerm_inj h1.1, encSOLTerm_inj h1.2]
    | _ => exact (by have := (cPair_inj h).1; omega)
  | rel i₁ a₁ =>
    intro φ₂ h; cases φ₂ with
    | rel i₂ a₂ =>
      have h1 := cPair_inj (cPair_inj h).2; have hi : i₁ = i₂ := Fin.ext h1.1; subst hi
      have hl := List.ofFn_inj.mp (encodeList_inj h1.2)
      have ha : a₁ = a₂ := funext fun idx => encSOLTerm_inj (congrFun hl idx); rw [ha]
    | _ => exact (by have := (cPair_inj h).1; omega)
  | relVar r₁ k₁ a₁ =>
    intro φ₂ h; cases φ₂ with
    | relVar r₂ k₂ a₂ =>
      have h1 := cPair_inj (cPair_inj h).2; have hr : r₁ = r₂ := h1.1; subst hr
      have h2 := cPair_inj h1.2; have hk : k₁ = k₂ := h2.1; subst hk
      have hl := List.ofFn_inj.mp (encodeList_inj h2.2)
      have ha : a₁ = a₂ := funext fun idx => encSOLTerm_inj (congrFun hl idx); rw [ha]
    | _ => exact (by have := (cPair_inj h).1; omega)
  | not ψ₁ ih =>
    intro φ₂ h; cases φ₂ with
    | not ψ₂ => exact congrArg SOLFormula.not (ih (cPair_inj h).2)
    | _ => exact (by have := (cPair_inj h).1; omega)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro φ₂ h; cases φ₂ with
    | and χ₁ χ₂ =>
      have h1 := cPair_inj (cPair_inj h).2; rw [ih₁ h1.1, ih₂ h1.2]
    | _ => exact (by have := (cPair_inj h).1; omega)
  | allObj k₁ ψ₁ ih =>
    intro φ₂ h; cases φ₂ with
    | allObj k₂ ψ₂ =>
      have h1 := cPair_inj (cPair_inj h).2; rw [h1.1, ih h1.2]
    | _ => exact (by have := (cPair_inj h).1; omega)
  | allRel r₁ k₁ ψ₁ ih =>
    intro φ₂ h; cases φ₂ with
    | allRel r₂ k₂ ψ₂ =>
      have h1 := cPair_inj (cPair_inj h).2; have h2 := cPair_inj h1.2; rw [h1.1, h2.1, ih h2.2]
    | _ => exact (by have := (cPair_inj h).1; omega)
  | allFun r₁ k₁ ψ₁ ih =>
    intro φ₂ h; cases φ₂ with
    | allFun r₂ k₂ ψ₂ =>
      have h1 := cPair_inj (cPair_inj h).2; have h2 := cPair_inj h1.2; rw [h1.1, h2.1, ih h2.2]
    | _ => exact (by have := (cPair_inj h).1; omega)
instance instCountableSOLFormula (σ : FinSig) : Countable (SOLFormula σ) :=
  encSOLForm_inj.countable

/-! #### 5.2. Graph Coding `A_graph x` and `E0` Invariance -/
abbrev Dom := List ℕ × (ℕ ⊕ ℕ)
def domToN (p : Dom) : ℕ :=
  cPair (encL p.1) (match p.2 with | .inl n => 2 * n | .inr n => 2 * n + 1)
def nToDom (k : ℕ) : Dom :=
  let q := cUnp k
  (decL q.1, if q.2 % 2 = 0 then .inl (q.2 / 2) else .inr (q.2 / 2))
lemma natToDom_domToNat (p : Dom) : nToDom (domToN p) = p := by
  rcases p with ⟨s, n | n⟩
  · simp [domToN, nToDom, cUnp_cP, decL_encL]
  · simp [domToN, nToDom, cUnp_cP, decL_encL,
          show (2 * n + 1) / 2 = n by omega]
lemma domToNat_natToDom (k : ℕ) : domToN (nToDom k) = k := by
  dsimp [domToN, nToDom]; rw [encL_decL]
  split_ifs with h <;> dsimp only []
  · rw [show 2 * ((cUnp k).2 / 2) = (cUnp k).2 by omega, cP_cUnp]
  · rw [show 2 * ((cUnp k).2 / 2) + 1 = (cUnp k).2 by omega, cP_cUnp]
def domEqN : Dom ≃ ℕ where
  toFun := domToN
  invFun := nToDom
  left_inv := natToDom_domToNat
  right_inv := domToNat_natToDom
def graphEdge (x : Baire) (p q : Dom) : Prop :=
  p.1 = q.1 ∧
    ((p.2 = .inl 0 ∧ q.2 = .inl 0) ∨
     (∃ n, p.2 = .inl n ∧ q.2 = .inl (n + 1)) ∨
     (∃ n, p.2 = .inl n ∧ q.2 = .inr n) ∨
     (∃ n, p.2 = .inr n ∧ q.2 = .inl (patch x p.1 n)))
def A_graph (x : Baire) : Struct binSig Dom where
  rel := fun _ v => graphEdge x (v 0) (v 1)
  func := fun j => j.elim0
def A_nat (x : Baire) : Struct binSig ℕ := trStr (A_graph x) domEqN
lemma e0_binIso {x y : Baire} (hxy : E0 x y) : BinIso (A_graph x) (A_graph y) := by
  let Fiber (w z : Baire) := {s : List ℕ // patch w s = z}
  have hFibInf : ∀ w z, E0 w z → Infinite (Fiber w z) := by
    rintro w z ⟨N, hN⟩; refine Infinite.of_injective (fun k : ℕ => ⟨takeP z (N + k), ?_⟩) ?_
    · funext n
      dsimp [patch]
      split_ifs with h
      · exact takePrefix_getElem z (N + k) n h
      · rw [takePrefix_length] at h; exact hN n (by omega)
    · intro k₁ k₂ heq; have hlen := congrArg (fun a : Fiber w z => a.1.length) heq
      simp only [takePrefix_length] at hlen; omega
  let C := {z : Baire // E0 x z}
  have heFib : ∀ z : C, Nonempty (Fiber x z.1 ≃ Fiber y z.1) := fun z => by
    haveI : Infinite (Fiber x z.1) := hFibInf x z.1 z.2
    haveI : Infinite (Fiber y z.1) := hFibInf y z.1 (E0_trans (E0_symm hxy) z.2)
    exact Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 (Fiber x z.1)).trans
      (Cardinal.mk_eq_aleph0 (Fiber y z.1)).symm)
  let eFib (z : C) : Fiber x z.1 ≃ Fiber y z.1 := Classical.choice (heFib z)
  let eX : List ℕ ≃ Σ z : C, Fiber x z.1 :=
    { toFun := fun s => ⟨⟨patch x s, E0_patch x s⟩, ⟨s, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun p => by rcases p with ⟨⟨z, hz⟩, ⟨s, hs⟩⟩; dsimp only at hs; subst hs; rfl }
  let eY : List ℕ ≃ Σ z : C, Fiber y z.1 :=
    { toFun := fun s => ⟨⟨patch y s, E0_trans hxy (E0_patch y s)⟩, ⟨s, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun p => by rcases p with ⟨⟨z, hz⟩, ⟨s, hs⟩⟩; dsimp only at hs; subst hs; rfl }
  let eList : List ℕ ≃ List ℕ := eX.trans ((Equiv.sigmaCongrRight eFib).trans eY.symm)
  have hpatch_eq : ∀ s : List ℕ, patch y (eList s) = patch x s := fun s =>
    (eFib ⟨patch x s, E0_patch x s⟩ ⟨s, rfl⟩).2
  let e : Dom ≃ Dom := eList.prodCongr (Equiv.refl _); refine ⟨e, fun p q => ?_⟩
  simp only [A_graph, Matrix.cons_val_zero, Matrix.cons_val_one, graphEdge, e,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
    eList.apply_eq_iff_eq, hpatch_eq]
lemma e0_solEquiv {x y : Baire} (hxy : E0 x y) : SOLEquiv (A_graph x) (A_graph y) :=
  binIso_solEquiv (e0_binIso hxy)

/-! #### 5.3. Translating `SOLFormula σ` on `Struct σ ℕ` into `LForm` -/
def encTuple : {r : ℕ} → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => cPair (v 0) (encTuple fun i => v i.succ)
def decTuple : (r : ℕ) → ℕ → (Fin r → ℕ)
  | 0, _ => Fin.elim0
  | r + 1, n => Fin.cons (cUnp n).1 (decTuple r (cUnp n).2)
lemma decTuple_encTuple {r : ℕ} (v : Fin r → ℕ) : decTuple r (encTuple v) = v := by
  induction r with
  | zero => funext i; exact i.elim0
  | succ r ih =>
    funext i
    dsimp [encTuple, decTuple]; rw [cUnp_cP]
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [ih]
def decStr (σ : FinSig) (uRel uFun : Baire) : Struct σ ℕ where
  rel := fun i v => uRel (cPair i.1 (encTuple v)) ≠ 0
  func := fun j v => uFun (cPair j.1 (encTuple v))
noncomputable def encRel {σ : FinSig} (U : Struct σ ℕ) : Baire :=
  fun n =>
    if h : (cUnp n).1 < σ.relCount then
      if U.rel ⟨(cUnp n).1, h⟩ (decTuple _ (cUnp n).2) then 1 else 0
    else 0
def encFun {σ : FinSig} (U : Struct σ ℕ) : Baire :=
  fun n =>
    if h : (cUnp n).1 < σ.funCount then
      U.func ⟨(cUnp n).1, h⟩ (decTuple _ (cUnp n).2)
    else 0
lemma encTuple1 (a : ℕ) : encTuple (fun _ : Fin 1 => a) = cPair a 0 := rfl
lemma encTuple2 (a b : ℕ) : encTuple ![a, b] = cPair a (cPair b 0) := rfl
lemma decStr_enc {σ : FinSig} (U : Struct σ ℕ) :
    decStr σ (encRel U) (encFun U) = U := by
  cases U with
  | mk rel func =>
    dsimp [decStr, encRel, encFun]
    congr 1
    · funext i v
      have hp : cUnp (cPair i.1 (encTuple v)) = (i.1, encTuple v) := cUnp_cP _ _
      generalize hq : cUnp (cPair i.1 (encTuple v)) = q
      rw [hp] at hq; subst hq; simp only [i.2, ↓reduceDIte, decTuple_encTuple]
      by_cases h : rel i v <;> simp [h]
    · funext j v
      have hp : cUnp (cPair j.1 (encTuple v)) = (j.1, encTuple v) := cUnp_cP _ _
      generalize hq : cUnp (cPair j.1 (encTuple v)) = q
      rw [hp] at hq; subst hq; simp only [j.2, ↓reduceDIte, decTuple_encTuple]
def objIdx (k : ℕ) : ℕ := 2 * k
def tmpIdx (d : ℕ) : ℕ := 2 * d + 1
def relIdx (ar k : ℕ) : ℕ := 2 * cPair ar k + 2
def funIdx (ar k : ℕ) : ℕ := 2 * cPair ar k + 3
def decodeRelEnv (r : ℕ → Baire) : (ar : ℕ) → ℕ → (Fin ar → ℕ) → Prop :=
  fun ar k v => r (relIdx ar k) (encTuple v) ≠ 0
def decodeFunEnv (r : ℕ → Baire) : (ar : ℕ) → ℕ → (Fin ar → ℕ) → ℕ :=
  fun ar k v => r (funIdx ar k) (encTuple v)
def combineTupleForm : {n : ℕ} → (Fin n → (ℕ → LForm)) → ℕ → LForm
  | 0, _, d => .eq (.nvar (tmpIdx d)) (.const 0)
  | _ + 1, fs, d =>
    .exNat (tmpIdx (d + 1)) (.exNat (tmpIdx (d + 2))
      (.and (fs 0 (d + 1))
        (.and (combineTupleForm (fun i => fs i.succ) (d + 2))
          (cPF (.nvar (tmpIdx (d + 1))) (.nvar (tmpIdx (d + 2))) (.nvar (tmpIdx d))))))
def solTermForm {σ : FinSig} : SOLTerm σ → ℕ → LForm
  | .var k, d => .eq (.nvar (objIdx k)) (.nvar (tmpIdx d))
  | .func j args, d =>
    let fs : Fin (σ.funArity j) → (ℕ → LForm) := fun i => solTermForm (args i)
    .exNat (tmpIdx (d + 1)) (.exNat (tmpIdx (d + 2))
      (.and (combineTupleForm fs (d + 1))
        (.and (cPF (.const j.1) (.nvar (tmpIdx (d + 1))) (.nvar (tmpIdx (d + 2))))
          (.eq (.app 1 (.nvar (tmpIdx (d + 2)))) (.nvar (tmpIdx d))))))
  | .funVar ar k args, d =>
    let fs : Fin ar → (ℕ → LForm) := fun i => solTermForm (args i)
    .exNat (tmpIdx (d + 1))
      (.and (combineTupleForm fs (d + 1))
        (.eq (.app (funIdx ar k) (.nvar (tmpIdx (d + 1)))) (.nvar (tmpIdx d))))
lemma lsat_combineTupleForm {n : ℕ} (fs : Fin n → (ℕ → LForm)) (vals : Fin n → ℕ)
    (r : ℕ → Baire) (v₀ : ℕ → ℕ)
    (hfs : ∀ i d (v : ℕ → ℕ), (∀ k, v (objIdx k) = v₀ k) →
      (LSat v r (fs i d) ↔ vals i = v (tmpIdx d))) :
    ∀ d (v : ℕ → ℕ), (∀ k, v (objIdx k) = v₀ k) →
      (LSat v r (combineTupleForm fs d) ↔ encTuple vals = v (tmpIdx d)) := by
  induction n with
  | zero =>
    intro d v _; simp [combineTupleForm, encTuple, LSat, LEval, eq_comm]
  | succ n ih =>
    intro d v hv; dsimp [combineTupleForm, LSat, encTuple]; constructor
    · rintro ⟨w₁, w₂, h1, h2, hp⟩
      have hv1 : ∀ k, update (update v (tmpIdx (d + 1)) w₁) (tmpIdx (d + 2)) w₂
          (objIdx k) = v₀ k := fun k => by
        rw [uNe (by dsimp [objIdx, tmpIdx]; omega), uNe (by dsimp [objIdx, tmpIdx]; omega), hv k]
      have hw1 : vals 0 = w₁ := by
        have := (hfs 0 (d + 1) _ hv1).mp h1
        rwa [uNe (by dsimp [tmpIdx]; omega), update_self] at this
      have hw2 : encTuple (fun i => vals i.succ) = w₂ := by
        have := (ih (fun i => fs i.succ) (fun i => vals i.succ)
          (fun i => hfs i.succ) (d + 2) _ hv1).mp h2
        rwa [update_self] at this
      rw [lsat_cPF] at hp
      simp only [LEval, uNe (by dsimp [tmpIdx]; omega : tmpIdx (d + 1) ≠ tmpIdx (d + 2)),
        uNe (by dsimp [tmpIdx]; omega : tmpIdx d ≠ tmpIdx (d + 2)),
        uNe (by dsimp [tmpIdx]; omega : tmpIdx d ≠ tmpIdx (d + 1)), update_self] at hp
      rw [hw1, hw2, hp]
    · intro heq; refine ⟨vals 0, encTuple (fun i => vals i.succ), ?_, ?_, ?_⟩
      · have hv1 : ∀ k, update (update v (tmpIdx (d + 1)) (vals 0))
            (tmpIdx (d + 2)) (encTuple fun i => vals i.succ) (objIdx k) = v₀ k := fun k => by
          rw [uNe (by dsimp [objIdx, tmpIdx]; omega),
              uNe (by dsimp [objIdx, tmpIdx]; omega), hv k]
        exact (hfs 0 (d + 1) _ hv1).mpr (by
          rw [uNe (by dsimp [tmpIdx]; omega), update_self])
      · have hv1 : ∀ k, update (update v (tmpIdx (d + 1)) (vals 0))
            (tmpIdx (d + 2)) (encTuple fun i => vals i.succ) (objIdx k) = v₀ k := fun k => by
          rw [uNe (by dsimp [objIdx, tmpIdx]; omega),
              uNe (by dsimp [objIdx, tmpIdx]; omega), hv k]
        exact (ih (fun i => fs i.succ) (fun i => vals i.succ)
          (fun i => hfs i.succ) (d + 2) _ hv1).mpr (by rw [update_self])
      · rw [lsat_cPF]
        simp only [LEval, uNe (by dsimp [tmpIdx]; omega : tmpIdx (d + 1) ≠ tmpIdx (d + 2)),
          uNe (by dsimp [tmpIdx]; omega : tmpIdx d ≠ tmpIdx (d + 2)),
          uNe (by dsimp [tmpIdx]; omega : tmpIdx d ≠ tmpIdx (d + 1)), update_self]
        exact heq
lemma lsat_solTermForm {σ : FinSig} (t : SOLTerm σ) :
    ∀ d (v : ℕ → ℕ) (r : ℕ → Baire), LSat v r (solTermForm t d) ↔
        evalTerm (decStr σ (r 0) (r 1)) (fun k => v (objIdx k)) (decodeFunEnv r) t =
          v (tmpIdx d) := by
  induction t with
  | var k => intro d v r; rfl
  | func j args ih =>
    intro d v r; dsimp [solTermForm, LSat, evalTerm]
    have hcomb := lsat_combineTupleForm (fun i => solTermForm (args i))
      (fun i => evalTerm (decStr σ (r 0) (r 1)) (fun k => v (objIdx k)) (decodeFunEnv r)
        (args i)) r (fun k => v (objIdx k)) (fun i d' v' hv' => by
          rw [ih i d' v' r,
            show (fun k => v' (objIdx k)) = (fun k => v (objIdx k)) from funext hv'])
    constructor
    · rintro ⟨w₁, w₂, h1, h2, h3⟩
      have hv1 : ∀ k, update (update v (tmpIdx (d + 1)) w₁) (tmpIdx (d + 2)) w₂
          (objIdx k) = v (objIdx k) := fun k => by
        rw [uNe (by dsimp [objIdx, tmpIdx]; omega), uNe (by dsimp [objIdx, tmpIdx]; omega)]
      have hw1 := (hcomb (d + 1) _ hv1).mp h1
      rw [uNe (by dsimp [tmpIdx]; omega), update_self] at hw1; rw [lsat_cPF] at h2
      simp only [LEval, uNe (by dsimp [tmpIdx]; omega : tmpIdx (d + 1) ≠ tmpIdx (d + 2)),
        uNe (by dsimp [tmpIdx]; omega : tmpIdx d ≠ tmpIdx (d + 2)),
        uNe (by dsimp [tmpIdx]; omega : tmpIdx d ≠ tmpIdx (d + 1)), update_self] at h2 h3
      change r 1 (cPair j.1 (encTuple fun i => evalTerm (decStr σ (r 0) (r 1))
        (fun k => v (objIdx k)) (decodeFunEnv r) (args i))) = v (tmpIdx d)
      rw [hw1, h2, h3]
    · intro heq
      let w₁ := encTuple fun i => evalTerm (decStr σ (r 0) (r 1)) (fun k => v (objIdx k))
        (decodeFunEnv r) (args i)
      refine ⟨w₁, cPair j.1 w₁, ?_, ?_, ?_⟩
      · have hv1 : ∀ k, update (update v (tmpIdx (d + 1)) w₁)
            (tmpIdx (d + 2)) (cPair j.1 w₁) (objIdx k) = v (objIdx k) := fun k => by
          rw [uNe (by dsimp [objIdx, tmpIdx]; omega), uNe (by dsimp [objIdx, tmpIdx]; omega)]
        exact (hcomb (d + 1) _ hv1).mpr (by
          rw [uNe (by dsimp [tmpIdx]; omega), update_self])
      · rw [lsat_cPF]
        simp [LEval, uNe (by dsimp [tmpIdx]; omega : tmpIdx (d + 1) ≠ tmpIdx (d + 2))]
      · simp only [LEval, uNe (by dsimp [tmpIdx]; omega : tmpIdx d ≠ tmpIdx (d + 2)),
          uNe (by dsimp [tmpIdx]; omega : tmpIdx d ≠ tmpIdx (d + 1)), update_self]
        exact heq
  | funVar ar k args ih =>
    intro d v r; dsimp [solTermForm, LSat, evalTerm, decodeFunEnv]
    have hcomb := lsat_combineTupleForm (fun i => solTermForm (args i))
      (fun i => evalTerm (decStr σ (r 0) (r 1)) (fun m => v (objIdx m)) (decodeFunEnv r)
        (args i)) r (fun m => v (objIdx m)) (fun i d' v' hv' => by
          rw [ih i d' v' r,
            show (fun m => v' (objIdx m)) = (fun m => v (objIdx m)) from funext hv'])
    constructor
    · rintro ⟨w₁, h1, h2⟩
      have hv1 : ∀ m, update v (tmpIdx (d + 1)) w₁ (objIdx m) = v (objIdx m) := fun m =>
        uNe (by dsimp [objIdx, tmpIdx]; omega) _ _
      have hw1 := (hcomb (d + 1) _ hv1).mp h1; rw [update_self] at hw1
      simp only [LEval, uNe (by dsimp [tmpIdx]; omega : tmpIdx d ≠ tmpIdx (d + 1)),
        update_self] at h2
      rw [hw1, h2]
    · intro heq
      let w₁ := encTuple fun i => evalTerm (decStr σ (r 0) (r 1)) (fun m => v (objIdx m))
        (decodeFunEnv r) (args i)
      refine ⟨w₁, ?_, ?_⟩
      · have hv1 : ∀ m, update v (tmpIdx (d + 1)) w₁ (objIdx m) = v (objIdx m) := fun m =>
          uNe (by dsimp [objIdx, tmpIdx]; omega) _ _
        exact (hcomb (d + 1) _ hv1).mpr (by rw [update_self])
      · simp only [LEval, uNe (by dsimp [tmpIdx]; omega : tmpIdx d ≠ tmpIdx (d + 1)), update_self]
        exact heq
def solToL {σ : FinSig} : SOLFormula σ → LForm
  | .eq t₁ t₂ => .exNat (tmpIdx 0) (.and (solTermForm t₁ 0) (solTermForm t₂ 0))
  | .rel i args =>
    let fs : Fin (σ.relArity i) → (ℕ → LForm) := fun idx => solTermForm (args idx)
    .exNat (tmpIdx 0) (.exNat (tmpIdx 1)
      (.and (combineTupleForm fs 0)
        (.and (cPF (.const i.1) (.nvar (tmpIdx 0)) (.nvar (tmpIdx 1)))
          (.not (.eq (.app 0 (.nvar (tmpIdx 1))) (.const 0))))))
  | .relVar ar k args =>
    let fs : Fin ar → (ℕ → LForm) := fun idx => solTermForm (args idx)
    .exNat (tmpIdx 0)
      (.and (combineTupleForm fs 0)
        (.not (.eq (.app (relIdx ar k) (.nvar (tmpIdx 0))) (.const 0))))
  | .not ψ => .not (solToL ψ)
  | .and ψ₁ ψ₂ => .and (solToL ψ₁) (solToL ψ₂)
  | .allObj k ψ => .allNat (objIdx k) (solToL ψ)
  | .allRel ar k ψ => .allReal (relIdx ar k) (solToL ψ)
  | .allFun ar k ψ => .allReal (funIdx ar k) (solToL ψ)
lemma lsat_solToL {σ : FinSig} (φ : SOLFormula σ) :
    ∀ (v : ℕ → ℕ) (r : ℕ → Baire), LSat v r (solToL φ) ↔
        Sat (decStr σ (r 0) (r 1)) (fun k => v (objIdx k)) (decodeRelEnv r) (decodeFunEnv r) φ := by
  induction φ with
  | eq t₁ t₂ =>
    intro v r; dsimp [solToL, LSat, Sat]; constructor
    · rintro ⟨w, h1, h2⟩; have h1' := (lsat_solTermForm t₁ 0 _ r).mp h1
      have h2' := (lsat_solTermForm t₂ 0 _ r).mp h2
      have hvo : (fun k => update v (tmpIdx 0) w (objIdx k)) = fun k => v (objIdx k) :=
        funext fun k => uNe (by dsimp [objIdx, tmpIdx]; omega) _ _
      simp only [hvo, update_self] at h1' h2'; exact h1'.trans h2'.symm
    · intro heq
      let w := evalTerm (decStr σ (r 0) (r 1)) (fun k => v (objIdx k)) (decodeFunEnv r) t₁
      have hvo : (fun k => update v (tmpIdx 0) w (objIdx k)) = fun k => v (objIdx k) :=
        funext fun k => uNe (by dsimp [objIdx, tmpIdx]; omega) _ _
      refine ⟨w, (lsat_solTermForm t₁ 0 _ r).mpr ?_, (lsat_solTermForm t₂ 0 _ r).mpr ?_⟩
      · rw [hvo, update_self]
      · rw [hvo, update_self, ← heq]
  | rel i args =>
    intro v r; dsimp [solToL, LSat, Sat]
    have hcomb := lsat_combineTupleForm (fun idx => solTermForm (args idx))
      (fun idx => evalTerm (decStr σ (r 0) (r 1)) (fun k => v (objIdx k)) (decodeFunEnv r)
        (args idx)) r (fun k => v (objIdx k)) (fun idx d' v' hv' => by
          rw [lsat_solTermForm (args idx) d' v' r,
              show (fun k => v' (objIdx k)) = (fun k => v (objIdx k)) from funext hv'])
    constructor
    · rintro ⟨w₁, w₂, h1, h2, h3⟩
      have hv1 : ∀ k, update (update v (tmpIdx 0) w₁) (tmpIdx 1) w₂ (objIdx k) =
          v (objIdx k) := fun k => by
        rw [uNe (by dsimp [objIdx, tmpIdx]; omega), uNe (by dsimp [objIdx, tmpIdx]; omega)]
      have hw1 := (hcomb 0 _ hv1).mp h1
      rw [uNe (by dsimp [tmpIdx]; omega : tmpIdx 0 ≠ tmpIdx 1), update_self] at hw1
      rw [lsat_cPF] at h2
      simp only [LEval, uNe (by dsimp [tmpIdx]; omega : tmpIdx 0 ≠ tmpIdx 1),
        update_self] at h2 h3
      change r 0 (cPair i.1 (encTuple fun idx => evalTerm (decStr σ (r 0) (r 1))
        (fun k => v (objIdx k)) (decodeFunEnv r) (args idx))) ≠ 0
      rw [hw1, h2]; exact h3
    · intro hrel
      let w₁ := encTuple fun idx => evalTerm (decStr σ (r 0) (r 1)) (fun k => v (objIdx k))
        (decodeFunEnv r) (args idx)
      refine ⟨w₁, cPair i.1 w₁, ?_, ?_, ?_⟩
      · have hv1 : ∀ k, update (update v (tmpIdx 0) w₁) (tmpIdx 1) (cPair i.1 w₁)
            (objIdx k) = v (objIdx k) := fun k => by
          rw [uNe (by dsimp [objIdx, tmpIdx]; omega), uNe (by dsimp [objIdx, tmpIdx]; omega)]
        exact (hcomb 0 _ hv1).mpr (by
          rw [uNe (by dsimp [tmpIdx]; omega : tmpIdx 0 ≠ tmpIdx 1), update_self])
      · rw [lsat_cPF]; simp [LEval, uNe (by dsimp [tmpIdx]; omega : tmpIdx 0 ≠ tmpIdx 1)]
      · simp only [LEval, update_self]; exact hrel
  | relVar ar k args =>
    intro v r; dsimp [solToL, LSat, Sat, decodeRelEnv]
    have hcomb := lsat_combineTupleForm (fun idx => solTermForm (args idx))
      (fun idx => evalTerm (decStr σ (r 0) (r 1)) (fun m => v (objIdx m)) (decodeFunEnv r)
        (args idx)) r (fun m => v (objIdx m)) (fun idx d' v' hv' => by
          rw [lsat_solTermForm (args idx) d' v' r,
              show (fun m => v' (objIdx m)) = (fun m => v (objIdx m)) from funext hv'])
    constructor
    · rintro ⟨w₁, h1, h2⟩
      have hv1 : ∀ m, update v (tmpIdx 0) w₁ (objIdx m) = v (objIdx m) := fun m =>
        uNe (by dsimp [objIdx, tmpIdx]; omega) _ _
      have hw1 := (hcomb 0 _ hv1).mp h1; rw [update_self] at hw1
      simp only [LEval, update_self] at h2; rw [hw1]; exact h2
    · intro hrel
      let w₁ := encTuple fun idx => evalTerm (decStr σ (r 0) (r 1)) (fun m => v (objIdx m))
        (decodeFunEnv r) (args idx)
      refine ⟨w₁, ?_, ?_⟩
      · have hv1 : ∀ m, update v (tmpIdx 0) w₁ (objIdx m) = v (objIdx m) := fun m =>
          uNe (by dsimp [objIdx, tmpIdx]; omega) _ _
        exact (hcomb 0 _ hv1).mpr (by rw [update_self])
      · simp only [LEval, update_self]; exact hrel
  | not ψ ih => intro v r; exact not_congr (ih v r)
  | and ψ₁ ψ₂ ih₁ ih₂ => intro v r; exact and_congr (ih₁ v r) (ih₂ v r)
  | allObj k ψ ih =>
    intro v r; refine forall_congr' fun a => (ih _ r).trans ?_
    have hvo : (fun m => update v (objIdx k) a (objIdx m)) =
        update (fun m => v (objIdx m)) k a := by
      funext m
      by_cases hm : m = k
      · subst hm; simp
      · simp [uNe (show objIdx m ≠ objIdx k by dsimp [objIdx]; omega), hm]
    rw [hvo]
  | allRel ar k ψ ih =>
    intro v r; dsimp [solToL, LSat, Sat]
    have hupd_r : ∀ (y : Baire),
        decStr σ (update r (relIdx ar k) y 0) (update r (relIdx ar k) y 1) =
          decStr σ (r 0) (r 1) ∧
        decodeFunEnv (update r (relIdx ar k) y) = decodeFunEnv r ∧
        decodeRelEnv (update r (relIdx ar k) y) =
          (fun r' => if h : r' = ar then
            h ▸ update (decodeRelEnv r ar) k (fun w => y (encTuple w) ≠ 0)
          else decodeRelEnv r r') := fun y => by
      refine ⟨?_, ?_, ?_⟩
      · rw [uNe (by dsimp [relIdx]; omega), uNe (by dsimp [relIdx]; omega)]
      · funext ar' k' w
        dsimp [decodeFunEnv]; rw [uNe (by dsimp [funIdx, relIdx]; omega)]
      · funext ar' k' w
        by_cases har : ar' = ar
        · subst har
          by_cases hk : k' = k
          · subst hk; simp [decodeRelEnv]
          · simp [decodeRelEnv, uNe hk, uNe (show relIdx ar' k' ≠ relIdx ar' k by
                    intro heq; dsimp [relIdx] at heq
                    exact hk (cPair_inj (show cPair ar' k' = cPair ar' k by omega)).2)]
        · simp [decodeRelEnv, har, uNe (show relIdx ar' k' ≠ relIdx ar k by
                  intro heq; dsimp [relIdx] at heq
                  exact har (cPair_inj (show cPair ar' k' = cPair ar k by omega)).1)]
    constructor
    · intro h R; let y : Baire := fun n => if R (decTuple ar n) then 1 else 0
      have h1 := (ih v (update r (relIdx ar k) y)).mp (h y); rcases hupd_r y with ⟨hS, hF, hR⟩
      rw [hS, hF, hR] at h1
      have hRy : (fun w => y (encTuple w) ≠ 0) = R := by
        funext w; dsimp [y]; rw [decTuple_encTuple]; by_cases hw : R w <;> simp [hw]
      rwa [hRy] at h1
    · intro h y; rcases hupd_r y with ⟨hS, hF, hR⟩
      exact (ih v (update r (relIdx ar k) y)).mpr
        (by rw [hS, hF, hR]; exact h (fun w => y (encTuple w) ≠ 0))
  | allFun ar k ψ ih =>
    intro v r; dsimp [solToL, LSat, Sat]
    have hupd_r : ∀ (y : Baire),
        decStr σ (update r (funIdx ar k) y 0) (update r (funIdx ar k) y 1) =
          decStr σ (r 0) (r 1) ∧
        decodeRelEnv (update r (funIdx ar k) y) = decodeRelEnv r ∧
        decodeFunEnv (update r (funIdx ar k) y) =
          (fun r' => if h : r' = ar then
            h ▸ update (decodeFunEnv r ar) k (fun w => y (encTuple w))
          else decodeFunEnv r r') := fun y => by
      refine ⟨?_, ?_, ?_⟩
      · rw [uNe (by dsimp [funIdx]; omega), uNe (by dsimp [funIdx]; omega)]
      · funext ar' k' w
        dsimp [decodeRelEnv]; rw [uNe (by dsimp [funIdx, relIdx]; omega)]
      · funext ar' k' w
        by_cases har : ar' = ar
        · subst har
          by_cases hk : k' = k
          · subst hk; simp [decodeFunEnv]
          · simp [decodeFunEnv, uNe hk, uNe (show funIdx ar' k' ≠ funIdx ar' k by
                    intro heq; dsimp [funIdx] at heq
                    exact hk (cPair_inj (show cPair ar' k' = cPair ar' k by omega)).2)]
        · simp [decodeFunEnv, har, uNe (show funIdx ar' k' ≠ funIdx ar k by
                  intro heq; dsimp [funIdx] at heq
                  exact har (cPair_inj (show cPair ar' k' = cPair ar k by omega)).1)]
    constructor
    · intro h F; let y : Baire := fun n => F (decTuple ar n)
      have h1 := (ih v (update r (funIdx ar k) y)).mp (h y); rcases hupd_r y with ⟨hS, hR, hF⟩
      rw [hS, hR, hF] at h1
      have hFy : (fun w => y (encTuple w)) = F := funext fun w => by
        dsimp [y]; rw [decTuple_encTuple]
      rwa [hFy] at h1
    · intro h y; rcases hupd_r y with ⟨hS, hR, hF⟩
      exact (ih v (update r (funIdx ar k) y)).mpr
        (by rw [hS, hR, hF]; exact h (fun w => y (encTuple w)))
lemma encodeStructRel_A_nat (x : Baire) (m : ℕ) :
    encRel (A_nat x) m =
      if (cUnp m).1 < 1 then
        if graphEdge x (nToDom (decTuple 2 (cUnp m).2 0))
            (nToDom (decTuple 2 (cUnp m).2 1)) then 1 else 0
      else 0 := by
  unfold encRel
  by_cases h : (cUnp m).1 < 1
  · rw [dif_pos h, if_pos h]; rfl
  · rw [dif_neg h, if_neg h]
lemma models_A_graph_isProjective {φ : SOLFormula binSig} (hSent : IsSentence φ) :
    IsProjective {x : Baire | Models (A_graph x) φ} := by
  have hcont : Continuous (fun x : Baire => encRel (A_nat x)) := by
    refine continuous_pi fun m => ?_; rw [continuous_discrete_rng]
    intro c; rw [isOpen_iff_forall_mem_open]; intro x hx; change encRel (A_nat x) m = c at hx
    by_cases hlt : (cUnp m).1 < 1
    · let u := nToDom (decTuple 2 (cUnp m).2 0); let v := nToDom (decTuple 2 (cUnp m).2 1)
      let L := match u.2 with | .inr n => n + 1 | .inl _ => 0
      refine ⟨cone (takeP x L), ?_, isOpen_cone _, mem_cone_takePrefix x L⟩; intro y hy
      have hge : graphEdge y u v ↔ graphEdge x u v := by
        dsimp [graphEdge]
        refine and_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_)))
        refine exists_congr fun n => ?_
        by_cases hu : u.2 = .inr n
        · refine and_congr Iff.rfl ?_; have hL : n < L := by simp [L, hu]
          have hxy : y n = x n := by
            have := hy n (by rw [takePrefix_length]; exact hL); rwa [takePrefix_getElem] at this
          have hp : patch y u.1 n = patch x u.1 n := by
            dsimp [patch]; split_ifs <;> [rfl; exact hxy]
          rw [hp]
        · simp [hu]
      change encRel (A_nat y) m = c; rw [encodeStructRel_A_nat y m, if_pos hlt]
      rw [encodeStructRel_A_nat x m, if_pos hlt] at hx
      change (if graphEdge y u v then 1 else 0) = c
      change (if graphEdge x u v then 1 else 0) = c at hx; rw [hge]; exact hx
    · refine ⟨Set.univ, fun y _ => ?_, isOpen_univ, trivial⟩; change encRel (A_nat y) m = c
      rw [encodeStructRel_A_nat y m, if_neg hlt]; rw [encodeStructRel_A_nat x m, if_neg hlt] at hx
      exact hx
  have heq : {x : Baire | Models (A_graph x) φ} =
      {x : Baire | LSat (fun _ => 0)
        (fun j => if j = 0 then encRel (A_nat x) else fun _ => 0)
        (solToL φ)} := by
    ext x; simp only [mem_ofPred_eq]
    rw [models_iso (iso_tr (A_graph x) domEqN) φ]; change Models (A_nat x) φ ↔ _
    rw [models_iff_sat (A_nat x) hSent 0, lsat_solToL]
    have hdec : decStr binSig (encRel (A_nat x)) (fun _ => 0) = A_nat x := by
      have h := decStr_enc (A_nat x)
      have hf : encFun (A_nat x) = fun _ => 0 := funext fun n => by
        simp [encFun]
      rwa [hf] at h
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, hdec]
    exact sat_eq_of_agree (A_nat x) φ hSent (fun _ hm => (notMem_empty _ hm).elim)
      (fun _ _ hm => (notMem_empty _ hm).elim)
      (fun _ _ hm => (notMem_empty _ hm).elim)
  rw [heq]; refine lsat_isProjective (solToL φ) (fun _ => continuous_const) (fun j => ?_)
  split_ifs
  · exact hcont
  · exact continuous_const
lemma ldelta1_graphEdge (iu iv jx : ℕ) :
    LDelta1 (fun v r => graphEdge (r jx) (nToDom (v iu)) (nToDom (v iv))) := by
  let is1 := max iu iv + 1; let ic1 := is1 + 1; let is2 := ic1 + 1; let ic2 := is2 + 1
  let in_ := ic2 + 1; let ilen := in_ + 1; let ia := ilen + 1
  have hpair1 : LDelta1 (fun v _ => cPair (v is1) (v ic1) = v iu) :=
    LDelta1.of_arith ⟨cPF (.nvar is1) (.nvar ic1) (.nvar iu),
      ar_cPF (.nvar is1) (.nvar ic1) (.nvar iu),
      fun v r => (lsat_cPF v r (.nvar is1) (.nvar ic1) (.nvar iu)).symm⟩
  have hpair2 : LDelta1 (fun v _ => cPair (v is2) (v ic2) = v iv) :=
    LDelta1.of_arith ⟨cPF (.nvar is2) (.nvar ic2) (.nvar iv),
      ar_cPF (.nvar is2) (.nvar ic2) (.nvar iv),
      fun v r => (lsat_cPF v r (.nvar is2) (.nvar ic2) (.nvar iv)).symm⟩
  have hseq : LDelta1 (fun v _ => v is1 = v is2) :=
    LDelta1.of_arith ⟨.eq (.nvar is1) (.nvar is2), trivial, fun _ _ => Iff.rfl⟩
  have hc0 : LDelta1 (fun v _ => v ic1 = 0 ∧ v ic2 = 0) :=
    LDelta1.of_arith ⟨.and (.eq (.nvar ic1) (.const 0)) (.eq (.nvar ic2) (.const 0)), ⟨trivial,
      trivial⟩,
      fun _ _ => Iff.rfl⟩
  have hc1 : LDelta1 (fun v _ => ∃ n, v ic1 = n + n ∧ v ic2 = n + 1 + (n + 1)) :=
    LDelta1.of_arith ⟨.exNat in_ (.and (.eq (.nvar ic1) (.add (.nvar in_) (.nvar in_)))
      (.eq (.nvar ic2) (.add (.add (.nvar in_) (.const 1)) (.add (.nvar in_) (.const 1))))),
      by simp [IsSigmaForm, LForm.isArith], fun v _ => by
        simp [LSat, LEval, uNe (by omega : ic1 ≠ in_), uNe (by omega : ic2 ≠ in_)]⟩
  have hc2 : LDelta1 (fun v _ => ∃ n, v ic1 = n + n ∧ v ic2 = n + n + 1) :=
    LDelta1.of_arith ⟨.exNat in_ (.and (.eq (.nvar ic1) (.add (.nvar in_) (.nvar in_)))
      (.eq (.nvar ic2) (.add (.add (.nvar in_) (.nvar in_)) (.const 1)))),
      by simp [IsSigmaForm, LForm.isArith], fun v _ => by
        simp [LSat, LEval, uNe (by omega : ic1 ≠ in_), uNe (by omega : ic2 ≠ in_)]⟩
  have hc3 : LDelta1 (fun v r => ∃ n, v ic1 = n + n + 1 ∧
      ((∃ a, (∃ h : n < (decL (v is1)).length, (decL (v is1))[n] = a) ∧ v ic2 = a + a) ∨
       ((decL (v is1)).length ≤ n ∧ v ic2 = r jx n + r jx n))) := by
    have hci1 : LDelta1 (fun v _ => v ic1 = v in_ + v in_ + 1) :=
      LDelta1.of_arith ⟨.eq (.nvar ic1) (.add (.add (.nvar in_) (.nvar in_)) (.const 1)), trivial,
        fun _ _ => Iff.rfl⟩
    have hca : LDelta1 (fun v _ => v ic2 = v ia + v ia) :=
      LDelta1.of_arith ⟨.eq (.nvar ic2) (.add (.nvar ia) (.nvar ia)), trivial,
        fun _ _ => Iff.rfl⟩
    have hbr1 := LDelta1.exNat ia ((ldelta1_listGet is1 in_ ia).and hca)
    have hcx : LDelta1 (fun v r => v ic2 = r jx (v in_) + r jx (v in_)) :=
      LDelta1.of_arith ⟨.eq (.nvar ic2) (.add (.app jx (.nvar in_)) (.app jx (.nvar in_))),
        trivial, fun _ _ => Iff.rfl⟩
    have hbr2 := LDelta1.exNat ilen ((ldelta1_listLen is1 ilen).and
      ((ldelta1_le_nat ilen in_).and hcx))
    refine (LDelta1.exNat in_ (hci1.and (hbr1.or hbr2))).iff_ext fun v r => ?_
    simp [uNe (by omega : is1 ≠ in_), uNe (by omega : ic1 ≠ in_),
          uNe (by omega : ic2 ≠ in_), uNe (by omega : is1 ≠ ia),
          uNe (by omega : in_ ≠ ia), uNe (by omega : ic2 ≠ ia),
          uNe (by omega : is1 ≠ ilen), uNe (by omega : in_ ≠ ilen), uNe (by omega : ic2 ≠ ilen)]
  have hbody := hpair1.and (hpair2.and (hseq.and (hc0.or (hc1.or (hc2.or hc3)))))
  have hall := LDelta1.exNat is1 (LDelta1.exNat ic1 (LDelta1.exNat is2 (LDelta1.exNat ic2 hbody)))
  refine hall.iff_ext fun v r => ?_
  simp only [uNe (by omega : iu ≠ is1), uNe (by omega : iu ≠ ic1),
    uNe (by omega : iu ≠ is2), uNe (by omega : iu ≠ ic2),
    uNe (by omega : iv ≠ is1), uNe (by omega : iv ≠ ic1),
    uNe (by omega : iv ≠ is2), uNe (by omega : iv ≠ ic2),
    uNe (by omega : is1 ≠ ic1), uNe (by omega : is1 ≠ is2),
    uNe (by omega : is1 ≠ ic2), uNe (by omega : ic1 ≠ is2),
    uNe (by omega : ic1 ≠ ic2), uNe (by omega : is2 ≠ ic2), update_self]
  constructor
  · rintro ⟨s1, c1, s2, c2, hp1, hp2, rfl, hcases⟩
    have hu : nToDom (v iu) = (decL s1, if c1 % 2 = 0 then .inl (c1 / 2) else .inr (c1 / 2)) := by
      rw [← hp1]; simp [nToDom, cUnp_cP]
    have hv : nToDom (v iv) = (decL s1, if c2 % 2 = 0 then .inl (c2 / 2) else .inr (c2 / 2)) := by
      rw [← hp2]; simp [nToDom, cUnp_cP]
    rw [hu, hv]; refine ⟨rfl, ?_⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, hbr⟩
    · left; simp
    · right; left; refine ⟨n, ?_, ?_⟩ <;> simp [show (n + n) % 2 = 0 by omega,
        show (n + n) / 2 = n by omega, show (n + 1 + (n + 1)) % 2 = 0 by omega,
        show (n + 1 + (n + 1)) / 2 = n + 1 by omega]
    · right; right; left; refine ⟨n, ?_, ?_⟩ <;> simp [show (n + n) % 2 = 0 by omega,
        show (n + n) / 2 = n by omega, show (n + n + 1) % 2 ≠ 0 by omega,
        show (n + n + 1) / 2 = n by omega]
    · right; right; right; refine ⟨n, ?_, ?_⟩
      · simp [show (n + n + 1) % 2 ≠ 0 by omega, show (n + n + 1) / 2 = n by omega]
      · rcases hbr with ⟨a, ⟨hln, rfl⟩, hc2⟩ | ⟨hge, hc2⟩
        · rw [hc2]; simp [patch, hln, show ((decL s1)[n] + (decL s1)[n]) % 2 = 0 by omega,
                show ((decL s1)[n] + (decL s1)[n]) / 2 = (decL s1)[n] by omega]
        · rw [hc2]; have hnl : ¬ n < (decL s1).length := by omega
          simp [patch, hnl, show (r jx n + r jx n) % 2 = 0 by omega,
                show (r jx n + r jx n) / 2 = r jx n by omega]
  · intro hg; let s1 := (cUnp (v iu)).1; let c1 := (cUnp (v iu)).2
    let s2 := (cUnp (v iv)).1; let c2 := (cUnp (v iv)).2
    have hu : nToDom (v iu) = (decL s1, if c1 % 2 = 0 then .inl (c1 / 2) else .inr (c1 / 2)) := rfl
    have hv : nToDom (v iv) = (decL s2, if c2 % 2 = 0 then .inl (c2 / 2) else .inr (c2 / 2)) := rfl
    rw [hu, hv] at hg
    have hs12 : s1 = s2 := by
      have := congrArg encL hg.1; simpa [encL_decL] using this
    refine ⟨s1, c1, s2, c2, cP_cUnp _, cP_cUnp _, hs12, ?_⟩
    have h_inl : ∀ {c k : ℕ}, (if c % 2 = 0 then Sum.inl (c / 2) else Sum.inr (c / 2)) =
        (Sum.inl k : ℕ ⊕ ℕ) → c = k + k := fun {c k} h => by
      by_cases hm : c % 2 = 0
      · rw [if_pos hm] at h; have := Sum.inl.inj h; omega
      · rw [if_neg hm] at h; cases h
    have h_inr : ∀ {c k : ℕ}, (if c % 2 = 0 then Sum.inl (c / 2) else Sum.inr (c / 2)) =
        (Sum.inr k : ℕ ⊕ ℕ) → c = k + k + 1 := fun {c k} h => by
      by_cases hm : c % 2 = 0
      · rw [if_pos hm] at h; cases h
      · rw [if_neg hm] at h; have := Sum.inr.inj h; omega
    rcases hg.2 with ⟨h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩
    · left; exact ⟨h_inl h1, h_inl h2⟩
    · right; left; exact ⟨n, h_inl h1, h_inl h2⟩
    · right; right; left; exact ⟨n, h_inl h1, h_inr h2⟩
    · right; right; right; refine ⟨n, h_inr h1, ?_⟩
      have hc2 := h_inl h2
      by_cases hln : n < (decL s1).length
      · left; refine ⟨(decL s1)[n], ⟨hln, rfl⟩, ?_⟩
        simp only [patch, dif_pos hln] at hc2; exact hc2
      · right; refine ⟨by omega, ?_⟩
        simp only [patch, dif_neg hln] at hc2; exact hc2
lemma hasCountableScaffold_E_lsigma (hScaf : HasCountableScaffold) :
    ∃ k ≥ 1, LSigma k (fun _ r => SOLEquiv (A_graph (r 0)) (A_graph (r 1))) := by
  rcases hScaf with ⟨σ, η, hη, hDet⟩
  have hred : ∀ x y : Baire, SOLEquiv (A_graph x) (A_graph y) ↔
      ∃ (uRel uFun eX fX eY fY : Baire),
        LSat (fun _ => 0) (fun j => if j = 0 then uRel else if j = 1 then uFun else fun _ => 0)
          (solToL η) ∧
        (∀ a, uRel (cPair 1 (cPair a 0)) ≠ 0 → fX (eX a) = a) ∧
        (∀ b, uRel (cPair 1 (cPair (fX b) 0)) ≠ 0 ∧ eX (fX b) = b) ∧
        (∀ b₁ b₂, (uRel (cPair 0 (cPair (fX b₁) (cPair (fX b₂) 0))) ≠ 0) ↔
          graphEdge x (nToDom b₁) (nToDom b₂)) ∧
        (∀ a, uRel (cPair 2 (cPair a 0)) ≠ 0 → fY (eY a) = a) ∧
        (∀ b, uRel (cPair 2 (cPair (fY b) 0)) ≠ 0 ∧ eY (fY b) = b) ∧
        (∀ b₁ b₂, (uRel (cPair 0 (cPair (fY b₁) (cPair (fY b₂) 0))) ≠ 0) ↔
          graphEdge y (nToDom b₁) (nToDom b₂)) := by
    intro x y
    have hAx : SOLEquiv (A_graph x) (A_nat x) :=
      fun φ _ => models_iso (iso_tr (A_graph x) domEqN) φ
    have hAy : SOLEquiv (A_graph y) (A_nat y) :=
      fun φ _ => models_iso (iso_tr (A_graph y) domEqN) φ
    have hSE : SOLEquiv (A_graph x) (A_graph y) ↔ SOLEquiv (A_nat x) (A_nat y) :=
      ⟨fun h φ hφ => (hAx φ hφ).symm.trans ((h φ hφ).trans (hAy φ hφ)),
       fun h φ hφ => (hAx φ hφ).trans ((h φ hφ).trans (hAy φ hφ).symm)⟩
    rw [hSE, hDet ℕ ℕ (A_nat x) (A_nat y)]; constructor
    · rintro ⟨M, hNe, hCnt, U, hMod, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
      haveI : Nonempty M := hNe
      haveI : Countable M := hCnt
      haveI : Infinite M := Infinite.of_injective (fun n : ℕ => (e₁.symm n).1) fun n₁ n₂ h =>
        e₁.symm.injective (Subtype.ext h)
      let eM : M ≃ ℕ := Classical.choice (Cardinal.eq.mp
        ((Cardinal.mk_eq_aleph0 M).trans (Cardinal.mk_eq_aleph0 ℕ).symm))
      let U' : Struct σ.toFinSig ℕ := trStr U eM
      have hMod' : Models U' η := (models_iso (iso_tr U eM) η).mp hMod; let uRel := encRel U'
      let uFun := encFun U'; have hDec : decStr σ.toFinSig uRel uFun = U' := decStr_enc U'
      have hRel1 : ∀ a : ℕ, uRel (cPair 1 (cPair a 0)) ≠ 0 ↔
          U.rel ⟨1, succ_lt_succ (zero_lt_succ _)⟩ (fun _ => eM.symm a) := fun a => by
        have h := congrFun (congrFun (congrArg Struct.rel hDec)
          ⟨1, succ_lt_succ (zero_lt_succ _)⟩) (fun _ => a)
        exact eq_iff_iff.mp h
      have hRel2 : ∀ a : ℕ, uRel (cPair 2 (cPair a 0)) ≠ 0 ↔
          U.rel ⟨2, succ_lt_succ (succ_lt_succ (zero_lt_succ _))⟩ (fun _ => eM.symm a) :=
        fun a => by
        have h := congrFun (congrFun (congrArg Struct.rel hDec)
          ⟨2, succ_lt_succ (succ_lt_succ (zero_lt_succ _))⟩) (fun _ => a)
        exact eq_iff_iff.mp h
      have hRel0 : ∀ a₁ a₂ : ℕ, uRel (cPair 0 (cPair a₁ (cPair a₂ 0))) ≠ 0 ↔
          U.rel ⟨0, zero_lt_succ _⟩ ![eM.symm a₁, eM.symm a₂] := fun a₁ a₂ => by
        have h := congrFun (congrFun (congrArg Struct.rel hDec) ⟨0, zero_lt_succ _⟩) ![a₁, a₂]
        have h' : (uRel (cPair 0 (cPair a₁ (cPair a₂ 0))) ≠ 0) ↔
            U.rel ⟨0, zero_lt_succ _⟩ (eM.symm ∘ (![a₁, a₂] : Fin 2 → ℕ)) := eq_iff_iff.mp h
        exact h'.trans (iff_of_eq (congrArg (U.rel ⟨0, zero_lt_succ _⟩) (by
          funext k; fin_cases k <;> rfl)))
      let iX : Fin σ.toFinSig.relCount := ⟨1, succ_lt_succ (zero_lt_succ _)⟩
      let iY : Fin σ.toFinSig.relCount :=
        ⟨2, succ_lt_succ (succ_lt_succ (zero_lt_succ _))⟩
      let eX : Baire := fun a => if h : U.rel iX (fun _ => eM.symm a) then e₁ ⟨eM.symm a, h⟩ else 0
      let fX : Baire := fun b => eM (e₁.symm b).1
      let eY : Baire := fun a => if h : U.rel iY (fun _ => eM.symm a) then e₂ ⟨eM.symm a, h⟩ else 0
      let fY : Baire := fun b => eM (e₂.symm b).1
      refine ⟨uRel, uFun, eX, fX, eY, fY, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [lsat_solToL]; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, hDec]
        exact (models_iff_sat U' hη 0).mp hMod' |>
          (sat_eq_of_agree U' η hη (fun _ hm => (notMem_empty _ hm).elim)
            (fun _ _ hm => (notMem_empty _ hm).elim)
            (fun _ _ hm => (notMem_empty _ hm).elim)).mp
      · intro a ha; have h1 : U.rel iX (fun _ => eM.symm a) := (hRel1 a).mp ha
        dsimp only [eX, fX]; rw [dif_pos h1, e₁.symm_apply_apply, eM.apply_symm_apply]
      · intro b
        have h1 : U.rel iX (fun _ => eM.symm (fX b)) := by
          dsimp only [fX]; rw [eM.symm_apply_apply]; exact (e₁.symm b).2
        refine ⟨(hRel1 _).mpr h1, ?_⟩; dsimp only [eX]; rw [dif_pos h1]
        have hsub : (⟨eM.symm (fX b), h1⟩ : {a // U.rel iX (fun _ => a)}) = e₁.symm b :=
          Subtype.ext (eM.symm_apply_apply _)
        rw [hsub, e₁.apply_symm_apply]
      · intro b₁ b₂; rw [hRel0]; have h1 := he₁ (e₁.symm b₁) (e₁.symm b₂)
        have hL : (restrictX U).rel 0 ![e₁.symm b₁, e₁.symm b₂] =
            U.rel ⟨0, zero_lt_succ _⟩ ![eM.symm (fX b₁), eM.symm (fX b₂)] :=
          congrArg (U.rel ⟨0, zero_lt_succ _⟩) (by
            funext k; fin_cases k
            · exact (eM.symm_apply_apply (e₁.symm b₁).1).symm
            · exact (eM.symm_apply_apply (e₁.symm b₂).1).symm)
        have hR : (A_nat x).rel 0 ![e₁ (e₁.symm b₁), e₁ (e₁.symm b₂)] =
            graphEdge x (nToDom b₁) (nToDom b₂) := by
          rw [e₁.apply_symm_apply, e₁.apply_symm_apply]; simp [A_nat, trStr, A_graph, domEqN]
        rwa [hL, hR] at h1
      · intro a ha; have h1 : U.rel iY (fun _ => eM.symm a) := (hRel2 a).mp ha
        dsimp only [eY, fY]; rw [dif_pos h1, e₂.symm_apply_apply, eM.apply_symm_apply]
      · intro b
        have h1 : U.rel iY (fun _ => eM.symm (fY b)) := by
          dsimp only [fY]; rw [eM.symm_apply_apply]; exact (e₂.symm b).2
        refine ⟨(hRel2 _).mpr h1, ?_⟩; dsimp only [eY]; rw [dif_pos h1]
        have hsub : (⟨eM.symm (fY b), h1⟩ : {a // U.rel iY (fun _ => a)}) = e₂.symm b :=
          Subtype.ext (eM.symm_apply_apply _)
        rw [hsub, e₂.apply_symm_apply]
      · intro b₁ b₂; rw [hRel0]; have h1 := he₂ (e₂.symm b₁) (e₂.symm b₂)
        have hL : (restrictY U).rel 0 ![e₂.symm b₁, e₂.symm b₂] =
            U.rel ⟨0, zero_lt_succ _⟩ ![eM.symm (fY b₁), eM.symm (fY b₂)] :=
          congrArg (U.rel ⟨0, zero_lt_succ _⟩) (by
            funext k; fin_cases k
            · exact (eM.symm_apply_apply (e₂.symm b₁).1).symm
            · exact (eM.symm_apply_apply (e₂.symm b₂).1).symm)
        have hR : (A_nat y).rel 0 ![e₂ (e₂.symm b₁), e₂ (e₂.symm b₂)] =
            graphEdge y (nToDom b₁) (nToDom b₂) := by
          rw [e₂.apply_symm_apply, e₂.apply_symm_apply]; simp [A_nat, trStr, A_graph, domEqN]
        rwa [hL, hR] at h1
    · rintro ⟨uRel, uFun, eX, fX, eY, fY, hSat, hX1, hX2, hX3, hY1, hY2, hY3⟩
      let U := decStr σ.toFinSig uRel uFun; refine ⟨ℕ, ⟨0⟩, inferInstance, U, ?_, ?_, ?_⟩
      · rw [models_iff_sat U hη 0]; rw [lsat_solToL] at hSat
        simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega] at hSat
        exact (sat_eq_of_agree U η hη (fun _ hm => (notMem_empty _ hm).elim)
          (fun _ _ hm => (notMem_empty _ hm).elim)
          (fun _ _ hm => (notMem_empty _ hm).elim)).mp hSat
      · let eqX : {a : ℕ // U.rel ⟨1, succ_lt_succ (zero_lt_succ _)⟩ (fun _ => a)} ≃ ℕ :=
          { toFun := fun a => eX a.1
            invFun := fun b => ⟨fX b, (hX2 b).1⟩
            left_inv := fun a => Subtype.ext (hX1 a.1 a.2)
            right_inv := fun b => (hX2 b).2 }
        refine ⟨eqX, fun a₁ a₂ => ?_⟩; have h1 := hX3 (eX a₁.1) (eX a₂.1)
        have ha1 : fX (eX a₁.1) = a₁.1 := hX1 a₁.1 a₁.2
        have ha2 : fX (eX a₂.1) = a₂.1 := hX1 a₂.1 a₂.2; rw [ha1, ha2] at h1; exact h1
      · let eqY : {a : ℕ // U.rel ⟨2, succ_lt_succ (succ_lt_succ (zero_lt_succ _))⟩
            (fun _ => a)} ≃ ℕ :=
          { toFun := fun a => eY a.1
            invFun := fun b => ⟨fY b, (hY2 b).1⟩
            left_inv := fun a => Subtype.ext (hY1 a.1 a.2)
            right_inv := fun b => (hY2 b).2 }
        refine ⟨eqY, fun a₁ a₂ => ?_⟩; have h1 := hY3 (eY a₁.1) (eY a₂.1)
        have ha1 : fY (eY a₁.1) = a₁.1 := hY1 a₁.1 a₁.2
        have ha2 : fY (eY a₂.1) = a₂.1 := hY1 a₂.1 a₂.2; rw [ha1, ha2] at h1; exact h1
  rcases (solToL η).exists_lsigma with ⟨k₀, hk₀⟩; let k := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hη_cx : LSigma k (fun _ r => LSat (fun _ => 0)
      (fun j => if j = 0 then r 2 else if j = 1 then r 3 else fun _ => 0) (solToL η)) := by
    have h0 := hk₀.mono (le_max_left k₀ 1)
    have h1 : LSigma k (fun _ r => LSat (fun _ => 0) r (solToL η)) :=
      (lsigma_setNatZero (solToL η).maxNat h0).iff_ext fun v r =>
        lsat_congr (fun i hi => by simp [hi]) (fun _ _ => rfl)
    let M := max (solToL η).maxReal 4
    have h2 : LSigma k (fun _ r =>
        LSat (fun _ => 0) (update (update r 0 (r M)) 1 (r (M + 1)))
          (solToL η)) := by
      exact ((h1.comp_update_real 1 (M + 1)).comp_update_real 0 M).iff_ext fun v r => by
        simp
    have h3 : LSigma k (fun _ r =>
        LSat (fun _ => 0) (fun j => if j = 0 then r M else if j = 1 then r (M + 1) else fun _ => 0)
          (solToL η)) := by
      refine (lsigma_setRealZero hk1 M h2).iff_ext fun v r => ?_
      have hM0 : ¬ M < M := Nat.lt_irrefl M; have hM1 : ¬ M + 1 < M := by omega
      simp only [hM0, hM1, ↓reduceIte]; refine lsat_congr (fun _ _ => rfl) fun m hm => ?_
      have hmM : m < M := by omega
      by_cases hm1 : m = 1
      · subst hm1; simp
      · by_cases hm0 : m = 0
        · subst hm0; simp
        · simp [hmM, hm0, hm1]
    exact ((h3.comp_update_real M 2).comp_update_real (M + 1) 3).iff_ext fun v r => by
      simp [uNe (by omega : (2 : ℕ) ≠ M + 1)]
  have hIsoClause : ∀ (tag je jf jxy : ℕ),
      LDelta1 (fun _ r =>
        (∀ a, r 2 (cPair tag (cPair a 0)) ≠ 0 → r jf (r je a) = a) ∧
        (∀ b, r 2 (cPair tag (cPair (r jf b) 0)) ≠ 0 ∧ r je (r jf b) = b) ∧
        (∀ b₁ b₂, (r 2 (cPair 0 (cPair (r jf b₁) (cPair (r jf b₂) 0))) ≠ 0) ↔
          graphEdge (r jxy) (nToDom b₁) (nToDom b₂))) := by
    intro tag je jf jxy
    have h1 : LDelta1 (fun _ r => ∀ a, r 2 (cPair tag (cPair a 0)) ≠ 0 → r jf (r je a) = a) :=
      LDelta1.of_arith ⟨.allNat 0 (LForm.imp (.exNat 1 (.exNat 2
        (.and (cPF (.nvar 0) (.const 0) (.nvar 1))
          (.and (cPF (.const tag) (.nvar 1) (.nvar 2))
            (.not (.eq (.app 2 (.nvar 2)) (.const 0)))))))
        (.eq (.app jf (.app je (.nvar 0))) (.nvar 0))),
        by simp [IsSigmaForm, LForm.isArith, LForm.imp, LForm.or, ar_cPF],
        fun v r => by
          simp only [LSat, LSat_imp, lsat_cPF, LEval, uNe (by omega : 0 ≠ 1),
            uNe (by omega : 0 ≠ 2), uNe (by omega : 1 ≠ 2), update_self]
          refine forall_congr' fun a => imp_congr ?_ Iff.rfl
          exact ⟨fun h => ⟨cPair a 0, cPair tag (cPair a 0), rfl, rfl, h⟩,
                 fun ⟨_, _, rfl, rfl, h⟩ => h⟩⟩
    have h2 : LDelta1 (fun _ r => ∀ b,
      r 2 (cPair tag (cPair (r jf b) 0)) ≠ 0 ∧ r je (r jf b) = b) :=
      LDelta1.of_arith ⟨.allNat 0 (.and (.exNat 1 (.exNat 2
        (.and (cPF (.app jf (.nvar 0)) (.const 0) (.nvar 1))
          (.and (cPF (.const tag) (.nvar 1) (.nvar 2))
            (.not (.eq (.app 2 (.nvar 2)) (.const 0)))))))
        (.eq (.app je (.app jf (.nvar 0))) (.nvar 0))),
        by simp [IsSigmaForm, LForm.isArith, ar_cPF],
        fun v r => by
          simp only [LSat, lsat_cPF, LEval, uNe (by omega : 0 ≠ 1), uNe (by omega : 0 ≠ 2),
            uNe (by omega : 1 ≠ 2), update_self]
          refine forall_congr' fun b => and_congr ?_ Iff.rfl
          exact ⟨fun h => ⟨cPair (r jf b) 0, cPair tag (cPair (r jf b) 0), rfl, rfl, h⟩,
                 fun ⟨_, _, rfl, rfl, h⟩ => h⟩⟩
    have h3 : LDelta1 (fun _ r => ∀ b₁ b₂,
        (r 2 (cPair 0 (cPair (r jf b₁) (cPair (r jf b₂) 0))) ≠ 0) ↔
          graphEdge (r jxy) (nToDom b₁) (nToDom b₂)) := by
      have hlhs : LDelta1 (fun v r =>
        r 2 (cPair 0 (cPair (r jf (v 0)) (cPair (r jf (v 1)) 0))) ≠ 0) :=
        LDelta1.of_arith ⟨.exNat 2 (.exNat 3 (.exNat 4
          (.and (cPF (.app jf (.nvar 1)) (.const 0) (.nvar 2))
            (.and (cPF (.app jf (.nvar 0)) (.nvar 2) (.nvar 3))
              (.and (cPF (.const 0) (.nvar 3) (.nvar 4))
                (.not (.eq (.app 2 (.nvar 4)) (.const 0)))))))),
          by simp [IsSigmaForm, LForm.isArith, ar_cPF],
          fun v r => by
            simp only [LSat, lsat_cPF, LEval, uNe (by omega : 0 ≠ 2), uNe (by omega : 0 ≠ 3),
              uNe (by omega : 0 ≠ 4), uNe (by omega : 1 ≠ 2), uNe (by omega : 1 ≠ 3),
              uNe (by omega : 1 ≠ 4), uNe (by omega : 2 ≠ 3), uNe (by omega : 2 ≠ 4),
              uNe (by omega : 3 ≠ 4), update_self]
            exact ⟨fun h => ⟨cPair (r jf (v 1)) 0, cPair (r jf (v 0)) (cPair (r jf (v 1)) 0),
                     cPair 0 (cPair (r jf (v 0)) (cPair (r jf (v 1)) 0)), rfl, rfl, rfl, h⟩,
                   fun ⟨_, _, _, rfl, rfl, rfl, h⟩ => h⟩⟩
      have hrhs := ldelta1_graphEdge 0 1 jxy; have hiff := (hlhs.imp hrhs).and (hrhs.imp hlhs)
      refine (LDelta1.allNat 0 (LDelta1.allNat 1 hiff)).iff_ext fun v r => ?_
      simp [iff_iff_implies_and_implies]
    exact h1.and (h2.and h3)
  have hall_body := hη_cx.and (((hIsoClause 1 4 5 0).to_sigma hk1).and
    ((hIsoClause 2 6 7 1).to_sigma hk1))
  obtain ⟨k', hk'⟩ := exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hex : LSigma k (fun _ r => SOLEquiv (A_graph (r 0)) (A_graph (r 1))) := by
    rw [hk'] at hall_body ⊢; have h1 := LSigma.contract_exReal 7 k' hall_body
    have h2 := LSigma.contract_exReal 6 k' h1; have h3 := LSigma.contract_exReal 5 k' h2
    have h4 := LSigma.contract_exReal 4 k' h3; have h5 := LSigma.contract_exReal 3 k' h4
    have h6 := LSigma.contract_exReal 2 k' h5; refine h6.iff_ext fun v r => ?_
    rw [hred (r 0) (r 1)]
    simp [uNe (by omega : 0 ≠ 3),
          and_assoc]
  exact ⟨k, hk1, hex⟩

/-! #### 5.4. Translating `LForm` into an SOL Sentence over `A_graph x` -/
def solOr {σ : FinSig} (φ ψ : SOLFormula σ) : SOLFormula σ := .not (.and (.not φ) (.not ψ))
def solImp {σ : FinSig} (φ ψ : SOLFormula σ) : SOLFormula σ := solOr (.not φ) ψ
def solExObj {σ : FinSig} (k : ℕ) (φ : SOLFormula σ) : SOLFormula σ := .not (.allObj k (.not φ))
def solExFun {σ : FinSig} (r k : ℕ) (φ : SOLFormula σ) : SOLFormula σ :=
  .not (.allFun r k (.not φ))
def solEdge (t₁ t₂ : SOLTerm binSig) : SOLFormula binSig := .rel 0 ![t₁, t₂]
def solIsZ (t : SOLTerm binSig) : SOLFormula binSig := solEdge t t
def solIsSpine (t : SOLTerm binSig) : SOLFormula binSig :=
  solExObj 1 (solExObj 2 (.and (.not (.eq (.var 1) (.var 2)))
    (.and (solEdge t (.var 1)) (solEdge t (.var 2)))))
def solIsS (t₁ t₂ : SOLTerm binSig) : SOLFormula binSig :=
  .and (solIsSpine t₁) (.and (solIsSpine t₂) (.and (.not (.eq t₁ t₂)) (solEdge t₁ t₂)))
def solIsE (t₁ t₂ : SOLTerm binSig) : SOLFormula binSig :=
  .and (solIsSpine t₁) (.and (solIsSpine t₂)
    (solExObj 3 (.and (.not (solIsSpine (.var 3))) (.and (solEdge t₁ (.var 3)) (solEdge (.var 3)
      t₂)))))
def solInC (tO tU : SOLTerm binSig) : SOLFormula binSig :=
  .allRel 1 0 (solImp (.relVar 1 0 ![tO])
    (solImp (.allObj 4 (.allObj 5 (solImp (.and (.relVar 1 0 ![.var 4]) (solIsS (.var 4) (.var 5)))
      (.relVar 1 0 ![.var 5]))))
      (.relVar 1 0 ![tU])))
def solLe (t₁ t₂ : SOLTerm binSig) : SOLFormula binSig :=
  solExObj 6 (.and (solInC (.var 0) (.var 6)) (.eq (.funVar 2 0 ![t₁, .var 6]) t₂))
def solClosedOnSpine (k : ℕ) : SOLFormula binSig :=
  .allObj 6 (solImp (solInC (.var 0) (.var 6)) (solInC (.var 0) (.funVar 1 k ![.var 6])))
def trLConst : ℕ → SOLTerm binSig
  | 0 => .var 0
  | c + 1 => .funVar 1 0 ![trLConst c]
def trLTerm : LTerm → SOLTerm binSig
  | .const c => trLConst c
  | .nvar i => .var (i + 10)
  | .add t₁ t₂ => .funVar 2 0 ![trLTerm t₁, trLTerm t₂]
  | .mul t₁ t₂ => .funVar 2 1 ![trLTerm t₁, trLTerm t₂]
  | .app j t => .funVar 1 (j + 10) ![trLTerm t]
def trLForm : LForm → SOLFormula binSig
  | .eq t₁ t₂ => .eq (trLTerm t₁) (trLTerm t₂)
  | .le t₁ t₂ => solLe (trLTerm t₁) (trLTerm t₂)
  | .not ψ => .not (trLForm ψ)
  | .and ψ₁ ψ₂ => .and (trLForm ψ₁) (trLForm ψ₂)
  | .allNat i ψ => .allObj (i + 10) (solImp (solInC (.var 0) (.var (i + 10))) (trLForm ψ))
  | .exNat i ψ => solExObj (i + 10) (.and (solInC (.var 0) (.var (i + 10))) (trLForm ψ))
  | .allReal j ψ => .allFun 1 (j + 10) (solImp (solClosedOnSpine (j + 10)) (trLForm ψ))
  | .exReal j ψ => solExFun 1 (j + 10) (.and (solClosedOnSpine (j + 10)) (trLForm ψ))
def bindZeroNats : ℕ → SOLFormula binSig → SOLFormula binSig
  | 0, φ => φ
  | M + 1, φ => solExObj (M + 10) (.and (.eq (.var (M + 10)) (.var 0)) (bindZeroNats M φ))
def bindInitReals : ℕ → SOLFormula binSig → SOLFormula binSig
  | 0, φ => φ
  | 1, φ =>
    solExFun 1 10 (.and (.allObj 6 (solImp (solInC (.var 0) (.var 6))
      (.eq (.funVar 1 10 ![.var 6]) (.funVar 1 1 ![.var 6])))) φ)
  | M + 2, φ =>
    solExFun 1 (M + 11) (.and (.allObj 6 (solImp (solInC (.var 0) (.var 6))
      (.eq (.funVar 1 (M + 11) ![.var 6]) (.var 0)))) (bindInitReals (M + 1) φ))
def encodeLForm (ψ : LForm) : SOLFormula binSig :=
  let axSucc : SOLFormula binSig :=
    .allObj 7 (solImp (solInC (.var 0) (.var 7)) (solIsS (.var 7) (.funVar 1 0 ![.var 7])))
  let axAdd : SOLFormula binSig :=
    .allObj 7 (solImp (solInC (.var 0) (.var 7))
      (.and (.eq (.funVar 2 0 ![.var 7, .var 0]) (.var 7))
        (.allObj 8 (solImp (solInC (.var 0) (.var 8))
          (.eq (.funVar 2 0 ![.var 7, .funVar 1 0 ![.var 8]])
               (.funVar 1 0 ![.funVar 2 0 ![.var 7, .var 8]]))))))
  let axMul : SOLFormula binSig :=
    .allObj 7 (solImp (solInC (.var 0) (.var 7))
      (.and (.eq (.funVar 2 1 ![.var 7, .var 0]) (.var 0))
        (.allObj 8 (solImp (solInC (.var 0) (.var 8))
          (.eq (.funVar 2 1 ![.var 7, .funVar 1 0 ![.var 8]])
               (.funVar 2 0 ![.funVar 2 1 ![.var 7, .var 8], .var 7]))))))
  let axZ : SOLFormula binSig :=
    .allObj 7 (solImp (solInC (.var 0) (.var 7)) (solIsE (.var 7) (.funVar 1 1 ![.var 7])))
  solExObj 0 (.and (solIsZ (.var 0))
    (solExFun 1 0 (solExFun 2 0 (solExFun 2 1 (solExFun 1 1
      (.and axSucc (.and axAdd (.and axMul (.and axZ
        (bindZeroNats ψ.maxNat (bindInitReals (max ψ.maxReal 1) (trLForm ψ))))))))))))
lemma termClosed_mono {σ : FinSig} {bO₁ bO₂ : Finset ℕ} {bF₁ bF₂ : Finset (ℕ × ℕ)}
    {t : SOLTerm σ} (ht : termClosed bO₁ bF₁ t) (hO : bO₁ ⊆ bO₂) (hF : bF₁ ⊆ bF₂) :
    termClosed bO₂ bF₂ t := by
  induction t with
  | var k => exact hO ht
  | func j args ih => intro i; exact ih i (ht i)
  | funVar r k args ih => exact ⟨hF ht.1, fun i => ih i (ht.2 i)⟩
lemma formulaClosed_solIsSpine {bO : Finset ℕ} {bR bF : Finset (ℕ × ℕ)} {t : SOLTerm binSig}
    (ht : termClosed bO bF t) : formulaClosed bO bR bF (solIsSpine t) := by
  have ht' : termClosed (insert 2 (insert 1 bO)) bF t :=
    termClosed_mono ht (fun x hx => mem_insert_of_mem (mem_insert_of_mem hx))
      (Finset.Subset.refl _)
  refine ⟨⟨mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _⟩,
    fun i => ?_, fun i => ?_⟩ <;>
    fin_cases i <;> simp [termClosed, ht']
lemma formulaClosed_solIsSucc {bO : Finset ℕ} {bR bF : Finset (ℕ × ℕ)} {t₁ t₂ : SOLTerm binSig}
    (h1 : termClosed bO bF t₁) (h2 : termClosed bO bF t₂) :
    formulaClosed bO bR bF (solIsS t₁ t₂) := by
  refine ⟨formulaClosed_solIsSpine h1, formulaClosed_solIsSpine h2, ⟨h1, h2⟩, fun i => ?_⟩
  fin_cases i <;> assumption
lemma formulaClosed_solIsEval {bO : Finset ℕ} {bR bF : Finset (ℕ × ℕ)} {t₁ t₂ : SOLTerm binSig}
    (h1 : termClosed bO bF t₁) (h2 : termClosed bO bF t₂) :
    formulaClosed bO bR bF (solIsE t₁ t₂) := by
  have h1' := termClosed_mono h1 (Finset.subset_insert 3 bO) (Finset.Subset.refl _)
  have h2' := termClosed_mono h2 (Finset.subset_insert 3 bO) (Finset.Subset.refl _)
  refine ⟨formulaClosed_solIsSpine h1, formulaClosed_solIsSpine h2,
    formulaClosed_solIsSpine (mem_insert_self 3 bO),
    ⟨fun i => ?_, fun i => ?_⟩⟩ <;>
    fin_cases i <;> simp [termClosed, h1', h2']
lemma fc_solInComp {bO : Finset ℕ} {bR bF : Finset (ℕ × ℕ)} {tO tU : SOLTerm binSig}
    (hO : termClosed bO bF tO) (hU : termClosed bO bF tU) :
    formulaClosed bO bR bF (solInC tO tU) := by
  refine ⟨⟨mem_insert_self _ _, fun i => by fin_cases i; exact hO⟩,
    ⟨⟨⟨mem_insert_self _ _, fun i => by
        fin_cases i; exact mem_insert_of_mem (mem_insert_self _ _)⟩,
      formulaClosed_solIsSucc (mem_insert_of_mem (mem_insert_self _ _))
        (mem_insert_self _ _)⟩,
     ⟨mem_insert_self _ _, fun i => by fin_cases i; exact mem_insert_self _ _⟩⟩,
    ⟨mem_insert_self _ _, fun i => by fin_cases i; exact hU⟩⟩
lemma trLTerm_closed {bO : Finset ℕ} {bF : Finset (ℕ × ℕ)} (t : LTerm)
    (h0 : 0 ∈ bO) (hS : (1, 0) ∈ bF) (hA : (2, 0) ∈ bF) (hM : (2, 1) ∈ bF)
    (hN : ∀ i < t.maxNat, i + 10 ∈ bO) (hR : ∀ j < t.maxReal, (1, j + 10) ∈ bF) :
    termClosed bO bF (trLTerm t) := by
  induction t with
  | const c =>
    have hc : ∀ m, termClosed bO bF (trLConst m) := by
      intro m; induction m with
      | zero => exact h0
      | succ m ih => exact ⟨hS, fun i => by fin_cases i; exact ih⟩
    exact hc c
  | nvar i => exact hN i (by simp [LTerm.maxNat])
  | add t₁ t₂ ih₁ ih₂ =>
    refine ⟨hA, fun i => ?_⟩
    fin_cases i
    · exact ih₁ (fun k hk => hN k (lt_of_lt_of_le hk (le_max_left _ _)))
        (fun j hj => hR j (lt_of_lt_of_le hj (le_max_left _ _)))
    · exact ih₂ (fun k hk => hN k (lt_of_lt_of_le hk (le_max_right _ _)))
        (fun j hj => hR j (lt_of_lt_of_le hj (le_max_right _ _)))
  | mul t₁ t₂ ih₁ ih₂ =>
    refine ⟨hM, fun i => ?_⟩
    fin_cases i
    · exact ih₁ (fun k hk => hN k (lt_of_lt_of_le hk (le_max_left _ _)))
        (fun j hj => hR j (lt_of_lt_of_le hj (le_max_left _ _)))
    · exact ih₂ (fun k hk => hN k (lt_of_lt_of_le hk (le_max_right _ _)))
        (fun j hj => hR j (lt_of_lt_of_le hj (le_max_right _ _)))
  | app j t ih =>
    refine ⟨hR j (lt_of_lt_of_le (lt_succ_self j) (le_max_left _ _)), fun i => ?_⟩
    fin_cases i
    exact ih hN (fun j' hj' => hR j' (lt_of_lt_of_le hj' (le_max_right _ _)))
lemma trLForm_closed (ψ : LForm) :
    ∀ {bO : Finset ℕ} {bR bF : Finset (ℕ × ℕ)},
      0 ∈ bO → (1, 0) ∈ bF → (2, 0) ∈ bF → (2, 1) ∈ bF →
      (∀ i < ψ.maxNat, i + 10 ∈ bO) → (∀ j < ψ.maxReal, (1, j + 10) ∈ bF) →
      formulaClosed bO bR bF (trLForm ψ) := by
  induction ψ with
  | eq t₁ t₂ =>
    intro bO bR bF h0 hS hA hM hN hR
    exact ⟨trLTerm_closed t₁ h0 hS hA hM (fun i hi => hN i (lt_of_lt_of_le hi (le_max_left _ _)))
             (fun j hj => hR j (lt_of_lt_of_le hj (le_max_left _ _))),
           trLTerm_closed t₂ h0 hS hA hM (fun i hi => hN i (lt_of_lt_of_le hi (le_max_right _ _)))
             (fun j hj => hR j (lt_of_lt_of_le hj (le_max_right _ _)))⟩
  | le t₁ t₂ =>
    intro bO bR bF h0 hS hA hM hN hR
    have ht1 := termClosed_mono (trLTerm_closed t₁ h0 hS hA hM
      (fun i hi => hN i (lt_of_lt_of_le hi (le_max_left _ _)))
      (fun j hj => hR j (lt_of_lt_of_le hj (le_max_left _ _))))
      (Finset.subset_insert 6 bO) (Finset.Subset.refl _)
    have ht2 := termClosed_mono (trLTerm_closed t₂ h0 hS hA hM
      (fun i hi => hN i (lt_of_lt_of_le hi (le_max_right _ _)))
      (fun j hj => hR j (lt_of_lt_of_le hj (le_max_right _ _))))
      (Finset.subset_insert 6 bO) (Finset.Subset.refl _)
    refine ⟨fc_solInComp (mem_insert_of_mem h0) (mem_insert_self 6 bO),
      ⟨⟨hA, fun i => by fin_cases i <;> [exact ht1; exact mem_insert_self 6 bO]⟩, ht2⟩⟩
  | not ψ ih =>
    intro bO bR bF h0 hS hA hM hN hR; exact ih h0 hS hA hM hN hR
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro bO bR bF h0 hS hA hM hN hR
    exact ⟨ih₁ h0 hS hA hM (fun i hi => hN i (lt_of_lt_of_le hi (le_max_left _ _)))
             (fun j hj => hR j (lt_of_lt_of_le hj (le_max_left _ _))),
           ih₂ h0 hS hA hM (fun i hi => hN i (lt_of_lt_of_le hi (le_max_right _ _)))
             (fun j hj => hR j (lt_of_lt_of_le hj (le_max_right _ _)))⟩
  | allNat i ψ ih =>
    intro bO bR bF h0 hS hA hM hN hR
    refine ⟨fc_solInComp (mem_insert_of_mem h0) (mem_insert_self _ _),
      ih (mem_insert_of_mem h0) hS hA hM
        (fun k hk => mem_insert_of_mem (hN k (lt_of_lt_of_le hk (le_max_right _ _)))) hR⟩
  | exNat i ψ ih =>
    intro bO bR bF h0 hS hA hM hN hR
    refine ⟨fc_solInComp (mem_insert_of_mem h0) (mem_insert_self _ _),
      ih (mem_insert_of_mem h0) hS hA hM
        (fun k hk => mem_insert_of_mem (hN k (lt_of_lt_of_le hk (le_max_right _ _)))) hR⟩
  | allReal j ψ ih =>
    intro bO bR bF h0 hS hA hM hN hR
    refine ⟨⟨fc_solInComp (mem_insert_of_mem h0) (mem_insert_self 6 bO),
      fc_solInComp (mem_insert_of_mem h0)
        ⟨mem_insert_self _ _, fun i => by fin_cases i; exact mem_insert_self 6 bO⟩⟩,
      ih h0 (mem_insert_of_mem hS) (mem_insert_of_mem hA) (mem_insert_of_mem hM)
        hN (fun j' hj' => mem_insert_of_mem (hR j' (lt_of_lt_of_le hj' (le_max_right _ _))))⟩
  | exReal j ψ ih =>
    intro bO bR bF h0 hS hA hM hN hR
    refine ⟨⟨fc_solInComp (mem_insert_of_mem h0) (mem_insert_self 6 bO),
      fc_solInComp (mem_insert_of_mem h0)
        ⟨mem_insert_self _ _, fun i => by fin_cases i; exact mem_insert_self 6 bO⟩⟩,
      ih h0 (mem_insert_of_mem hS) (mem_insert_of_mem hA) (mem_insert_of_mem hM)
        hN (fun j' hj' => mem_insert_of_mem (hR j' (lt_of_lt_of_le hj' (le_max_right _ _))))⟩
lemma encodeLForm_isSentence (ψ : LForm) : IsSentence (encodeLForm ψ) := by
  have hbindR : ∀ M {bO : Finset ℕ} {bR bF : Finset (ℕ × ℕ)} {φ : SOLFormula binSig},
      0 ∈ bO → (1, 1) ∈ bF →
      (∀ {bF'}, bF ⊆ bF' → (∀ j < M, (1, j + 10) ∈ bF') → formulaClosed bO bR bF' φ) →
      formulaClosed bO bR bF (bindInitReals M φ) := by
    intro M
    induction M with
    | zero =>
      intro bO bR bF φ _ _ hφ
      exact hφ (Finset.Subset.refl _) fun j hj => (Nat.not_lt_zero j hj).elim
    | succ M ih =>
      cases M with
      | zero =>
        intro bO bR bF φ h0 hZ hφ
        refine ⟨⟨fc_solInComp (mem_insert_of_mem h0) (mem_insert_self 6 bO),
          ⟨⟨mem_insert_self _ _, fun i => by fin_cases i; exact mem_insert_self 6 bO⟩,
           ⟨mem_insert_of_mem hZ, fun i => by fin_cases i; exact mem_insert_self 6 bO⟩⟩⟩,
          hφ (Finset.subset_insert _ _) fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0; exact mem_insert_self _ _⟩
      | succ M =>
        intro bO bR bF φ h0 hZ hφ
        refine ⟨⟨fc_solInComp (mem_insert_of_mem h0) (mem_insert_self 6 bO),
          ⟨⟨mem_insert_self _ _, fun i => by fin_cases i; exact mem_insert_self 6 bO⟩,
           mem_insert_of_mem h0⟩⟩,
          ih h0 (mem_insert_of_mem hZ) fun hsub hj =>
            hφ ((Finset.subset_insert _ _).trans hsub) fun j' hj' => by
              rcases lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
              · exact hj j' hlt
              · exact hsub (mem_insert_self _ _)⟩
  have hbindN : ∀ M {bO : Finset ℕ} {bR bF : Finset (ℕ × ℕ)} {φ : SOLFormula binSig},
      0 ∈ bO →
      (∀ {bO'}, bO ⊆ bO' → (∀ i < M, i + 10 ∈ bO') → formulaClosed bO' bR bF φ) →
      formulaClosed bO bR bF (bindZeroNats M φ) := by
    intro M
    induction M with
    | zero =>
      intro bO bR bF φ _ hφ
      exact hφ (Finset.Subset.refl _) fun i hi => (Nat.not_lt_zero i hi).elim
    | succ M ih =>
      intro bO bR bF φ h0 hφ
      refine ⟨⟨mem_insert_self _ _, mem_insert_of_mem h0⟩,
        ih (mem_insert_of_mem h0) fun hsub hi =>
          hφ ((Finset.subset_insert _ _).trans hsub) fun i' hi' => by
            rcases lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
            · exact hi i' hlt
            · exact hsub (mem_insert_self _ _)⟩
  dsimp [IsSentence, encodeLForm, solExObj, solExFun, solIsZ, solEdge, formulaClosed]
  refine ⟨fun i => by fin_cases i <;> simp [termClosed],
    ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨fc_solInComp (by simp [termClosed]) (by simp [termClosed]),
      formulaClosed_solIsSucc (by simp [termClosed]) ⟨by simp,
        fun i => by fin_cases i; simp [termClosed]⟩⟩
  ·
    refine ⟨fc_solInComp (by simp [termClosed]) (by simp [termClosed]),
      ⟨⟨by simp, fun i => by fin_cases i <;> simp [termClosed]⟩, by simp [termClosed]⟩,
      ⟨fc_solInComp (by simp [termClosed]) (by simp [termClosed]),
        ⟨⟨by simp, fun i => by fin_cases i <;> [simp [termClosed]; exact ⟨by simp,
          fun j => by fin_cases j; simp [termClosed]⟩]⟩,
         ⟨by simp, fun i => by fin_cases i; exact ⟨by simp,
           fun j => by fin_cases j <;> simp [termClosed]⟩⟩⟩⟩⟩
  ·
    refine ⟨fc_solInComp (by simp [termClosed]) (by simp [termClosed]),
      ⟨⟨by simp, fun i => by fin_cases i <;> simp [termClosed]⟩, by simp [termClosed]⟩,
      ⟨fc_solInComp (by simp [termClosed]) (by simp [termClosed]),
        ⟨⟨by simp, fun i => by fin_cases i <;> [simp [termClosed]; exact ⟨by simp,
          fun j => by fin_cases j; simp [termClosed]⟩]⟩,
         ⟨by simp, fun i => by fin_cases i <;>
           [exact ⟨by simp, fun j => by fin_cases j <;> simp [termClosed]⟩; simp [termClosed]]⟩⟩⟩⟩
  ·
    refine ⟨fc_solInComp (by simp [termClosed]) (by simp [termClosed]),
      formulaClosed_solIsEval (by simp [termClosed]) ⟨by simp,
        fun i => by fin_cases i; simp [termClosed]⟩⟩
  ·
    refine hbindN ψ.maxNat (by simp) fun hO hi =>
      hbindR (max ψ.maxReal 1) (hO (by simp)) (by simp) fun hF hj =>
        trLForm_closed ψ (hO (by simp)) (hF (by simp)) (hF (by simp)) (hF (by simp))
          hi (fun j hj' => hj j (lt_of_lt_of_le hj' (le_max_left _ _)))
@[simp] lemma sat_solOr {σ : FinSig} {M : Type} (S : Struct σ M) (vO vR vF φ ψ) :
    Sat S vO vR vF (solOr φ ψ) ↔ Sat S vO vR vF φ ∨ Sat S vO vR vF ψ := by
  dsimp [solOr, Sat]; tauto
@[simp] lemma sat_solImp {σ : FinSig} {M : Type} (S : Struct σ M) (vO vR vF φ ψ) :
    Sat S vO vR vF (solImp φ ψ) ↔ (Sat S vO vR vF φ → Sat S vO vR vF ψ) := by
  dsimp [solImp, solOr, Sat]; tauto
@[simp] lemma sat_solExObj {σ : FinSig} {M : Type} (S : Struct σ M) (vO vR vF k φ) :
    Sat S vO vR vF (solExObj k φ) ↔ ∃ a : M, Sat S (update vO k a) vR vF φ := by
  dsimp [solExObj, Sat]; simp
@[simp] lemma sat_solExFun {σ : FinSig} {M : Type} (S : Struct σ M) (vO vR vF r k φ) :
    Sat S vO vR vF (solExFun r k φ) ↔
      ∃ F : (Fin r → M) → M, Sat S vO vR
        (fun r' => if h : r' = r then h ▸ update (vF r) k F else vF r') φ := by
  dsimp [solExFun, Sat]; simp
lemma sat_solEdge (x : Baire) (vO vR vF) (t₁ t₂ : SOLTerm binSig) :
    Sat (A_graph x) vO vR vF (solEdge t₁ t₂) ↔
      graphEdge x (evalTerm (A_graph x) vO vF t₁) (evalTerm (A_graph x) vO vF t₂) := Iff.rfl
lemma sat_isZ (x : Baire) (vO vR vF) (t : SOLTerm binSig) :
    Sat (A_graph x) vO vR vF (solIsZ t) ↔ (evalTerm (A_graph x) vO vF t).2 = .inl 0 := by
  rw [solIsZ, sat_solEdge]; dsimp [graphEdge]; constructor
  · rintro ⟨_, ⟨h, _⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩⟩
    · exact h
    · rw [h1] at h2; exact (by have := Sum.inl.inj h2; omega)
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
  · intro h; exact ⟨rfl, Or.inl ⟨h, h⟩⟩
lemma sat_solIsSpine (x : Baire) (vO vR vF) {t : SOLTerm binSig}
    (ht : ∀ vO', (∀ k, k ≠ 1 → k ≠ 2 → vO' k = vO k) →
      evalTerm (A_graph x) vO' vF t = evalTerm (A_graph x) vO vF t) :
    Sat (A_graph x) vO vR vF (solIsSpine t) ↔ ∃ n, (evalTerm (A_graph x) vO vF t).2 = .inl n := by
  dsimp only [solIsSpine]; simp only [sat_solExObj, Sat, sat_solEdge]
  have hev : ∀ w₁ w₂, evalTerm (A_graph x) (update (update vO 1 w₁) 2 w₂) vF t =
        evalTerm (A_graph x) vO vF t := fun w₁ w₂ =>
    ht _ fun k h1 h2 => by rw [uNe h2, uNe h1]
  constructor
  · rintro ⟨w₁, w₂, hne, h1, h2⟩; rw [hev w₁ w₂] at h1 h2
    simp only [evalTerm, uNe (by omega : 1 ≠ 2), update_self] at hne h1 h2
    cases hp : (evalTerm (A_graph x) vO vF t).2 with
    | inl n => exact ⟨n, rfl⟩
    | inr n =>
      have hw1 : w₁ = ((evalTerm (A_graph x) vO vF t).1,
          .inl (patch x (evalTerm (A_graph x) vO vF t).1 n)) := by
        rcases h1 with ⟨hs, ⟨h, _⟩ | ⟨m, h, _⟩ | ⟨m, h, _⟩ | ⟨m, h, hq⟩⟩ <;> rw [hp] at h
        · cases h
        · cases h
        · cases h
        · rcases Sum.inr.inj h with rfl; exact Prod.ext hs.symm hq
      have hw2 : w₂ = ((evalTerm (A_graph x) vO vF t).1,
          .inl (patch x (evalTerm (A_graph x) vO vF t).1 n)) := by
        rcases h2 with ⟨hs, ⟨h, _⟩ | ⟨m, h, _⟩ | ⟨m, h, _⟩ | ⟨m, h, hq⟩⟩ <;> rw [hp] at h
        · cases h
        · cases h
        · cases h
        · rcases Sum.inr.inj h with rfl; exact Prod.ext hs.symm hq
      exact (hne (hw1.trans hw2.symm)).elim
  · rintro ⟨n, hn⟩; let p := evalTerm (A_graph x) vO vF t
    refine ⟨(p.1, .inl (n + 1)), (p.1, .inr n), ?_, ?_, ?_⟩
    · simp only [evalTerm, uNe (by omega : 1 ≠ 2), update_self]
      intro heq; have := congrArg Prod.snd heq; cases this
    · rw [hev]; simp only [evalTerm, uNe (by omega : 1 ≠ 2), update_self]
      exact ⟨rfl, Or.inr (Or.inl ⟨n, hn, rfl⟩)⟩
    · rw [hev]; simp only [evalTerm, update_self]
      exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨n, hn, rfl⟩))⟩
lemma sat_isS (x : Baire) (vO vR vF) {t₁ t₂ : SOLTerm binSig}
    (ht1 : ∀ vO', (∀ k, k ≠ 1 → k ≠ 2 → vO' k = vO k) →
      evalTerm (A_graph x) vO' vF t₁ = evalTerm (A_graph x) vO vF t₁)
    (ht2 : ∀ vO', (∀ k, k ≠ 1 → k ≠ 2 → vO' k = vO k) →
      evalTerm (A_graph x) vO' vF t₂ = evalTerm (A_graph x) vO vF t₂) :
    Sat (A_graph x) vO vR vF (solIsS t₁ t₂) ↔
      (evalTerm (A_graph x) vO vF t₁).1 = (evalTerm (A_graph x) vO vF t₂).1 ∧
      ∃ n, (evalTerm (A_graph x) vO vF t₁).2 = .inl n ∧
           (evalTerm (A_graph x) vO vF t₂).2 = .inl (n + 1) := by
  dsimp only [solIsS, Sat]
  rw [sat_solIsSpine x vO vR vF ht1, sat_solIsSpine x vO vR vF ht2, sat_solEdge]
  dsimp [graphEdge]; constructor
  · rintro ⟨⟨n₁, hn1⟩, ⟨n₂, hn2⟩, hne, hs, ⟨h1, h2⟩ | ⟨m, h1, h2⟩ | ⟨m, _, h2⟩ | ⟨m, h1, _⟩⟩
    · exfalso; apply hne; apply Prod.ext hs; rw [h1, h2]
    · exact ⟨hs, m, h1, h2⟩
    · rw [hn2] at h2; cases h2
    · rw [hn1] at h1; cases h1
  · rintro ⟨hs, n, h1, h2⟩; refine ⟨⟨n, h1⟩, ⟨n + 1, h2⟩, ?_, hs, Or.inr (Or.inl ⟨n, h1, h2⟩)⟩
    intro heq; have := congrArg Prod.snd heq; rw [h1, h2] at this; have := Sum.inl.inj this; omega
lemma sat_isE (x : Baire) (vO vR vF) {t₁ t₂ : SOLTerm binSig}
    (ht1 : ∀ vO', (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 3 → vO' k = vO k) →
      evalTerm (A_graph x) vO' vF t₁ = evalTerm (A_graph x) vO vF t₁)
    (ht2 : ∀ vO', (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 3 → vO' k = vO k) →
      evalTerm (A_graph x) vO' vF t₂ = evalTerm (A_graph x) vO vF t₂) :
    Sat (A_graph x) vO vR vF (solIsE t₁ t₂) ↔
      (evalTerm (A_graph x) vO vF t₁).1 = (evalTerm (A_graph x) vO vF t₂).1 ∧
      ∃ n, (evalTerm (A_graph x) vO vF t₁).2 = .inl n ∧
           (evalTerm (A_graph x) vO vF t₂).2 = .inl (patch x (evalTerm (A_graph x) vO vF t₁).1 n) :=
             by
  dsimp only [solIsE, Sat]
  rw [sat_solIsSpine x vO vR vF (fun vO' h => ht1 vO' fun k h1 h2 _ => h k h1 h2),
      sat_solIsSpine x vO vR vF (fun vO' h => ht2 vO' fun k h1 h2 _ => h k h1 h2),
      sat_solExObj]
  have he1 : ∀ a, evalTerm (A_graph x) (update vO 3 a) vF t₁ = evalTerm (A_graph x) vO vF t₁ :=
    fun a => ht1 _ fun k _ _ h3 => uNe h3 _ _
  have he2 : ∀ a, evalTerm (A_graph x) (update vO 3 a) vF t₂ = evalTerm (A_graph x) vO vF t₂ :=
    fun a => ht2 _ fun k _ _ h3 => uNe h3 _ _
  constructor
  · rintro ⟨⟨n₁, hn1⟩, ⟨n₂, hn2⟩, a, hna, h1, h2⟩; dsimp only [Sat] at hna
    rw [sat_solIsSpine x _ vR vF (fun vO' h => by
      dsimp only [evalTerm]; exact h 3 (by omega) (by omega))] at hna
    simp only [evalTerm, update_self] at hna; rw [sat_solEdge] at h1 h2
    rw [he1 a] at h1; rw [he2 a] at h2; simp only [evalTerm, update_self] at h1 h2
    cases ha : a.2 with
    | inl m => exact (hna ⟨m, ha⟩).elim
    | inr m =>
      have hm : m = n₁ := by
        rcases h1.2 with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨k, hk1, hk2⟩ | ⟨_, hk1, _⟩
        · rw [ha] at h; cases h
        · rw [ha] at h; cases h
        · rw [hn1] at hk1; rw [ha] at hk2; exact (Sum.inr.inj hk2).trans (Sum.inl.inj hk1).symm
        · rw [hn1] at hk1; cases hk1
      subst hm
      rcases h2.2 with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨k, hk1, hk2⟩
      · rw [ha] at h; cases h
      · rw [ha] at h; cases h
      · rw [ha] at h; cases h
      · rw [ha] at hk1; rcases Sum.inr.inj hk1 with rfl
        exact ⟨h1.1.trans h2.1, m, hn1, by rw [h1.1]; exact hk2⟩
  · rintro ⟨hs, n, hn1, hn2⟩
    refine ⟨⟨n, hn1⟩, ⟨patch x _ n, hn2⟩, ((evalTerm (A_graph x) vO vF t₁).1, .inr n), ?_, ?_, ?_⟩
    · dsimp only [Sat]
      rw [sat_solIsSpine x _ vR vF (fun vO' h => by
        dsimp only [evalTerm]; exact h 3 (by omega) (by omega))]
      rintro ⟨m, hm⟩; simp [evalTerm] at hm
    · rw [sat_solEdge, he1]; simp only [evalTerm, update_self]
      exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨n, hn1, rfl⟩))⟩
    · rw [sat_solEdge, he2]; simp only [evalTerm, update_self]
      exact ⟨hs, Or.inr (Or.inr (Or.inr ⟨n, rfl, hn2⟩))⟩
lemma sat_inC (x : Baire) (vO vR vF) {tO tU : SOLTerm binSig}
    (s : List ℕ) (hO : evalTerm (A_graph x) vO vF tO = (s, .inl 0)) :
    Sat (A_graph x) vO vR vF (solInC tO tU) ↔
      ∃ n : ℕ, evalTerm (A_graph x) vO vF tU = (s, .inl n) := by
  dsimp only [solInC]; simp only [Sat, sat_solImp, ↓reduceDIte, update_self]
  have hfin1 : ∀ a : Dom, (fun _ : Fin 1 => a) = ![a] := fun a => by funext i; fin_cases i; rfl
  constructor
  · intro hall; let R : (Fin 1 → Dom) → Prop := fun v => ∃ n : ℕ, v 0 = (s, .inl n)
    refine hall R ⟨0, by simpa using hO⟩ ?_; intro a b ⟨ha, hsucc⟩
    rw [sat_isS x _ _ vF
      (fun vO' h => by dsimp only [evalTerm]; exact h 4 (by omega) (by omega))
      (fun vO' h => by dsimp only [evalTerm]; exact h 5 (by omega) (by omega))] at hsucc
    simp only [evalTerm, uNe (by omega : 4 ≠ 5), update_self] at hsucc; rcases ha with ⟨n, hn⟩
    simp only [Matrix.cons_val_zero, evalTerm, uNe (by omega : 4 ≠ 5), update_self] at hn
    subst hn; rcases hsucc with ⟨hs, m, hm1, hm2⟩
    rcases Sum.inl.inj hm1 with rfl; exact ⟨n + 1, by simp [evalTerm]; exact Prod.ext hs.symm hm2⟩
  · rintro ⟨n, hn⟩ R hR0 hRstep
    have hstep : ∀ m, R ![(s, .inl m)] := by
      intro m
      induction m with
      | zero =>
        have harg : (fun idx : Fin 1 => evalTerm (A_graph x) vO vF (![tO] idx)) = ![(s,
          .inl 0)] := by
          funext idx; fin_cases idx; exact hO
        rwa [harg] at hR0
      | succ m ih =>
        have h1 := hRstep (s, .inl m) (s, .inl (m + 1)) ⟨?_, ?_⟩
        · have harg : (fun idx : Fin 1 => evalTerm (A_graph x)
              (update (update vO 4 (s, .inl m)) 5 (s, .inl (m + 1))) vF
              (![SOLTerm.var 5] idx)) = ![(s, .inl (m + 1))] := by
            funext idx; fin_cases idx; simp [evalTerm]
          rwa [harg] at h1
        · have harg : (fun idx : Fin 1 => evalTerm (A_graph x)
              (update (update vO 4 (s, .inl m)) 5 (s, .inl (m + 1))) vF
              (![SOLTerm.var 4] idx)) = ![(s, .inl m)] := by
            funext idx; fin_cases idx
            simp [evalTerm]
          rw [harg]; exact ih
        · rw [sat_isS x _ _ vF
            (fun vO' h => by dsimp only [evalTerm]; exact h 4 (by omega) (by omega))
            (fun vO' h => by dsimp only [evalTerm]; exact h 5 (by omega) (by omega))]
          simp [evalTerm]
    have harg : (fun idx : Fin 1 => evalTerm (A_graph x) vO vF (![tU] idx)) = ![(s, .inl n)] := by
      funext idx; fin_cases idx; exact hn
    rw [harg]; exact hstep n
lemma evalTerm_funVar1_congr {M : Type} (S : Struct binSig M) (vO vO' : ℕ → M)
    (vF : (r : ℕ) → ℕ → (Fin r → M) → M) (k m : ℕ) (h : vO' m = vO m) :
    evalTerm S vO' vF (.funVar 1 k ![.var m]) = evalTerm S vO vF (.funVar 1 k ![.var m]) := by
  dsimp [evalTerm]; congr 1; funext i; fin_cases i; exact h
lemma exists_sol_sentence_of_lform (ψ : LForm) :
    ∃ φ : SOLFormula binSig, IsSentence φ ∧
      ∀ x : Baire, Models (A_graph x) φ ↔
        ∃ z : Baire, E0 x z ∧ LSat (fun _ => 0) (fun j => if j = 0 then z else fun _ => 0) ψ := by
  refine ⟨encodeLForm ψ, encodeLForm_isSentence ψ, fun x => ?_⟩
  rw [models_iff_sat (A_graph x) (encodeLForm_isSentence ψ) ([], .inl 0)]
  have htrT : ∀ (s : List ℕ) (vO : ℕ → Dom) (vF : (r : ℕ) → ℕ → (Fin r → Dom) → Dom)
      (vn : ℕ → ℕ) (rn : ℕ → Baire),
      vO 0 = (s, .inl 0) →
      (∀ n, vF 1 0 ![(s, .inl n)] = (s, .inl (n + 1))) →
      (∀ n m, vF 2 0 ![(s, .inl n), (s, .inl m)] = (s, .inl (n + m))) →
      (∀ n m, vF 2 1 ![(s, .inl n), (s, .inl m)] = (s, .inl (n * m))) →
      ∀ (t : LTerm),
        (∀ i < t.maxNat, vO (i + 10) = (s, .inl (vn i))) →
        (∀ j < t.maxReal, ∀ n, vF 1 (j + 10) ![(s, .inl n)] = (s, .inl (rn j n))) →
        evalTerm (A_graph x) vO vF (trLTerm t) = (s, .inl (LEval vn rn t)) := by
    intro s vO vF vn rn h0 hS hA hM t
    induction t with
    | const c =>
      intro _ _
      have hc : ∀ m, evalTerm (A_graph x) vO vF (trLConst m) = (s, .inl m) := by
        intro m; induction m with
        | zero => exact h0
        | succ m ih =>
          dsimp [trLConst, evalTerm]
          have hv : (fun i : Fin 1 => evalTerm (A_graph x) vO vF (![trLConst m] i)) = ![(s,
            .inl m)] := by
            funext i; fin_cases i; exact ih
          rw [hv, hS]
      exact hc c
    | nvar i => intro hN _; exact hN i (by simp [LTerm.maxNat])
    | add t₁ t₂ ih₁ ih₂ =>
      intro hN hR; dsimp [trLTerm, evalTerm, LEval]
      have h1 := ih₁ (fun i hi => hN i (lt_of_lt_of_le hi (le_max_left _ _)))
        (fun j hj => hR j (lt_of_lt_of_le hj (le_max_left _ _)))
      have h2 := ih₂ (fun i hi => hN i (lt_of_lt_of_le hi (le_max_right _ _)))
        (fun j hj => hR j (lt_of_lt_of_le hj (le_max_right _ _)))
      have hv : (fun i : Fin 2 => evalTerm (A_graph x) vO vF (![trLTerm t₁, trLTerm t₂] i)) =
          ![(s, .inl (LEval vn rn t₁)), (s, .inl (LEval vn rn t₂))] := by
        funext i; fin_cases i <;> [exact h1; exact h2]
      rw [hv, hA]
    | mul t₁ t₂ ih₁ ih₂ =>
      intro hN hR; dsimp [trLTerm, evalTerm, LEval]
      have h1 := ih₁ (fun i hi => hN i (lt_of_lt_of_le hi (le_max_left _ _)))
        (fun j hj => hR j (lt_of_lt_of_le hj (le_max_left _ _)))
      have h2 := ih₂ (fun i hi => hN i (lt_of_lt_of_le hi (le_max_right _ _)))
        (fun j hj => hR j (lt_of_lt_of_le hj (le_max_right _ _)))
      have hv : (fun i : Fin 2 => evalTerm (A_graph x) vO vF (![trLTerm t₁, trLTerm t₂] i)) =
          ![(s, .inl (LEval vn rn t₁)), (s, .inl (LEval vn rn t₂))] := by
        funext i; fin_cases i <;> [exact h1; exact h2]
      rw [hv, hM]
    | app j t ih =>
      intro hN hR; dsimp [trLTerm, evalTerm, LEval]
      have h1 := ih hN (fun j' hj' => hR j' (lt_of_lt_of_le hj' (le_max_right _ _)))
      have hv : (fun i : Fin 1 => evalTerm (A_graph x) vO vF (![trLTerm t] i)) =
          ![(s, .inl (LEval vn rn t))] := by funext i; fin_cases i; exact h1
      rw [hv, hR j (lt_of_lt_of_le (lt_succ_self j) (le_max_left _ _))]
  have htrF : ∀ (φ : LForm) (s : List ℕ) (vO : ℕ → Dom) vR
      (vF : (r : ℕ) → ℕ → (Fin r → Dom) → Dom) (vn : ℕ → ℕ) (rn : ℕ → Baire),
      vO 0 = (s, .inl 0) →
      (∀ n, vF 1 0 ![(s, .inl n)] = (s, .inl (n + 1))) →
      (∀ n m, vF 2 0 ![(s, .inl n), (s, .inl m)] = (s, .inl (n + m))) →
      (∀ n m, vF 2 1 ![(s, .inl n), (s, .inl m)] = (s, .inl (n * m))) →
      (∀ i < φ.maxNat, vO (i + 10) = (s, .inl (vn i))) →
      (∀ j < φ.maxReal, ∀ n, vF 1 (j + 10) ![(s, .inl n)] = (s, .inl (rn j n))) →
      (Sat (A_graph x) vO vR vF (trLForm φ) ↔ LSat vn rn φ) := by
    intro φ
    induction φ with
    | eq t₁ t₂ =>
      intro s vO vR vF vn rn h0 hS hA hM hN hR; dsimp [trLForm, Sat, LSat]
      rw [htrT s vO vF vn rn h0 hS hA hM t₁
            (fun i hi => hN i (lt_of_lt_of_le hi (le_max_left _ _)))
            (fun j hj => hR j (lt_of_lt_of_le hj (le_max_left _ _))),
          htrT s vO vF vn rn h0 hS hA hM t₂
            (fun i hi => hN i (lt_of_lt_of_le hi (le_max_right _ _)))
            (fun j hj => hR j (lt_of_lt_of_le hj (le_max_right _ _)))]
      exact ⟨fun h => Sum.inl.inj (congrArg Prod.snd h), fun h => by rw [h]⟩
    | le t₁ t₂ =>
      intro s vO vR vF vn rn h0 hS hA hM hN hR; dsimp only [trLForm, solLe, LSat]
      simp only [sat_solExObj, Sat]; constructor
      · rintro ⟨w, hw, heq⟩; rw [sat_inC x _ vR vF s (by simp [evalTerm, h0])] at hw
        rcases hw with ⟨k, hk⟩; simp only [evalTerm, update_self] at hk; subst hk
        have h1 := htrT s (update vO 6 (s, .inl k)) vF vn rn (by simp [h0]) hS hA hM t₁
          (fun i hi => by rw [uNe (by omega)]; exact hN i (lt_of_lt_of_le hi (le_max_left _ _)))
          (fun j hj => hR j (lt_of_lt_of_le hj (le_max_left _ _)))
        have h2 := htrT s (update vO 6 (s, .inl k)) vF vn rn (by simp [h0]) hS hA hM t₂
          (fun i hi => by rw [uNe (by omega)]; exact hN i (lt_of_lt_of_le hi (le_max_right _ _)))
          (fun j hj => hR j (lt_of_lt_of_le hj (le_max_right _ _)))
        have hv : (fun i : Fin 2 => evalTerm (A_graph x) (update vO 6 (s, .inl k)) vF
            (![trLTerm t₁, .var 6] i)) = ![(s, .inl (LEval vn rn t₁)), (s, .inl k)] := by
          funext i; fin_cases i <;> [exact h1; simp [evalTerm]]
        dsimp [evalTerm] at heq; rw [hv, hA, h2] at heq
        have := Sum.inl.inj (congrArg Prod.snd heq); omega
      · intro hle; let k := LEval vn rn t₂ - LEval vn rn t₁; refine ⟨(s, .inl k), ?_, ?_⟩
        · rw [sat_inC x _ vR vF s (by simp [evalTerm, h0])]; exact ⟨k, by simp [evalTerm]⟩
        · have h1 := htrT s (update vO 6 (s, .inl k)) vF vn rn (by simp [h0]) hS hA hM t₁
            (fun i hi => by rw [uNe (by omega)]; exact hN i (lt_of_lt_of_le hi (le_max_left _ _)))
            (fun j hj => hR j (lt_of_lt_of_le hj (le_max_left _ _)))
          have h2 := htrT s (update vO 6 (s, .inl k)) vF vn rn (by simp [h0]) hS hA hM t₂
            (fun i hi => by rw [uNe (by omega)]; exact hN i (lt_of_lt_of_le hi (le_max_right _ _)))
            (fun j hj => hR j (lt_of_lt_of_le hj (le_max_right _ _)))
          have hv : (fun i : Fin 2 => evalTerm (A_graph x) (update vO 6 (s, .inl k)) vF
              (![trLTerm t₁, .var 6] i)) = ![(s, .inl (LEval vn rn t₁)), (s, .inl k)] := by
            funext i; fin_cases i <;> [exact h1; simp [evalTerm]]
          dsimp [evalTerm]; rw [hv, hA, h2]; congr 2; omega
    | not φ ih =>
      intro s vO vR vF vn rn h0 hS hA hM hN hR
      exact not_congr (ih s vO vR vF vn rn h0 hS hA hM hN hR)
    | and φ₁ φ₂ ih₁ ih₂ =>
      intro s vO vR vF vn rn h0 hS hA hM hN hR
      exact and_congr
        (ih₁ s vO vR vF vn rn h0 hS hA hM
          (fun i hi => hN i (lt_of_lt_of_le hi (le_max_left _ _)))
          (fun j hj => hR j (lt_of_lt_of_le hj (le_max_left _ _))))
        (ih₂ s vO vR vF vn rn h0 hS hA hM
          (fun i hi => hN i (lt_of_lt_of_le hi (le_max_right _ _)))
          (fun j hj => hR j (lt_of_lt_of_le hj (le_max_right _ _))))
    | allNat i φ ih =>
      intro s vO vR vF vn rn h0 hS hA hM hN hR; dsimp only [trLForm, LSat]
      simp only [Sat, sat_solImp]; constructor
      · intro h n
        have h1 := h (s, .inl n) ((sat_inC x _ vR vF s (by simp [evalTerm, h0])).mpr ⟨n,
          by simp [evalTerm]⟩)
        refine (ih s (update vO (i + 10) (s, .inl n)) vR vF (update vn i n) rn
          (by simp [h0]) hS hA hM (fun k hk => ?_) hR).mp h1
        by_cases hki : k = i
        · subst hki; simp
        · rw [uNe (by omega), uNe hki]; exact hN k (lt_of_lt_of_le hk (le_max_right _ _))
      · intro h a ha; rw [sat_inC x _ vR vF s (by simp [evalTerm, h0])] at ha
        rcases ha with ⟨n, hn⟩; simp only [evalTerm, update_self] at hn; subst hn
        refine (ih s (update vO (i + 10) (s, .inl n)) vR vF (update vn i n) rn
          (by simp [h0]) hS hA hM (fun k hk => ?_) hR).mpr (h n)
        by_cases hki : k = i
        · subst hki; simp
        · rw [uNe (by omega), uNe hki]; exact hN k (lt_of_lt_of_le hk (le_max_right _ _))
    | exNat i φ ih =>
      intro s vO vR vF vn rn h0 hS hA hM hN hR; dsimp only [trLForm, LSat]
      simp only [sat_solExObj, Sat]; constructor
      · rintro ⟨a, ha, hsat⟩; rw [sat_inC x _ vR vF s (by simp [evalTerm, h0])] at ha
        rcases ha with ⟨n, hn⟩; simp only [evalTerm, update_self] at hn; subst hn
        refine ⟨n, (ih s (update vO (i + 10) (s, .inl n)) vR vF (update vn i n) rn
          (by simp [h0]) hS hA hM (fun k hk => ?_) hR).mp hsat⟩
        by_cases hki : k = i
        · subst hki; simp
        · rw [uNe (by omega), uNe hki]; exact hN k (lt_of_lt_of_le hk (le_max_right _ _))
      · rintro ⟨n, hsat⟩
        refine ⟨(s, .inl n), (sat_inC x _ vR vF s (by simp [evalTerm, h0])).mpr ⟨n,
          by simp [evalTerm]⟩,
          (ih s (update vO (i + 10) (s, .inl n)) vR vF (update vn i n) rn
            (by simp [h0]) hS hA hM (fun k hk => ?_) hR).mpr hsat⟩
        by_cases hki : k = i
        · subst hki; simp
        · rw [uNe (by omega), uNe hki]; exact hN k (lt_of_lt_of_le hk (le_max_right _ _))
    | allReal j φ ih =>
      intro s vO vR vF vn rn h0 hS hA hM hN hR; dsimp only [trLForm, LSat]
      simp only [Sat, sat_solImp]; constructor
      · intro h y
        let F : (Fin 1 → Dom) → Dom := fun v =>
          match (v 0).2 with | .inl n => (s, .inl (y n)) | .inr _ => (s, .inl 0)
        have hcl : Sat (A_graph x) vO vR
            (fun r' => if h' : r' = 1 then h' ▸ update (vF 1) (j + 10) F else vF r')
            (solClosedOnSpine (j + 10)) := by
          dsimp only [solClosedOnSpine]; simp only [Sat, sat_solImp]; intro a ha
          rw [sat_inC x _ vR _ s (by simp [evalTerm, h0])] at ha ⊢
          rcases ha with ⟨n, hn⟩; simp only [evalTerm, update_self] at hn; subst hn
          exact ⟨y n, by simp [evalTerm, F]⟩
        have h1 := h F hcl
        refine (ih s vO vR _ vn (update rn j y) h0 (by intro n; simp [hS])
          (by intro n m; simp [hA]) (by intro n m; simp [hM]) hN (fun j' hj' n => ?_)).mp h1
        by_cases hjj : j' = j
        · subst hjj; simp [F]
        · simp [uNe (show j' + 10 ≠ j + 10 by omega),
                uNe hjj, hR j' (lt_of_lt_of_le hj' (le_max_right _ _))]
      · intro h F hcl
        have hF : ∀ n, ∃ m, F ![(s, .inl n)] = (s, .inl m) := fun n => by
          dsimp only [solClosedOnSpine] at hcl; simp only [Sat, sat_solImp] at hcl
          have h1 := hcl (s, .inl n) ((sat_inC x _ vR _ s (by simp [evalTerm, h0])).mpr ⟨n,
            by simp [evalTerm]⟩)
          rw [sat_inC x _ vR _ s (by simp [evalTerm, h0])] at h1; rcases h1 with ⟨m, hm⟩
          have hv : (fun i : Fin 1 => evalTerm (A_graph x) (update vO 6 (s, .inl n))
              (fun r' => if h' : r' = 1 then h' ▸ update (vF 1) (j + 10) F else vF r')
              (![.var 6] i)) = ![(s, .inl n)] := by funext i; fin_cases i; simp [evalTerm]
          dsimp [evalTerm] at hm; simp only [update_self] at hm; rw [hv] at hm; exact ⟨m, hm⟩
        choose y hy using hF
        refine (ih s vO vR _ vn (update rn j y) h0 (by intro n; simp [hS])
          (by intro n m; simp [hA]) (by intro n m; simp [hM]) hN (fun j' hj' n => ?_)).mpr (h y)
        by_cases hjj : j' = j
        · subst hjj; simp [hy]
        · simp [uNe (show j' + 10 ≠ j + 10 by omega),
                uNe hjj, hR j' (lt_of_lt_of_le hj' (le_max_right _ _))]
    | exReal j φ ih =>
      intro s vO vR vF vn rn h0 hS hA hM hN hR; dsimp only [trLForm, LSat]
      simp only [sat_solExFun, Sat]; constructor
      · rintro ⟨F, hcl, hsat⟩
        have hF : ∀ n, ∃ m, F ![(s, .inl n)] = (s, .inl m) := fun n => by
          dsimp only [solClosedOnSpine] at hcl; simp only [Sat, sat_solImp] at hcl
          have h1 := hcl (s, .inl n) ((sat_inC x _ vR _ s (by simp [evalTerm, h0])).mpr ⟨n,
            by simp [evalTerm]⟩)
          rw [sat_inC x _ vR _ s (by simp [evalTerm, h0])] at h1; rcases h1 with ⟨m, hm⟩
          have hv : (fun i : Fin 1 => evalTerm (A_graph x) (update vO 6 (s, .inl n))
              (fun r' => if h' : r' = 1 then h' ▸ update (vF 1) (j + 10) F else vF r')
              (![.var 6] i)) = ![(s, .inl n)] := by funext i; fin_cases i; simp [evalTerm]
          dsimp [evalTerm] at hm; simp only [update_self] at hm; rw [hv] at hm; exact ⟨m, hm⟩
        choose y hy using hF
        refine ⟨y, (ih s vO vR _ vn (update rn j y) h0 (by intro n; simp [hS])
          (by intro n m; simp [hA]) (by intro n m; simp [hM]) hN (fun j' hj' n => ?_)).mp hsat⟩
        by_cases hjj : j' = j
        · subst hjj; simp [hy]
        · simp [uNe (show j' + 10 ≠ j + 10 by omega),
                uNe hjj, hR j' (lt_of_lt_of_le hj' (le_max_right _ _))]
      · rintro ⟨y, hsat⟩
        let F : (Fin 1 → Dom) → Dom := fun v =>
          match (v 0).2 with | .inl n => (s, .inl (y n)) | .inr _ => (s, .inl 0)
        have hcl : Sat (A_graph x) vO vR
            (fun r' => if h' : r' = 1 then h' ▸ update (vF 1) (j + 10) F else vF r')
            (solClosedOnSpine (j + 10)) := by
          dsimp only [solClosedOnSpine]; simp only [Sat, sat_solImp]; intro a ha
          rw [sat_inC x _ vR _ s (by simp [evalTerm, h0])] at ha ⊢
          rcases ha with ⟨n, hn⟩; simp only [evalTerm, update_self] at hn; subst hn
          exact ⟨y n, by simp [evalTerm, F]⟩
        refine ⟨F, hcl, (ih s vO vR _ vn (update rn j y) h0 (by intro n; simp [hS])
          (by intro n m; simp [hA]) (by intro n m; simp [hM]) hN (fun j' hj' n => ?_)).mpr hsat⟩
        by_cases hjj : j' = j
        · subst hjj; simp [F]
        · simp [uNe (show j' + 10 ≠ j + 10 by omega),
                uNe hjj, hR j' (lt_of_lt_of_le hj' (le_max_right _ _))]
  have hbindN : ∀ M (s : List ℕ) (vO : ℕ → Dom) vR vF (φ : SOLFormula binSig),
      vO 0 = (s, .inl 0) →
      (Sat (A_graph x) vO vR vF (bindZeroNats M φ) ↔
       Sat (A_graph x) (fun k => if 10 ≤ k ∧ k < M + 10 then (s, .inl 0) else vO k) vR vF φ) := by
    intro M
    induction M with
    | zero =>
      intro s vO vR vF φ _
      have heq : (fun k => if 10 ≤ k ∧ k < 0 + 10 then (s, .inl 0) else vO k) = vO :=
        funext fun k => by split_ifs <;> [omega; rfl]
      rw [heq]; rfl
    | succ M ih =>
      intro s vO vR vF φ h0; dsimp only [bindZeroNats]
      simp only [sat_solExObj, Sat, evalTerm, update_self, uNe (by omega : (0 : ℕ) ≠ M + 10), h0]
      constructor
      · rintro ⟨_, rfl, hsat⟩; rw [ih s _ vR vF φ (by simp [h0])] at hsat
        have heq : (fun k => if 10 ≤ k ∧ k < M + 10 then (s, .inl 0) else update vO (M + 10) (s,
          .inl 0) k) =
            (fun k => if 10 ≤ k ∧ k < M + 1 + 10 then (s, .inl 0) else vO k) := by
          funext k; by_cases hk : k = M + 10
          · subst hk; simp
          · rw [uNe hk]; split_ifs <;> first | rfl | omega
        rwa [heq] at hsat
      · intro hsat; refine ⟨(s, .inl 0), rfl, (ih s _ vR vF φ (by simp [h0])).mpr ?_⟩
        have heq : (fun k => if 10 ≤ k ∧ k < M + 10 then (s, .inl 0) else update vO (M + 10) (s,
          .inl 0) k) =
            (fun k => if 10 ≤ k ∧ k < M + 1 + 10 then (s, .inl 0) else vO k) := by
          funext k; by_cases hk : k = M + 10
          · subst hk; simp
          · rw [uNe hk]; split_ifs <;> first | rfl | omega
        rwa [heq]
  have hbindR : ∀ M (s : List ℕ) (vO : ℕ → Dom) vR (vF : (r : ℕ) → ℕ → (Fin r → Dom) → Dom)
      (φ : SOLFormula binSig),
      vO 0 = (s, .inl 0) → 1 ≤ M →
      (Sat (A_graph x) vO vR vF (bindInitReals M φ) ↔
       ∃ vF' : (r : ℕ) → ℕ → (Fin r → Dom) → Dom,
         (∀ r k, (r ≠ 1 ∨ k < 10 ∨ M + 10 ≤ k) → vF' r k = vF r k) ∧
         (∀ n, vF' 1 10 ![(s, .inl n)] = vF 1 1 ![(s, .inl n)]) ∧
         (∀ j, 1 ≤ j → j < M → ∀ n, vF' 1 (j + 10) ![(s, .inl n)] = (s, .inl 0)) ∧
         Sat (A_graph x) vO vR vF' φ) := by
    intro M
    induction M with
    | zero => intro _ _ _ _ _ _ h1; omega
    | succ M ih =>
      cases M with
      | zero =>
        intro s vO vR vF φ h0 _; dsimp only [bindInitReals]
        simp only [sat_solExFun, Sat, sat_solImp]; constructor
        · rintro ⟨F, hF, hsat⟩
          refine ⟨fun r' => if h' : r' = 1 then h' ▸ update (vF 1) 10 F else vF r',
            fun r' k' h => by
              by_cases hr : r' = 1
              · subst hr; rcases h with h | h | h
                · exact (h rfl).elim
                · simp [uNe (by omega : k' ≠ 10)]
                · simp [uNe (by omega : k' ≠ 10)]
              · simp [hr],
            fun n => ?_, fun j hj1 hj2 => by omega, hsat⟩
          have h1 := hF (s, .inl n) ((sat_inC x _ vR _ s (by simp [evalTerm, h0])).mpr ⟨n,
            by simp [evalTerm]⟩)
          have hv : (fun i : Fin 1 => evalTerm (A_graph x) (update vO 6 (s, .inl n))
              (fun r' => if h' : r' = 1 then h' ▸ update (vF 1) 10 F else vF r')
              (![.var 6] i)) = ![(s, .inl n)] := by funext i; fin_cases i; simp [evalTerm]
          dsimp [evalTerm] at h1; simp only [update_self, uNe (by omega : 1 ≠ 10)] at h1
          rw [hv] at h1; simpa using h1
        · rintro ⟨vF', hkeep, h10, _, hsat⟩; refine ⟨vF' 1 10, fun a ha => ?_, ?_⟩
          · rw [sat_inC x _ vR _ s (by simp [evalTerm, h0])] at ha
            rcases ha with ⟨n, hn⟩; simp only [evalTerm, update_self] at hn; subst hn
            have hv : (fun i : Fin 1 => evalTerm (A_graph x) (update vO 6 (s, .inl n))
                (fun r' => if h' : r' = 1 then h' ▸ update (vF 1) 10 (vF' 1 10) else vF r')
                (![.var 6] i)) = ![(s, .inl n)] := by funext i; fin_cases i; simp [evalTerm]
            dsimp [evalTerm]; simp only [update_self, uNe (by omega : 1 ≠ 10)]
            rw [hv]; exact h10 n
          · have heq : (fun r' =>
            if h' : r' = 1 then h' ▸ update (vF 1) 10 (vF' 1 10) else vF r') = vF' := by
              funext r' k'
              by_cases hr : r' = 1
              · subst hr
                by_cases hk : k' = 10
                · subst hk; simp
                · simp [uNe hk, hkeep 1 k' (by omega)]
              · simp [hr, hkeep r' k' (Or.inl hr)]
            rwa [heq]
      | succ M =>
        intro s vO vR vF φ h0 _; dsimp only [bindInitReals]
        simp only [sat_solExFun, Sat, sat_solImp]; constructor
        · rintro ⟨F, hF, hsat⟩; rw [ih s vO vR _ φ h0 (by omega)] at hsat
          rcases hsat with ⟨vF', hkeep, h10, hrest, hsat'⟩
          refine ⟨vF', fun r' k' h => ?_, ?_, fun j hj1 hj2 n => ?_, hsat'⟩
          · rw [hkeep r' k' (by rcases h with h | h | h <;> omega)]
            by_cases hr : r' = 1
            · subst hr; simp [uNe (by rcases h with h | h | h <;> omega : k' ≠ M + 11)]
            · simp [hr]
          · simpa using h10
          · rcases lt_succ_iff_lt_or_eq.mp hj2 with hlt | rfl
            · exact hrest j hj1 hlt n
            · rw [hkeep 1 (M + 1 + 10) (by omega)]
              simp only [↓reduceDIte, show M + 1 + 10 = M + 11 by omega, update_self]
              have h1 := hF (s, .inl n) ((sat_inC x _ vR _ s (by simp [evalTerm, h0])).mpr ⟨n,
                by simp [evalTerm]⟩)
              have hv : (fun i : Fin 1 => evalTerm (A_graph x) (update vO 6 (s, .inl n))
                  (fun r' => if h' : r' = 1 then h' ▸ update (vF 1) (M + 11) F else vF r')
                  (![.var 6] i)) = ![(s, .inl n)] := by funext i; fin_cases i; simp [evalTerm]
              dsimp [evalTerm] at h1; simp only [update_self, uNe (by omega : 0 ≠ 6), h0] at h1
              rw [hv] at h1; exact h1
        · rintro ⟨vF', hkeep, h10, hrest, hsat'⟩
          refine ⟨vF' 1 (M + 11), fun a ha => ?_, (ih s vO vR _ φ h0 (by omega)).mpr ?_⟩
          · rw [sat_inC x _ vR _ s (by simp [evalTerm, h0])] at ha
            rcases ha with ⟨n, hn⟩; simp only [evalTerm, update_self] at hn; subst hn
            have hv : (fun i : Fin 1 => evalTerm (A_graph x) (update vO 6 (s, .inl n))
                (fun r' =>
                  if h' : r' = 1 then h' ▸ update (vF 1) (M + 11) (vF' 1 (M + 11)) else vF r')
                (![.var 6] i)) = ![(s, .inl n)] := by funext i; fin_cases i; simp [evalTerm]
            dsimp [evalTerm]; simp only [update_self, uNe (by omega : 0 ≠ 6), h0]
            rw [hv]; exact hrest (M + 1) (by omega) (by omega) n
          · refine ⟨vF', fun r' k' h => ?_, ?_, fun j hj1 hj2 => hrest j hj1 (by omega), hsat'⟩
            · by_cases hr : r' = 1
              · subst hr
                by_cases hk : k' = M + 11
                · subst hk; simp
                · simp [uNe hk, hkeep 1 k' (by rcases h with h | h | h <;> omega)]
              · simp [hr, hkeep r' k' (Or.inl hr)]
            · simpa using h10
  dsimp only [encodeLForm]; simp only [sat_solExObj, sat_solExFun, Sat, sat_solImp]; constructor
  · rintro ⟨o, ho0, fS, fA, fM, fZ, haxS, haxA, haxM, haxZ, hbody⟩; rw [sat_isZ] at ho0
    simp only [evalTerm, update_self] at ho0; let s := o.1
    have ho : o = (s, .inl 0) := Prod.ext rfl ho0
    let vO0 := update (fun _ : ℕ => (([] : List ℕ), Sum.inl 0)) 0 o
    have hvO0 : vO0 0 = (s, .inl 0) := by simp [vO0, ho]
    have hfS : ∀ n, fS ![(s, .inl n)] = (s, .inl (n + 1)) := fun n => by
      have h1 := haxS (s, .inl n) ((sat_inC x _ _ _ s (by simp [evalTerm, ho])).mpr ⟨n,
        by simp [evalTerm]⟩)
      rw [sat_isS x _ _ _
        (fun vO' h => by dsimp only [evalTerm]; exact h 7 (by omega) (by omega))
        (fun vO' h => evalTerm_funVar1_congr _ _ _ _ _ _ (h 7 (by omega) (by omega)))] at h1
      dsimp only [evalTerm] at h1
      simp only [show (1 : ℕ) = 2 ↔ False from by decide, ↓reduceDIte,
        update_self, uNe (by omega : 0 ≠ 1)] at h1
      rcases h1 with ⟨hs, m, hm1, hm2⟩; rcases Sum.inl.inj hm1 with rfl; apply Prod.ext
      · exact (congrArg (fun v =>
        (fS v).1) (by funext i; fin_cases i; simp [evalTerm])).trans hs.symm
      · exact (congrArg (fun v => (fS v).2) (by funext i; fin_cases i; simp [evalTerm])).trans hm2
    have hfA : ∀ n m, fA ![(s, .inl n), (s, .inl m)] = (s, .inl (n + m)) := fun n m => by
      rcases haxA (s, .inl n) ((sat_inC x _ _ _ s (by simp [evalTerm, ho])).mpr ⟨n,
        by simp [evalTerm]⟩)
        with ⟨h0, hstep⟩
      induction m with
      | zero =>
        dsimp only [evalTerm] at h0
        simp only [show (2 : ℕ) = 1 ↔ False from by decide, ↓reduceDIte, update_self,
          uNe (by omega : 0 ≠ 1)] at h0
        refine (congrArg fA ?_).trans h0
        funext i; fin_cases i <;> simp [evalTerm, vO0, ho]
      | succ m ih =>
        have h1 := hstep (s, .inl m) ((sat_inC x _ _ _ s (by simp [evalTerm, ho])).mpr ⟨m,
          by simp [evalTerm]⟩)
        dsimp only [evalTerm] at h1
        simp only [show (1 : ℕ) = 2 ↔ False from by decide,
          show (2 : ℕ) = 1 ↔ False from by decide, ↓reduceDIte, update_self,
          uNe (by omega : 0 ≠ 1)] at h1
        refine ((congrArg fA ?_).trans h1).trans ?_
        · funext i; fin_cases i
          · simp [evalTerm, uNe (by omega : 7 ≠ 8)]
          · change ((s, Sum.inl (m + 1)) : Dom) = _; dsimp [evalTerm]
            simp only [show (1 : ℕ) = 2 ↔ False from by decide, ↓reduceDIte,
              uNe (by omega : 0 ≠ 1), update_self]
            rw [← hfS m]; congr 1; funext j; fin_cases j; simp [evalTerm]
        · rw [show n + (m + 1) = n + m + 1 by omega, ← hfS (n + m), ← ih]
          congr 1; funext i; fin_cases i; dsimp [evalTerm]
          simp only [show (2 : ℕ) = 1 ↔ False from by decide, ↓reduceDIte,
            uNe (by omega : 0 ≠ 1), update_self]
          congr 1; funext j; fin_cases j <;> simp [evalTerm, uNe (by omega : 7 ≠ 8)]
    have hfM : ∀ n m, fM ![(s, .inl n), (s, .inl m)] = (s, .inl (n * m)) := fun n m => by
      rcases haxM (s, .inl n) ((sat_inC x _ _ _ s (by simp [evalTerm, ho])).mpr ⟨n,
        by simp [evalTerm]⟩)
        with ⟨h0, hstep⟩
      induction m with
      | zero =>
        dsimp only [evalTerm] at h0
        simp only [show (2 : ℕ) = 1 ↔ False from by decide, ↓reduceDIte, update_self,
          uNe (by omega : 0 ≠ 7)] at h0
        refine ((congrArg fM ?_).trans h0).trans (by simp [vO0, ho])
        funext i; fin_cases i <;> simp [evalTerm, vO0, ho]
      | succ m ih =>
        have h1 := hstep (s, .inl m) ((sat_inC x _ _ _ s (by simp [evalTerm, ho])).mpr ⟨m,
          by simp [evalTerm]⟩)
        dsimp only [evalTerm] at h1
        simp only [show (1 : ℕ) = 2 ↔ False from by decide,
          show (2 : ℕ) = 1 ↔ False from by decide, ↓reduceDIte, update_self,
          uNe (by omega : 0 ≠ 1)] at h1
        refine ((congrArg fM ?_).trans h1).trans ?_
        · funext i; fin_cases i
          · simp [evalTerm, uNe (by omega : 7 ≠ 8)]
          · change ((s, Sum.inl (m + 1)) : Dom) = _; dsimp [evalTerm]
            simp only [show (1 : ℕ) = 2 ↔ False from by decide, ↓reduceDIte,
              uNe (by omega : 0 ≠ 1), update_self]
            rw [← hfS m]; congr 1; funext j; fin_cases j; simp [evalTerm]
        · rw [Nat.mul_succ, ← hfA (n * m) n, ← ih]
          congr 1; funext i; fin_cases i
          · dsimp [evalTerm]
            simp only [show (2 : ℕ) = 1 ↔ False from by decide, ↓reduceDIte, update_self]
            congr 1; funext j; fin_cases j <;> simp [evalTerm, uNe (by omega : 7 ≠ 8)]
          · simp [evalTerm, uNe (by omega : 7 ≠ 8)]
    have hfZ : ∀ n, fZ ![(s, .inl n)] = (s, .inl (patch x s n)) := fun n => by
      have h1 := haxZ (s, .inl n) ((sat_inC x _ _ _ s (by simp [evalTerm, ho])).mpr ⟨n,
        by simp [evalTerm]⟩)
      rw [sat_isE x _ _ _
        (fun vO' h => by dsimp only [evalTerm]; exact h 7 (by omega) (by omega) (by omega))
        (fun vO' h =>
          evalTerm_funVar1_congr _ _ _ _ _ _ (h 7 (by omega) (by omega) (by omega)))] at h1
      dsimp only [evalTerm] at h1; simp only [↓reduceDIte, update_self] at h1
      rcases h1 with ⟨hs, m, hm1, hm2⟩; rcases Sum.inl.inj hm1 with rfl; apply Prod.ext
      · exact (congrArg (fun v =>
        (fZ v).1) (by funext i; fin_cases i; simp [evalTerm])).trans hs.symm
      · exact (congrArg (fun v => (fZ v).2) (by funext i; fin_cases i; simp [evalTerm])).trans hm2
    rw [hbindN ψ.maxNat s _ _ _ _ hvO0,
      hbindR (max ψ.maxReal 1) s _ _ _ _ (by simp [hvO0]) (le_max_right _ _)] at hbody
    rcases hbody with ⟨vF', hkeep, h10, hrest, hsat'⟩; refine ⟨patch x s, E0_patch x s, ?_⟩
    refine (htrF ψ s _ _ vF' (fun _ => 0) (fun j => if j = 0 then patch x s else fun _ => 0)
      (by simp [hvO0])
      (fun n => by rw [hkeep 1 0 (by omega)]; simp [hfS])
      (fun n m => by rw [hkeep 2 0 (by omega)]; simp [hfA])
      (fun n m => by rw [hkeep 2 1 (by omega)]; simp [hfM])
      (fun i hi => by simp [hi])
      (fun j hj n => ?_)).mp hsat'
    by_cases hj0 : j = 0
    · subst hj0; simp [h10, hfZ]
    · simp [hj0, hrest j (by omega) (lt_of_lt_of_le hj (le_max_left _ _)) n]
  · rintro ⟨z, hxz, hsat⟩; rcases (E0_iff_exists_patch x z).mp hxz with ⟨s, rfl⟩
    let fS : (Fin 1 → Dom) → Dom := fun v =>
      match (v 0).2 with | .inl n => (s, .inl (n + 1)) | .inr _ => (s, .inl 0)
    let fA : (Fin 2 → Dom) → Dom := fun v =>
      match (v 0).2, (v 1).2 with | .inl n, .inl m => (s, .inl (n + m)) | _, _ => (s, .inl 0)
    let fM : (Fin 2 → Dom) → Dom := fun v =>
      match (v 0).2, (v 1).2 with | .inl n, .inl m => (s, .inl (n * m)) | _, _ => (s, .inl 0)
    let fZ : (Fin 1 → Dom) → Dom := fun v =>
      match (v 0).2 with | .inl n => (s, .inl (patch x s n)) | .inr _ => (s, .inl 0)
    refine ⟨(s, .inl 0), ?_, fS, fA, fM, fZ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sat_isZ]; simp [evalTerm]
    · intro a ha; rw [sat_inC x _ _ _ s (by simp [evalTerm])] at ha
      rcases ha with ⟨n, hn⟩; simp only [evalTerm, update_self] at hn; subst hn
      rw [sat_isS x _ _ _
        (fun vO' h => by dsimp only [evalTerm]; exact h 7 (by omega) (by omega))
        (fun vO' h => evalTerm_funVar1_congr _ _ _ _ _ _ (h 7 (by omega) (by omega)))]
      simp [evalTerm, fS]
    · intro a ha; rw [sat_inC x _ _ _ s (by simp [evalTerm])] at ha
      rcases ha with ⟨n, hn⟩; simp only [evalTerm, update_self] at hn; subst hn
      refine ⟨by simp [evalTerm, fA], fun b hb => ?_⟩
      rw [sat_inC x _ _ _ s (by simp [evalTerm])] at hb
      rcases hb with ⟨m, hm⟩; simp only [evalTerm, update_self] at hm; subst hm
      simp [evalTerm, fA, fS, Nat.add_assoc]
    · intro a ha; rw [sat_inC x _ _ _ s (by simp [evalTerm])] at ha
      rcases ha with ⟨n, hn⟩; simp only [evalTerm, update_self] at hn; subst hn
      refine ⟨by simp [evalTerm, fM], fun b hb => ?_⟩
      rw [sat_inC x _ _ _ s (by simp [evalTerm])] at hb
      rcases hb with ⟨m, hm⟩; simp only [evalTerm, update_self] at hm; subst hm
      simp [evalTerm, fM, fA, fS, Nat.mul_succ]
    · intro a ha; rw [sat_inC x _ _ _ s (by simp [evalTerm])] at ha
      rcases ha with ⟨n, hn⟩; simp only [evalTerm, update_self] at hn; subst hn
      rw [sat_isE x _ _ _
        (fun vO' h => by dsimp only [evalTerm]; exact h 7 (by omega) (by omega) (by omega))
        (fun vO' h => evalTerm_funVar1_congr _ _ _ _ _ _ (h 7 (by omega) (by omega) (by omega)))]
      simp [evalTerm, fZ]
    · rw [hbindN ψ.maxNat s _ _ _ _ (by simp),
          hbindR (max ψ.maxReal 1) s _ _ _ _ (by simp) (le_max_right _ _)]
      let vFbase : (r : ℕ) → ℕ → (Fin r → Dom) → Dom :=
        fun r' => if h4 : r' = 1 then h4 ▸ update (update (fun _ _ => ([], .inl 0)) 0 fS) 1 fZ
          else if h3 : r' = 2 then h3 ▸ update (update (fun _ _ => ([], .inl 0)) 0 fA) 1 fM
          else fun _ _ => ([], .inl 0)
      let vF' : (r : ℕ) → ℕ → (Fin r → Dom) → Dom := fun r' =>
        if h : r' = 1 then
          h ▸ fun k' => if 10 ≤ k' ∧ k' < max ψ.maxReal 1 + 10 then
            (if k' = 10 then fZ else fun _ => (s, .inl 0))
          else vFbase 1 k'
        else vFbase r'
      refine ⟨vF', fun r' k' h => ?_, fun n => ?_, fun j hj1 hj2 n => ?_, ?_⟩
      · by_cases hr1 : r' = 1
        · subst hr1
          have hnot : ¬ (10 ≤ k' ∧
            k' < max ψ.maxReal 1 + 10) := by rcases h with h | h | h <;> omega
          simp [vF', hnot, vFbase]
        · by_cases hr2 : r' = 2
          · subst hr2; simp [vF', vFbase]
          · simp [vF', vFbase, hr1, hr2]
      · simp [vF', fZ]
      · simp [vF', show 10 ≤ j + 10 by omega, show j + 10 < max ψ.maxReal 1 + 10 by omega,
              show j ≠ 0 by omega]
      · refine (htrF ψ s _ _ vF' (fun _ => 0) (fun j => if j = 0 then patch x s else fun _ => 0)
          (by simp) (fun n => by simp [vF', vFbase, fS])
          (fun n m => by simp [vF', vFbase, fA]) (fun n m => by simp [vF', vFbase, fM])
          (fun i hi => by simp [hi]) (fun j hj n => ?_)).mpr hsat
        by_cases hj0 : j = 0
        · subst hj0; simp [vF', fZ]
        · simp [vF', hj0, show j + 10 < max ψ.maxReal 1 + 10 by omega]

/-! ### Section 6: Comeager `E`-Class `G*` and the Final Contradiction -/
def DenseOpenSeq (u : Baire) : Prop :=
  ∀ n s : ℕ, ∃ m : ℕ, u (cPair n m) ≠ 0 ∧ decL s <+: decL m
def InOpenSeq (u : Baire) (n : ℕ) (x : Baire) : Prop :=
  ∃ m : ℕ, u (cPair n m) ≠ 0 ∧ x ∈ cone (decL m)
lemma comeager_iff_exists_denseOpenSeq (A : Set Baire) :
    Comeager A ↔ ∃ u : Baire, DenseOpenSeq u ∧ ∀ x : Baire, (∀ n, InOpenSeq u n x) → x ∈ A := by
  constructor
  · rintro ⟨V, hV, hsub⟩
    let u : Baire := fun z =>
      if cone (decL (cUnp z).2) ⊆ V (cUnp z).1 then 1 else 0
    refine ⟨u, fun n s => ?_, fun x hx => ?_⟩
    · rcases (dense_iff_forall_cone.mp (hV n).2) (decL s) with ⟨x, hxV, hxs⟩
      rcases exists_cone_subset_of_isOpen (hV n).1 hxV with ⟨L, hL⟩
      let L' := max L (decL s).length; let m := encL (takeP x L'); refine ⟨m, ?_, ?_⟩
      · simp only [u, cUnp_cP, m, decL_encL]
        have hsub' : cone (takeP x L') ⊆ V n :=
          (cone_subset_of_prefix (by
            refine ⟨(takeP x L').drop L, ?_⟩; apply ext_getElem; · simp [L']
            · intro i hi1 hi2
              by_cases hi : i < L
              · have hi' : i < (takeP x L).length := by rw [takePrefix_length]; exact hi
                rw [getElem_append_left hi', takePrefix_getElem, takePrefix_getElem]
              · have hge : (takeP x L).length ≤ i := by rw [takePrefix_length]; omega
                rw [getElem_append_right hge, List.getElem_drop]
                congr 1; rw [takePrefix_length]; omega)).trans hL
        simp [hsub']
      · rw [decL_encL]; refine ⟨(takeP x L').drop (decL s).length, ?_⟩
        apply ext_getElem; · simp [L']
        · intro i hi1 hi2
          by_cases hi : i < (decL s).length
          · rw [getElem_append_left hi, takePrefix_getElem]; exact (hxs i hi).symm
          · rw [getElem_append_right (Nat.le_of_not_lt hi), List.getElem_drop]
            congr 1; omega
    · apply hsub; rw [mem_iInter]; intro n; rcases hx n with ⟨m, hm, hxm⟩
      simp only [u, cUnp_cP] at hm
      by_cases h : cone (decL m) ⊆ V n
      · exact h hxm
      · simp [h] at hm
  · rintro ⟨u, hD, hsub⟩
    let V : ℕ → Set Baire := fun n => ⋃ (m : ℕ) (_ : u (cPair n m) ≠ 0), cone (decL m)
    refine ⟨V, fun n => ⟨isOpen_iUnion fun m => isOpen_iUnion fun _ => isOpen_cone _, ?_⟩, ?_⟩
    · rw [dense_iff_forall_cone]; intro s
      rcases hD n (encL s) with ⟨m, hm, hpref⟩; rw [decL_encL] at hpref
      rcases cone_nonempty (decL m) with ⟨x, hx⟩
      exact ⟨x, Set.mem_iUnion₂.mpr ⟨m, hm, hx⟩, cone_subset_of_prefix hpref hx⟩
    · intro x hx; apply hsub
      intro n; rcases Set.mem_iUnion₂.mp (mem_iInter.mp hx n) with ⟨m, hm, hxm⟩
      exact ⟨m, hm, hxm⟩
lemma ldelta1_denseOpenSeq (ju : ℕ) : LDelta1 (fun _ r => DenseOpenSeq (r ju)) := by
  have hpref : LDelta1 (fun v _ => decL (v 1) <+: decL (v 2)) := by
    have hlen : LDelta1 (fun v _ => (decL (v 1)).length ≤ (decL (v 2)).length) := by
      have h := LDelta1.exNat 3 (LDelta1.exNat 4 ((ldelta1_listLen 1 3).and
        ((ldelta1_listLen 2 4).and (ldelta1_le_nat 3 4))))
      refine h.iff_ext fun v _ => ?_; simp [uNe (by omega : 1 ≠ 3), uNe (by omega : 3 ≠ 4)]
    have helem : LDelta1 (fun v _ => ∀ i < (decL (v 1)).length,
        ∃ a, (∃ h : i < (decL (v 1)).length, (decL (v 1))[i] = a) ∧
             (∃ h : i < (decL (v 2)).length, (decL (v 2))[i] = a)) := by
      have h1 := LDelta1.exNat 5 ((ldelta1_listGet 1 4 5).and (ldelta1_listGet 2 4 5))
      have h2 := LDelta1.allNat 4 ((ldelta1_lt_nat 4 3).imp h1)
      have h3 := LDelta1.exNat 3 ((ldelta1_listLen 1 3).and h2); refine h3.iff_ext fun v _ => ?_
      simp [uNe (by omega : 1 ≠ 3), uNe (by omega : 4 ≠ 5)]
    refine (hlen.and helem).iff_ext fun v _ => ?_; constructor
    · rintro ⟨hl, he⟩; refine ⟨(decL (v 2)).drop (decL (v 1)).length, ?_⟩
      apply ext_getElem; · simp; omega
      · intro i hi1 hi2
        by_cases hi : i < (decL (v 1)).length
        · rw [getElem_append_left hi]; rcases he i hi with ⟨a, ⟨_, h1⟩, ⟨_, h2⟩⟩
          exact h1.trans h2.symm
        · rw [getElem_append_right (Nat.le_of_not_lt hi), List.getElem_drop]
          congr 1; omega
    · rintro ⟨t, ht⟩
      have hl : (decL (v 1)).length ≤ (decL (v 2)).length := by rw [← ht, length_append]; omega
      refine ⟨hl, fun i hi => ⟨(decL (v 1))[i], ⟨hi, rfl⟩, ⟨lt_of_lt_of_le hi hl, ?_⟩⟩⟩
      simp [← ht, getElem_append_left hi]
  have hnz : LDelta1 (fun v r => r ju (cPair (v 0) (v 2)) ≠ 0) :=
    LDelta1.of_arith ⟨.exNat 3 (.and (cPF (.nvar 0) (.nvar 2) (.nvar 3))
      (.not (.eq (.app ju (.nvar 3)) (.const 0)))),
      by simp [IsSigmaForm, LForm.isArith, ar_cPF],
      fun v r => by
        simp only [LSat, lsat_cPF, LEval, uNe (by omega : 0 ≠ 3),
          uNe (by omega : 2 ≠ 3), update_self]
        exact ⟨fun h => ⟨cPair (v 0) (v 2), rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩⟩
  refine (LDelta1.allNat 0 (LDelta1.allNat 1 (LDelta1.exNat 2 (hnz.and hpref)))).iff_ext fun v r =>
    ?_
  simp [DenseOpenSeq, uNe (by omega : 1 ≠ 2)]
lemma ldelta1_inOpenSeq (ju jx : ℕ) : LDelta1 (fun _ r => ∀ n, InOpenSeq (r ju) n (r jx)) := by
  have hcone : LDelta1 (fun v r => r jx ∈ cone (decL (v 1))) := by
    have heq : LDelta1 (fun v r => r jx (v 3) = v 4) :=
      LDelta1.of_arith ⟨.eq (.app jx (.nvar 3)) (.nvar 4), trivial, fun _ _ => Iff.rfl⟩
    have h1 := LDelta1.exNat 4 ((ldelta1_listGet 1 3 4).and heq)
    have h2 := LDelta1.allNat 3 ((ldelta1_lt_nat 3 2).imp h1)
    have h3 := LDelta1.exNat 2 ((ldelta1_listLen 1 2).and h2); refine h3.iff_ext fun v r => ?_
    simp only [cone, mem_ofPred_eq, uNe (by omega : 1 ≠ 2),
      uNe (by omega : 1 ≠ 3), uNe (by omega : 1 ≠ 4),
      uNe (by omega : 2 ≠ 3), uNe (by omega : 3 ≠ 4), update_self]
    constructor
    · rintro ⟨_, rfl, hall⟩ i hi; rcases hall i hi with ⟨a, ⟨_, h1⟩, h2⟩; exact h2.trans h1.symm
    · intro hc
      exact ⟨(decL (v 1)).length, rfl, fun i hi => ⟨(decL (v 1))[i], ⟨hi, rfl⟩, hc i hi⟩⟩
  have hnz : LDelta1 (fun v r => r ju (cPair (v 0) (v 1)) ≠ 0) :=
    LDelta1.of_arith ⟨.exNat 2 (.and (cPF (.nvar 0) (.nvar 1) (.nvar 2))
      (.not (.eq (.app ju (.nvar 2)) (.const 0)))),
      by simp [IsSigmaForm, LForm.isArith, ar_cPF],
      fun v r => by
        simp only [LSat, lsat_cPF, LEval, uNe (by omega : 0 ≠ 2),
          uNe (by omega : 1 ≠ 2), update_self]
        exact ⟨fun h => ⟨cPair (v 0) (v 1), rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩⟩
  refine (LDelta1.allNat 0 (LDelta1.exNat 1 (hnz.and hcone))).iff_ext fun v r => ?_
  simp [InOpenSeq]
lemma pd_not_hasCountableScaffold (hPD : ProjectiveDeterminacy) : ¬ HasCountableScaffold := by
  intro hScaf; let E (x y : Baire) : Prop := SOLEquiv (A_graph x) (A_graph y)
  rcases hasCountableScaffold_E_lsigma hScaf with ⟨k, hk1, hE_cx⟩
  have h01 : ∀ φ : SOLFormula binSig, IsSentence φ →
      Meager {x : Baire | Models (A_graph x) φ} ∨ Comeager {x : Baire | Models (A_graph x) φ} := by
    intro φ hφ; refine e0_zero_one_law (fun x y hxy => e0_solEquiv hxy φ hφ) ?_
    exact pd_hasBaireProperty hPD (models_A_graph_isProjective hφ)
  let Gstar : Set Baire :=
    {y : Baire | ∀ φ : SOLFormula binSig, IsSentence φ →
      (Models (A_graph y) φ ↔ Comeager {x : Baire | Models (A_graph x) φ})}
  have hGstar_comeager : Comeager Gstar := by
    have heq : Gstar = ⋂ φ : {φ : SOLFormula binSig // IsSentence φ},
        if Comeager {x : Baire | Models (A_graph x) φ.1} then
          {x : Baire | Models (A_graph x) φ.1}
        else ({x : Baire | Models (A_graph x) φ.1})ᶜ := by
      ext y; simp only [Gstar, mem_ofPred_eq, mem_iInter, Subtype.forall]
      refine forall_congr' fun φ => imp_congr Iff.rfl ?_
      by_cases hC : Comeager {x : Baire | Models (A_graph x) φ} <;> simp [hC]
    rw [heq]; refine comeager_iInter_countable fun φ => ?_
    by_cases hC : Comeager {x : Baire | Models (A_graph x) φ.1}
    · simp [hC]
    · simp only [hC, ↓reduceIte]; exact (h01 φ.1 φ.2).resolve_right hC
  have hGstar_ne : ∃ y, y ∈ Gstar := hGstar_comeager.nonempty
  have hGstar_iff : ∀ y : Baire, y ∈ Gstar ↔ Comeager {x : Baire | E x y} := by
    intro y; constructor
    · intro hy
      have heq : {x : Baire | E x y} = ⋂ φ : {φ : SOLFormula binSig // IsSentence φ},
          if Models (A_graph y) φ.1 then {x : Baire | Models (A_graph x) φ.1}
          else ({x : Baire | Models (A_graph x) φ.1})ᶜ := by
        ext x; simp only [E, SOLEquiv, mem_ofPred_eq, mem_iInter, Subtype.forall]
        refine forall_congr' fun φ => imp_congr Iff.rfl ?_
        by_cases hM : Models (A_graph y) φ <;> simp [hM]
      rw [heq]; refine comeager_iInter_countable fun φ => ?_
      by_cases hM : Models (A_graph y) φ.1
      · simp only [hM, ↓reduceIte]; exact (hy φ.1 φ.2).mp hM
      · simp only [hM, ↓reduceIte]
        exact (h01 φ.1 φ.2).resolve_right fun hC => hM ((hy φ.1 φ.2).mpr hC)
    · intro hCy φ hφ; constructor
      · intro hMy; exact hCy.mono fun x hx => (hx φ hφ).mpr hMy
      · intro hCφ
        by_contra hny
        have hMφ : Meager {x : Baire | Models (A_graph x) φ} :=
          hCy.mono fun x hx hMx => hny ((hx φ hφ).mp hMx)
        exact not_comeager_and_meager hCφ hMφ
  have hGstar_cx : USigma (2 * k + 2) (fun y => y ∈ Gstar) := by
    have hE10 : LSigma k (fun _ r => E (r 1) (r 0)) :=
      (((hE_cx.comp_update_real 0 3).comp_update_real 1 0).comp_update_real 3 1).iff_ext
        fun _ _ => by simp [E]
    have hIn : LPi k (fun _ r => ∀ n, InOpenSeq (r 2) n (r 1)) := (ldelta1_inOpenSeq 2 1).to_pi hk1
    have hImp : LSigma k (fun _ r => (∀ n, InOpenSeq (r 2) n (r 1)) → E (r 1) (r 0)) :=
      LSigma.imp hIn hE10
    have hAll : LPi (k + 1) (fun _ r => ∀ x, (∀ n, InOpenSeq (r 2) n x) → E x (r 0)) := by
      refine (LPi.allReal 1 hImp).iff_ext fun v r => ?_; simp [uNe (by omega : 0 ≠ 1)]
    have hD : LPi (k + 1) (fun _ r => DenseOpenSeq (r 2)) :=
      (ldelta1_denseOpenSeq 2).to_pi (by omega)
    have hEx : USigma (k + 2) (fun y => y ∈ Gstar) := by
      refine (LSigma.exReal 2 (hD.and hAll)).iff_ext fun v r => ?_; dsimp only []
      rw [hGstar_iff (r 0), comeager_iff_exists_denseOpenSeq]; simp
    exact hEx.mono (by omega : k + 2 ≤ 2 * k + 2)
  rcases projective_basis hPD hGstar_cx hGstar_ne with ⟨y₀, ψ, hy₀, hψ⟩
  rcases exists_sol_sentence_of_lform ψ with ⟨φ₀, hφ₀_sent, hφ₀⟩
  have hMod_iff : ∀ x : Baire, Models (A_graph x) φ₀ ↔ E0 x y₀ := by
    intro x; rw [hφ₀ x]; constructor
    · rintro ⟨z, hxz, hz⟩
      have hzy : z = y₀ := by
        have := (hψ (fun _ => 0) (fun j => if j = 0 then z else fun _ => 0)).mp hz
        simpa using this
      rwa [← hzy]
    · intro hxy
      exact ⟨y₀, hxy, (hψ (fun _ => 0) (fun j => if j = 0 then y₀ else fun _ => 0)).mpr (by simp)⟩
  have hMy₀ : Models (A_graph y₀) φ₀ := (hMod_iff y₀).mpr (E0_refl y₀)
  have hComeager : Comeager {x : Baire | E0 x y₀} := by
    have h := (hy₀ φ₀ hφ₀_sent).mp hMy₀
    have heq : {x : Baire | Models (A_graph x) φ₀} = {x : Baire | E0 x y₀} := by
      ext x; exact hMod_iff x
    rwa [heq] at h
  exact not_comeager_and_meager hComeager (meager_of_countable (countable_E0_class y₀))

end OMA.P_mo_417051

theorem OMA.solution : type_of% @OMA.S_mo_417051.main :=
  OMA.P_mo_417051.pd_not_hasCountableScaffold
