import OMAStatements.S_mo_334883_c2
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
MO 334883, corrected edition. The placement count, profile identity, restriction,
and existence of a least admissible mark count are adapted from the first
edition's proof in lefttosolve2/open-math-agents (Apache-2.0).
Source question by Turbo, https://mathoverflow.net/questions/334883.
For related unrestricted linear forms see M. B. Nathanson, J. Number Theory
239 (2022), 207–227. The adjacent-index restriction matters here.
-/
namespace OMA.P_mo_334883_c2

open OMA.S_mo_334883_c2

def consE (t m : ℕ) : Placement (t + 1) m ≃
    Σ f : Placement t m, {c : Fin m // c ≠ f.1 0} where
  toFun g := ⟨⟨Fin.tail g.1, fun i j h => g.2 i.succ j.succ (by simp [h])⟩,
    ⟨g.1 0, fun h => g.2 0 1 (by simp) (by simpa [Fin.tail] using h)⟩⟩
  invFun p := ⟨Fin.cons p.2.1 p.1.1, by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      have hj : j = 1 := Fin.ext (by simp [h])
      subst hj
      simpa using p.2.2
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        simp only [Fin.cons_succ]
        exact p.1.2 i j (by simpa using h)⟩
  left_inv g := by
    apply Subtype.ext
    simp
  right_inv p := by
    rcases p with ⟨⟨f, hf⟩, ⟨c, hc⟩⟩
    rfl

theorem card_ne (m : ℕ) (x : Fin m) : Fintype.card {c : Fin m // c ≠ x} = m - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

theorem card_pl (t m : ℕ) : Nat.card (Placement t m) = placementCount t m := by
  induction t with
  | zero =>
    have e : Placement 0 m ≃ (Fin 1 → Fin m) :=
      Equiv.subtypeUnivEquiv (fun f i j h => by omega)
    rw [Nat.card_congr e, Nat.card_fun]
    simp [placementCount]
  | succ t ih =>
    rw [Nat.card_congr (consE t m), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [card_ne, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ih, placementCount, placementCount, pow_succ]
    ring

theorem ws_eq {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) (f : Placement t m) :
    weightedSum ℓ a f = ∑ j, profile ℓ f j * a j := by
  simp only [weightedSum, profile, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

def emb {t m q : ℕ} (h : m ≤ q) (f : Placement t m) : Placement t q :=
  ⟨fun i => Fin.castLE h (f.1 i), fun i j hij e => f.2 i j hij (Fin.castLE_injective h e)⟩

theorem restrict {t m q : ℕ} (ℓ : ℕ) (h : m ≤ q) (a : Fin q → ℤ)
    (ha : IsRuler (t := t) ℓ a) : IsRuler (t := t) ℓ (a ∘ Fin.castLE h) := by
  constructor
  · intro x y hxy
    apply ha.1
    exact hxy
  intro f g hfg
  have : emb h f = emb h g := ha.2 hfg
  apply Subtype.ext
  funext i
  exact Fin.castLE_injective h (congr_fun (congrArg Subtype.val this) i)

theorem prof_inj {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) (ha : IsRuler (t := t) ℓ a) :
    Function.Injective (profile (t := t) (m := m) ℓ) := by
  intro f g h
  apply ha.2
  rw [ws_eq, ws_eq, h]

theorem exists_m (t d : ℕ) : ∃ m, 0 < m ∧ d ≤ placementCount t m := by
  refine ⟨d + 2, by omega, ?_⟩
  unfold placementCount
  have : 1 ≤ (d + 2 - 1) ^ t := Nat.one_le_pow _ _ (by omega)
  nlinarith

variable {t m ℓ s : ℕ}

theorem sort_box (a : Fin m → Fin (s + 1))
    (ha : Function.Injective (weightedSum (t := t) ℓ (fun i => (a i).val))) :
    HasRulerInSpan t ℓ m s := by
  let σ := Tuple.sort a
  refine ⟨a ∘ σ, ?_, ?_⟩
  · intro i j h
    exact Int.ofNat_le.mpr (Tuple.monotone_sort a h)
  · let move : Placement t m → Placement t m := fun f =>
      ⟨σ ∘ f.val, fun i j h e => f.property i j h (σ.injective e)⟩
    intro f g h
    have he : move f = move g := ha h
    apply Subtype.ext
    funext i
    exact σ.injective (congr_fun (congrArg Subtype.val he) i)

open MvPolynomial

theorem box_sum (P : MvPolynomial (Fin m) ℤ) (r : ℕ) :
    moment P r = ∑ a : Fin m → Fin (r + 1), eval (fun i => ((a i).val : ℤ)) P := by
  simp only [moment, eval_eq']
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.prod_sum (κ := fun _ : Fin m => Fin (r + 1))
    (fun i x => (x.val : ℤ) ^ e i), Finset.mul_sum]

theorem form_eval (a : Fin m → ℤ) (f : Placement t m) :
    eval a (form ℓ f) = weightedSum ℓ a f := by
  simp [form, ws_eq]

theorem discr_test (a : Fin m → ℤ) :
    eval a (discriminant t ℓ m) ≠ 0 ↔
      Function.Injective (weightedSum (t := t) ℓ a) := by
  simp only [discriminant, map_pow, map_prod, apply_ite (eval a), map_one,
    map_sub, form_eval, ne_eq, sq_eq_zero_iff]
  simp only [← ne_eq, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]
  constructor
  · intro h f g he
    by_contra hne
    simpa [hne, he] using h f g
  · intro h f g
    split
    · exact one_ne_zero
    · rename_i hn
      exact sub_ne_zero.mpr (fun e => hn (h e))

theorem moment_test :
    moment (discriminant t ℓ m) s ≠ 0 ↔ HasRulerInSpan t ℓ m s := by
  rw [box_sum]
  have pos : ∀ a : Fin m → Fin (s + 1), 0 ≤
      eval (fun i => ((a i).val : ℤ)) (discriminant t ℓ m) := by
    intro a
    rw [discriminant, map_pow]
    exact sq_nonneg _
  constructor
  · intro h
    by_contra no
    apply h
    apply Finset.sum_eq_zero
    intro a _
    by_contra he
    exact no (sort_box a ((discr_test _).mp he))
  · rintro ⟨a, _, ha⟩ h
    exact (discr_test _).mpr ha
      ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ => pos a)).mp h a (Finset.mem_univ _))

/-- Partial assignments need distinguish only those pairs whose remaining
coefficients already agree. -/
def Good (t ℓ : ℕ) (S : Finset (Fin m)) (a : Fin m → ℤ) : Prop :=
  ∀ f g : Placement t m, (∀ j, j ∉ S → profile ℓ f j = profile ℓ g j) →
    weightedSum ℓ a f = weightedSum ℓ a g → f = g

theorem change_coord (f : Placement t m) (a : Fin m → ℤ) (j : Fin m) (x : ℤ) :
    weightedSum ℓ (Function.update a j x) f =
      weightedSum ℓ a f + profile ℓ f j * (x - a j) := by
  rw [ws_eq, ws_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun k => profile ℓ f k * a k) (Finset.mem_univ j)]
  have he : ∑ k ∈ Finset.univ.erase j, profile ℓ f k * Function.update a j x k =
      ∑ k ∈ Finset.univ.erase j, profile ℓ f k * a k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [he, Function.update_self]
  ring

theorem bad_pair {S : Finset (Fin m)} {a : Fin m → ℤ}
    (ha : Good t ℓ S a) (j : Fin m) (x : ℤ)
    (hb : ¬ Good t ℓ (insert j S) (Function.update a j x)) :
    ∃ (i : Fin (t+1)) (f g : Placement t m), f.val i = j ∧
      profile ℓ f j ≠ profile ℓ g j ∧
      weightedSum ℓ (Function.update a j x) f = weightedSum ℓ (Function.update a j x) g := by
  unfold Good at hb
  push Not at hb
  obtain ⟨f,g,hout,he,hne⟩ := hb
  have hd : profile ℓ f j ≠ profile ℓ g j := by
    intro eq
    apply hne
    apply ha f g
    · intro k hk
      by_cases h : k = j
      · exact h ▸ eq
      · exact hout k (by simp [h,hk])
    · rw [change_coord, change_coord, eq] at he
      exact add_right_cancel he
  by_cases h : ∃ i, f.val i = j
  · obtain ⟨i, hi⟩ := h
    exact ⟨i,f,g,hi,hd,he⟩
  · push Not at h
    by_cases hg : ∃ i, g.val i = j
    · obtain ⟨i, hi⟩ := hg
      exact ⟨i,g,f,hi,hd.symm,he.symm⟩
    · push Not at hg
      exact (hd (by simp [profile,h,hg])).elim

/-- A bad replacement is determined by one occurrence of j, the remaining
t indices of that placement, and the entire second placement. -/
theorem small_coord {S : Finset (Fin m)} {a : Fin m → ℤ}
    (ha : Good t ℓ S a) (j : Fin m) :
    ∃ x : Fin (cutoff t m + 1), Good t ℓ (insert j S) (Function.update a j (x.val : ℤ)) := by
  classical
  by_contra! hb
  choose i f g hit diff he using fun x => bad_pair ha j _ (hb x)
  let code : Fin (cutoff t m + 1) → (Fin (t+1) × (Fin t → Fin m)) × Placement t m :=
    fun x => ((i x, (f x).val ∘ (i x).succAbove), g x)
  have hin : Function.Injective code := by
    intro x y h
    obtain ⟨⟨hi,hr⟩,hg⟩ := (show (i x = i y ∧ (f x).val ∘ (i x).succAbove =
      (f y).val ∘ (i y).succAbove) ∧ g x = g y by simpa only [code, Prod.mk.injEq] using h)
    have hf : f x = f y := by
      apply Subtype.ext
      funext k
      by_cases hk : k = i x
      · rw [hk, hit x, hi, hit y]
      · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hk
        rw [← hi] at hr
        exact congr_fun hr u
    have ex := he x
    have ey := he y
    rw [← hf, ← hg] at ey
    rw [change_coord, change_coord] at ex ey
    have hz : (profile ℓ (f x) j - profile ℓ (g x) j) * ((x.val : ℤ) - y.val) = 0 := by
      linear_combination ex - ey
    have hxy := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (diff x)))
    exact Fin.ext (by exact_mod_cast hxy)
  have h := Fintype.card_le_of_injective code hin
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card, card_pl] at h
  exact Nat.not_succ_le_self _ h

theorem small_box (hp : Function.Injective (profile (t := t) (m := m) ℓ)) :
    HasRulerInSpan t ℓ m (cutoff t m) := by
  have aux : ∀ S : Finset (Fin m), ∃ a : Fin m → Fin (cutoff t m + 1),
      Good t ℓ S (fun k => (a k).val) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, fun f g h _ => hp (funext fun k => h k (by simp))⟩
    | @insert j S _ ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨x,hx⟩ := small_coord ha j
      refine ⟨Function.update a j x, ?_⟩
      convert hx using 1
      funext k
      by_cases h : k = j <;> simp [h]
  obtain ⟨a,ha⟩ := aux Finset.univ
  exact sort_box a (fun {f g} h => ha f g (by simp) h)

theorem enlarge {r : ℕ} (h : HasRulerInSpan t ℓ m s) (hr : s ≤ r) :
    HasRulerInSpan t ℓ m r := by
  obtain ⟨a,ha⟩ := h
  exact ⟨fun i => ⟨(a i).val, by omega⟩,ha⟩

theorem formula (hp : Function.Injective (profile (t := t) (m := m) ℓ)) :
    answer t ℓ m ≤ cutoff t m ∧ HasRulerInSpan t ℓ m (answer t ℓ m) ∧
      ∀ r, HasRulerInSpan t ℓ m r → answer t ℓ m ≤ r := by
  classical
  have hex : ∃ s, HasRulerInSpan t ℓ m s := ⟨_, small_box hp⟩
  have hb := Nat.find_min' hex (small_box hp)
  have eq : answer t ℓ m = Nat.find hex := by
    unfold answer
    rw [← Finset.sum_filter]
    have hset : (Finset.range (cutoff t m)).filter
        (fun r => moment (discriminant t ℓ m) r = 0) = Finset.range (Nat.find hex) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h
        by_contra! hr
        exact moment_test.mpr (enlarge (Nat.find_spec hex) hr) h.2
      · intro h
        exact ⟨lt_of_lt_of_le h hb, by
          by_contra hn
          exact h.not_ge (Nat.find_min' hex (moment_test.mp hn))⟩
    rw [hset]
    simp
  rw [eq]
  exact ⟨hb,Nat.find_spec hex,fun _ hr => Nat.find_min' hex hr⟩

/-! The three weights. A collision-free ruler has distinct directed
differences, even when there are only two marks. -/

def tri (i j k : Fin m) (h : i ≠ j) (h' : j ≠ k) : Placement 2 m :=
  ⟨![i,j,k], by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all⟩

theorem val3 (a : Fin m → ℤ) (f : Placement 2 m) :
    weightedSum ℓ a f = a (f.val 1) - a (f.val 0) + 2 ^ ℓ * a (f.val 2) := by
  simp [weightedSum, Fin.sum_univ_succ, weight]
  ring

theorem valTri (a : Fin m → ℤ) {i j k : Fin m} (h : i ≠ j) (h' : j ≠ k) :
    weightedSum ℓ a (tri i j k h h') = a j - a i + 2 ^ ℓ * a k := by
  rw [val3]
  rfl

theorem ext3 {f g : Placement 2 m} (h0 : f.val 0 = g.val 0)
    (h1 : f.val 1 = g.val 1) (h2 : f.val 2 = g.val 2) : f = g := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem unique3 {a : Fin m → ℤ} (ha : IsRuler (t := 2) ℓ a)
    {i j k u v w : Fin m} (h : i ≠ j) (h' : j ≠ k) (hu : u ≠ v) (hv : v ≠ w)
    (e : a j - a i + 2 ^ ℓ * a k = a v - a u + 2 ^ ℓ * a w) :
    i = u ∧ j = v ∧ k = w := by
  have he : tri i j k h h' = tri u v w hu hv := ha.2 (by rwa [valTri,valTri])
  have he' := congrArg Subtype.val he
  exact ⟨congr_fun he' 0, congr_fun he' 1, congr_fun he' 2⟩

theorem first_power (hm : 2 ≤ m) (a : Fin m → ℤ) :
    ¬ IsRuler (t := 2) 1 a := by
  intro ha
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have h : i ≠ j := by simp [i,j]
  exact h (unique3 ha h h.symm h.symm h (by ring)).1

theorem prof3 (f : Placement 2 m) (j : Fin m) :
    profile ℓ f j =
      (if f.val 0 = j then -1 else 0) + (if f.val 1 = j then 1 else 0) +
      (if f.val 2 = j then (2 : ℤ)^ℓ else 0) := by
  simp [profile,Fin.sum_univ_succ,weight,add_assoc]

theorem higher (hℓ : 2 ≤ ℓ) :
    Function.Injective (profile (t := 2) (m := m) ℓ) := by
  intro f g he
  have hq : (4 : ℤ) ≤ 2 ^ ℓ := by
    exact_mod_cast (show 4 ≤ (2 : ℕ) ^ ℓ from Nat.pow_le_pow_right (by decide : 0 < 2) hℓ)
  have h2 : f.val 2 = g.val 2 := by
    by_contra hn
    have e := congr_fun he (f.val 2)
    rw [prof3,prof3,if_pos rfl,if_neg (Ne.symm hn)] at e
    split_ifs at e <;> omega
  have hdiff (j : Fin m) :
      (if f.val 0 = j then (-1 : ℤ) else 0) + (if f.val 1 = j then 1 else 0) =
      (if g.val 0 = j then -1 else 0) + (if g.val 1 = j then 1 else 0) := by
    have e := congr_fun he j
    rw [prof3,prof3,h2] at e
    exact add_right_cancel e
  have h01 := f.property 0 1 (by decide)
  apply ext3 _ _ h2
  · have e := hdiff (f.val 0)
    rw [if_pos rfl, if_neg h01.symm] at e
    split_ifs at e <;> omega
  · have e := hdiff (f.val 1)
    rw [if_neg h01, if_pos rfl] at e
    split_ifs at e <;> omega

def Differences (a : Fin m → ℤ) : Prop :=
  ∀ i j u v, i ≠ j → u ≠ v → a j - a i = a v - a u → i = u ∧ j = v

theorem inj_marks {a : Fin m → ℤ} (h : Differences a) : Function.Injective a := by
  intro i j e
  by_contra hn
  exact hn (h i j j i hn (Ne.symm hn) (by rw [e])).1

theorem directed {a : Fin m → ℤ} (ha : IsRuler (t := 2) ℓ a) : Differences a := by
  intro i j u v hij huv e
  by_cases h : ∃ k, j ≠ k ∧ v ≠ k
  · obtain ⟨k,hj,hv⟩ := h
    have he := unique3 ha hij hj huv hv (congrArg (· + 2 ^ ℓ * a k) e)
    exact ⟨he.1, he.2.1⟩
  · push Not at h
    have hv := h i hij.symm
    have hj : j = u := Classical.byContradiction fun hn => huv (h u hn).symm
    rw [hv,hj] at e
    have he : a i = a u := by omega
    subst v
    subst j
    exact ⟨(unique3 ha hij hij.symm huv huv.symm (by rw [he])).1,
      (unique3 ha hij hij.symm huv huv.symm (by rw [he])).2.1⟩

theorem val2 (a : Fin m → ℤ) (f : Placement 1 m) :
    weightedSum 1 a f = a (f.val 1) - a (f.val 0) := by
  simp [weightedSum, Fin.sum_univ_succ, weight]
  ring

theorem ordinary (a : Fin m → ℤ) :
    Function.Injective (weightedSum (t := 1) 1 a) ↔ Differences a := by
  constructor
  · intro ha i j u v hij huv e
    let pair (x y : Fin m) (h : x ≠ y) : Placement 1 m :=
      ⟨![x,y], by intro b c hbc; fin_cases b <;> fin_cases c <;> simp_all⟩
    have he : pair i j hij = pair u v huv := ha (by rw [val2,val2]; exact e)
    exact ⟨congr_fun (congrArg Subtype.val he) 0, congr_fun (congrArg Subtype.val he) 1⟩
  · intro ha f g he
    rw [val2,val2] at he
    obtain ⟨h0,h1⟩ := ha _ _ _ _ (f.property 0 1 (by decide)) (g.property 0 1 (by decide)) he
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h0
    · exact h1

theorem separated (a : Fin m → Fin (s+1)) (hq : 2*s < 2^ℓ)
    (hd : Differences (fun i => (a i).val)) :
    Function.Injective (weightedSum (t := 2) ℓ (fun i => (a i).val)) := by
  let b := fun i => ((a i).val : ℤ)
  have bnd (i : Fin m) : 0 ≤ b i ∧ b i ≤ s := by unfold b; omega
  have hq' : 2*(s : ℤ) < 2^ℓ := by exact_mod_cast hq
  intro f g he
  rw [val3,val3] at he
  change b _ - b _ + _ * b _ = b _ - b _ + _ * b _ at he
  have h2 : f.val 2 = g.val 2 := by
    apply inj_marks (a := b) hd
    have p := bnd (f.val 0)
    have r := bnd (f.val 1)
    have u := bnd (g.val 0)
    have v := bnd (g.val 1)
    rcases lt_trichotomy (b (f.val 2)) (b (g.val 2)) with h|h|h
    · have hh := mul_le_mul_of_nonneg_left (show b (f.val 2) + 1 ≤ b (g.val 2) by omega)
        (by positivity : (0 : ℤ) ≤ 2^ℓ)
      linarith
    · exact h
    · have hh := mul_le_mul_of_nonneg_left (show b (g.val 2) + 1 ≤ b (f.val 2) by omega)
        (by positivity : (0 : ℤ) ≤ 2^ℓ)
      linarith
  rw [h2] at he
  have h := hd _ _ _ _ (f.property 0 1 (by decide)) (g.property 0 1 (by decide))
    (add_right_cancel he)
  exact ext3 h.1 h.2 h2

theorem count_box {α : Type} [Fintype α] (f : α → ℤ) (h : Function.Injective f)
    (n : ℕ) (hb : ∀ i, 0 ≤ f i ∧ f i ≤ n) : Fintype.card α ≤ n + 1 := by
  let g : α → Fin (n+1) := fun i => ⟨(f i).toNat, by have := hb i; omega⟩
  rw [← Fintype.card_fin (n+1)]
  apply Fintype.card_le_of_injective g
  intro i j he
  apply h
  have ee : (f i).toNat = (f j).toNat := congrArg Fin.val he
  have := hb i
  have := hb j
  omega

theorem bounds (hr : HasRulerInSpan 2 ℓ m s) :
    m * (m - 1) ≤ 2*s ∧ placementCount 2 m ≤ (2^ℓ+2)*s+1 := by
  obtain ⟨a,ha⟩ := hr
  let b := fun i => ((a i).val : ℤ)
  have hb (i : Fin m) : 0 ≤ b i ∧ b i ≤ s := by unfold b; omega
  have hd : Differences b := directed ha
  have hj := (ordinary b).mpr hd
  have hn (f : Placement 1 m) : weightedSum 1 b f ≠ 0 := by
    rw [val2]
    exact sub_ne_zero.mpr (fun h => f.property 0 1 (by decide) (inj_marks hd h.symm))
  constructor
  · let D : Option (Placement 1 m) → ℤ
      | none => 0
      | some f => weightedSum 1 b f
    have hi : Function.Injective (fun x => D x + (s : ℤ)) := by
      intro x y e
      have he := add_right_cancel e
      cases x <;> cases y
      · rfl
      · exact (hn _ he.symm).elim
      · exact (hn _ he).elim
      · exact congrArg some (hj he)
    have hh := count_box _ hi (2*s) (by
      rintro (_|f)
      · simp [D]; omega
      · change 0 ≤ weightedSum 1 b f + s ∧ weightedSum 1 b f + s ≤ _
        rw [val2]
        have := hb (f.val 0)
        have := hb (f.val 1)
        omega)
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, card_pl, placementCount,pow_one] at hh
    omega
  · rw [← card_pl, Nat.card_eq_fintype_card]
    apply count_box (fun f : Placement 2 m => weightedSum ℓ b f + s)
      (fun _ _ e => ha.2 (add_right_cancel e))
    intro f
    rw [val3]
    push_cast
    have := hb (f.val 0)
    have := hb (f.val 1)
    have h := hb (f.val 2)
    have := mul_nonneg (by positivity : (0 : ℤ) ≤ 2^ℓ) h.1
    have := mul_le_mul_of_nonneg_left h.2 (by positivity : (0 : ℤ) ≤ 2^ℓ)
    constructor <;> linarith

theorem transfer (hq : 2*s < 2^ℓ) :
    HasRulerInSpan 2 ℓ m s ↔ HasRulerInSpan 1 1 m s := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,ha.1,(ordinary _).mpr (directed ha)⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,ha.1,separated a hq ((ordinary _).mp ha.2)⟩

/-- A direct finite check of a witness. Sorting is harmless. -/
abbrev Valid (q : ℤ) (b : Fin m → ℤ) : Prop :=
  ∀ i j k : Fin m, i ≠ j → j ≠ k → ∀ u v w : Fin m, u ≠ v → v ≠ w →
    b j - b i + q * b k = b v - b u + q * b w → i = u ∧ j = v ∧ k = w

theorem witness (a : Fin m → Fin (s+1)) {q : ℤ} (hq : 2^ℓ = q)
    (h : Valid q (fun i => (a i).val)) : HasRulerInSpan 2 ℓ m s := by
  apply sort_box a
  intro f g he
  rw [val3, val3, hq] at he
  obtain ⟨h0,h1,h2⟩ := h _ _ _ (f.property 0 1 (by decide)) (f.property 1 2 (by decide))
    _ _ _ (g.property 0 1 (by decide)) (g.property 1 2 (by decide)) he
  exact ext3 h0 h1 h2

theorem witnessD (a : Fin m → Fin (s+1)) (hq : 2*s < 2^ℓ)
    (h : Differences (fun i => (a i).val)) : HasRulerInSpan 2 ℓ m s :=
  sort_box a (separated a hq h)

theorem normal (hr : HasRulerInSpan 2 ℓ m s) :
    ∃ a : Fin m → ℤ, StrictMono a ∧ (∀ i j, a j - a i ≤ s) ∧ Valid (2^ℓ) a := by
  obtain ⟨a,ha⟩ := hr
  let b := fun i => ((a i).val : ℤ)
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i j hij
    exact lt_of_le_of_ne (ha.1 hij.le) (fun e => hij.ne (inj_marks (directed ha) e))
  · intro i j
    unfold b
    omega
  · intro i j k h h' u v w hu hv
    exact unique3 ha h h' hu hv

set_option maxHeartbeats 4000000 in
theorem upper44 : HasRulerInSpan 2 2 4 16 := by
  apply witness ![0,2,11,16] (q := 4) (by decide)
  unfold Valid
  decide +kernel

/-- A list of candidate pairs is just a certificate. Both admissibility
and equality of their outputs on the given marks are checked. -/
abbrev Triple (m : ℕ) := Fin m × Fin m × Fin m

def hit (q : ℤ) (a : Fin m → ℤ) (p : Triple m × Triple m) : Bool :=
  let (i,j,k) := p.1
  let (u,v,w) := p.2
  decide (i ≠ j ∧ j ≠ k ∧ u ≠ v ∧ v ≠ w ∧ p.1 ≠ p.2 ∧
    a j - a i + q * a k = a v - a u + q * a w)

theorem no_hit {q : ℤ} {a : Fin m → ℤ} (ha : Valid q a)
    (ps : List (Triple m × Triple m)) : ¬ ps.any (hit q a) = true := by
  rw [List.any_eq_true]
  rintro ⟨⟨⟨i,j,k⟩,⟨u,v,w⟩⟩,_,h⟩
  simp only [hit, decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3,h4,n,e⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := ha i j k h1 h2 u v w h3 h4 e
  exact n rfl

theorem shift {q : ℤ} {a : Fin m → ℤ} (ha : Valid q a) (c : ℤ) :
    Valid q (fun i => a i - c) := by
  intro i j k h1 h2 u v w h3 h4 he
  apply ha i j k h1 h2 u v w h3 h4
  linear_combination he

theorem lower4 {L : ℕ} (ps : List (Triple 4 × Triple 4))
    (h : ∀ x y z : Fin L, 0 < x.val → x < y → y < z →
      ps.any (hit (2^ℓ) ![0,(x.val : ℤ),y.val,z.val]) = true)
    (hr : HasRulerInSpan 2 ℓ 4 s) : L ≤ s := by
  by_contra! hs
  obtain ⟨a,ha,hb,hv⟩ := normal hr
  have h1 := ha (show (0 : Fin 4) < 1 by decide)
  have h2 := ha (show (1 : Fin 4) < 2 by decide)
  have h3 := ha (show (2 : Fin 4) < 3 by decide)
  let r (i : Fin 4) : Fin L := ⟨(a i - a 0).toNat, by have := hb 0 i; omega⟩
  have e : (fun i => a i - a 0) = ![0,((r 1).val : ℤ),(r 2).val,(r 3).val] := by
    funext i
    fin_cases i <;> simp [r] <;> omega
  have hv' := shift hv (a 0)
  rw [e] at hv'
  apply no_hit hv' ps
  apply h (r 1) (r 2) (r 3)
  · change 0 < (a 1 - a 0).toNat
    omega
  · change (a 1 - a 0).toNat < (a 2 - a 0).toNat
    omega
  · change (a 2 - a 0).toNat < (a 3 - a 0).toNat
    omega

def pairs4 : List (Triple 4 × Triple 4) := [
  ((0, 1, 0), (1, 2, 0)), ((0, 1, 0), (2, 3, 0)), ((1, 2, 0), (2, 3, 0)),
  ((0, 1, 0), (2, 0, 1)), ((0, 2, 1), (2, 1, 2)), ((0, 1, 2), (1, 0, 3)),
  ((1, 3, 2), (3, 2, 3)), ((1, 2, 1), (3, 1, 2)), ((2, 3, 0), (3, 2, 1)),
  ((0, 1, 0), (1, 3, 0)), ((0, 1, 0), (3, 0, 1)), ((0, 2, 0), (2, 3, 0)),
  ((0, 2, 1), (3, 1, 2)), ((0, 3, 1), (3, 0, 2)), ((0, 3, 2), (3, 2, 3)),
  ((0, 1, 0), (3, 2, 1)), ((0, 1, 2), (0, 3, 1)), ((0, 1, 2), (3, 2, 3)),
  ((0, 1, 3), (0, 3, 2)), ((0, 3, 0), (2, 3, 1)), ((0, 3, 1), (2, 3, 2)),
  ((0, 2, 1), (2, 0, 3)), ((1, 3, 0), (3, 1, 2)), ((0, 2, 0), (3, 0, 2)),
  ((0, 2, 1), (0, 3, 0)), ((0, 3, 1), (3, 1, 3)), ((2, 0, 3), (2, 1, 2)),
  ((0, 1, 2), (3, 1, 3)), ((0, 2, 0), (3, 0, 1)), ((0, 2, 0), (3, 2, 1)),
  ((0, 2, 1), (1, 3, 0)), ((0, 3, 2), (2, 0, 3)), ((0, 3, 2), (3, 1, 3)),
  ((1, 0, 2), (2, 0, 3)), ((1, 3, 0), (2, 3, 1)), ((1, 3, 0), (3, 0, 1)),
  ((2, 0, 3), (3, 1, 2)), ((0, 1, 2), (2, 1, 3)), ((0, 1, 2), (3, 0, 3)),
  ((0, 2, 1), (3, 0, 2)), ((0, 3, 0), (3, 2, 1)), ((0, 3, 1), (3, 1, 2)),
  ((1, 2, 0), (3, 2, 1))]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem min4 (hr : HasRulerInSpan 2 2 4 s) : 16 ≤ s := by
  apply lower4 pairs4 _ hr
  decide +kernel

def pairs8 : List (Triple 4 × Triple 4) := [
  ((0, 1, 0), (1, 2, 0)), ((0, 1, 0), (2, 3, 0)), ((1, 2, 0), (2, 3, 0)),
  ((0, 1, 0), (1, 3, 0)), ((0, 2, 0), (2, 3, 0)), ((0, 1, 2), (3, 1, 3)),
  ((0, 2, 0), (3, 2, 1)), ((0, 1, 0), (3, 0, 1)), ((0, 2, 1), (3, 1, 2)),
  ((0, 3, 2), (3, 2, 3)), ((1, 0, 2), (1, 3, 1)), ((0, 1, 2), (3, 0, 3)),
  ((0, 2, 0), (2, 0, 1))]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem min8 (hr : HasRulerInSpan 2 3 4 s) : 9 ≤ s := by
  apply lower4 pairs8 _ hr
  decide +kernel

theorem min_three (hr : HasRulerInSpan 2 2 3 s) : 5 ≤ s := by
  obtain ⟨a,ha,hb,hv⟩ := normal hr
  have h1 := ha (show (0 : Fin 3) < 1 by decide)
  have h2 := ha (show (1 : Fin 3) < 2 by decide)
  have h3 := hb 0 2
  have aux (i j k u v w : Fin 3) (h : i ≠ j) (h' : j ≠ k) (hu : u ≠ v)
      (hw : v ≠ w) (hne : ¬ (i=u ∧ j=v ∧ k=w)) :
      a j - a i + 4 * a k ≠ a v - a u + 4 * a w := by
    intro e
    exact hne (hv i j k h h' u v w hu hw (by norm_num; exact e))
  have p := aux 0 1 0 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have q := aux 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have r := aux 0 2 1 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have u := aux 1 0 1 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have v := aux 1 0 2 1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  omega

theorem exact_two (hl : 2 ≤ ℓ) : Exact ℓ 2 1 := by
  constructor
  · apply witnessD ![0,1]
    · have h : 4 ≤ 2^ℓ := Nat.pow_le_pow_right (by decide : 0 < 2) hl
      omega
    · unfold Differences
      decide +kernel
  · intro r h
    have := (bounds h).1
    omega

theorem exact_three (hl : 2 ≤ ℓ) : Exact ℓ 3 (if ℓ = 2 then 5 else 3) := by
  split
  · subst ℓ
    refine ⟨?_,fun _ => min_three⟩
    apply witness ![0,1,5] (q := 4) (by decide)
    unfold Valid
    decide +kernel
  · constructor
    · apply witnessD ![0,1,3]
      · have h : 8 ≤ 2^ℓ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ ℓ by omega)
        omega
      · unfold Differences
        decide +kernel
    · intro r h
      have := (bounds h).1
      omega

set_option maxHeartbeats 4000000 in
theorem exact_four (hl : 2 ≤ ℓ) :
    Exact ℓ 4 (if ℓ = 2 then 16 else if ℓ = 3 then 9 else 6) := by
  split
  · subst ℓ
    exact ⟨upper44, fun _ => min4⟩
  split
  · subst ℓ
    refine ⟨?_,fun _ => min8⟩
    apply witness ![0,3,5,9] (q := 8) (by decide)
    unfold Valid
    decide +kernel
  · constructor
    · apply witnessD ![0,1,4,6]
      · have h : 16 ≤ 2^ℓ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ ℓ by omega)
        omega
      · unfold Differences
        decide +kernel
    · intro r h
      have := (bounds h).1
      omega

end OMA.P_mo_334883_c2

open OMA.S_mo_334883_c2 OMA.P_mo_334883_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_334883_c2.main := by
  refine ⟨?_, ?_, fun _ _ _ => bounds, fun _ _ _ => transfer, ?_⟩
  · intro t ℓ d _
    classical
    let m := Nat.find (exists_m t d)
    have hm : 0 < m ∧ d ≤ placementCount t m := Nat.find_spec (exists_m t d)
    have hmin : ∀ q, 0 < q → d ≤ placementCount t q → m ≤ q :=
      fun q hq hd => Nat.find_min' (exists_m t d) ⟨hq, hd⟩
    refine ⟨card_pl t,m,⟨hm.1,hm.2,hmin⟩,⟨?_,?_⟩,?_⟩
    · rintro ⟨q,a,hq,hdq,ha⟩
      exact prof_inj ℓ _ (restrict ℓ (hmin q hq hdq) a ha)
    · intro hp
      obtain ⟨a,ha⟩ := small_box hp
      exact ⟨m,_,hm.1,hm.2,ha⟩
    · intro hp
      obtain ⟨hb,hr,hlo⟩ := formula hp
      refine ⟨hb,hr,?_⟩
      rintro q s hq hd ⟨a,ha⟩
      exact hlo s ⟨a ∘ Fin.castLE (hmin q hq hd), restrict ℓ (hmin q hq hd) _ ha⟩
  · intro ℓ m hl hm
    constructor
    · rintro ⟨s,a,ha⟩
      by_contra! h
      have : ℓ = 1 := by omega
      subst ℓ
      exact first_power hm _ ha
    · intro h
      exact ⟨_,small_box (higher h)⟩
  · intro ℓ hl
    exact ⟨exact_two hl, exact_three hl, exact_four hl⟩
