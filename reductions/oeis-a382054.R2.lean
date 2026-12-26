import OMAStatements.S_oeis_a382054
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A coupled sign criterion for the two pronic digit problems

Credit: @Cameron-Lyons using OpenAI Codex (gpt-6.3-astra).
Sources: Chai Wah Wu's OEIS A382054 and A382050. The one-alphabet
sign test and the scale suggested by the large-base analysis are
due to @Ho2ru, A382050 desk notes 2766966 and 2767023–2767039.
See also @Dick393 (#296942) and @s-d-h (#292688) for earlier
single-problem reductions. Finite data use the OEIS entries through
32 and @Qianfanshuihe's A382050 witnesses through 40 (desk notes
2467449 and 2468561). The additional witnesses were found by a
centered search and are checked here by kernel reduction.

Toggle only the interior digits 1,...,b-2. Each nonzero contribution
uses each interior digit once, and one of zero and b-1. A second sum
changes the sign of zero. Thus the two sums measure combined mass
and signed imbalance on the same root set. A strict gap forces both
endpoint choices. H1 and H2 are open sufficient estimates above
base 61, with scale adjusted for pronic residues modulo b-1.
The two finite tables prove existence only, without minimality.
-/

namespace OMA.R_oeis_a382054_R2

open Finset

/-- Lower bound for the combined weighted count with the two
endpoint digits given the same sign. -/
def H1 : Prop :=
  ∀ b : ℕ, 61 < b → b % 4 ≠ 3 →
    let d := b-1
    let roots := ((range d).filter (fun c => c*(c+1) % d = (b*d/2) % d)).card
    let threshold := (2:ℤ)^(b-2) * roots * d.factorial
    let v := fun m : ℕ => Nat.digits b (m*(m+1))
    let R := (range (b^d)).filter (fun m => (v m).length = d)
    let f := fun (s : Finset ℕ) (x : ℕ) => if x ∈ s then (-1:ℤ) else 1
    threshold < ∑ s ∈ (List.range' 1 (b-2)).toFinset.powerset, (-1:ℤ)^s.card *
      ∑ m ∈ R, (2*(m:ℤ)+1) * ((v m).map (f s)).prod

/-- Bound the imbalance by reversing only the sign of digit zero.
The same threshold normalizes both sums. -/
def H2 : Prop :=
  ∀ b : ℕ, 61 < b → b % 4 ≠ 3 →
    let d := b-1
    let roots := ((range d).filter (fun c => c*(c+1) % d = (b*d/2) % d)).card
    let threshold := (2:ℤ)^(b-2) * roots * d.factorial
    let v := fun m : ℕ => Nat.digits b (m*(m+1))
    let R := (range (b^d)).filter (fun m => (v m).length = d)
    let f := fun (s : Finset ℕ) (x : ℕ) => if x ∈ s then (-1:ℤ) else 1
    let bias := ∑ s ∈ (List.range' 1 (b-2)).toFinset.powerset, (-1:ℤ)^s.card *
      ∑ m ∈ R, (2*(m:ℤ)+1) * ((v m).map (f (insert 0 s))).prod
    (-threshold) ≤ bias ∧ bias ≤ threshold

section Signs

variable (f : Finset ℕ → ℕ → ℤ)
    (hf : ∀ s x, f s x = if x ∈ s then -1 else 1)

include hf in
lemma detect (l u : List ℕ) (nd : l.Nodup) (hlen : u.length = l.length + 1)
    (hne : (∑ s ∈ l.toFinset.powerset, (-1:ℤ)^s.card * (u.map (f s)).prod) ≠ 0) :
    ∃ x : ℕ, x ∉ l ∧ u.Perm (x :: l) := by
  have flip (x : ℕ) (hx : x ∈ l)
      (inv : ∀ s : Finset ℕ, x ∉ s →
        (u.map (f (insert x s))).prod = (u.map (f s)).prod) : False := by
    apply hne
    generalize he : l.toFinset = S
    have hS : x ∈ S := he ▸ List.mem_toFinset.mpr hx
    rw [← insert_erase hS, sum_powerset_insert (notMem_erase x S), ← sum_add_distrib]
    apply sum_eq_zero
    intro s hs
    have h : x ∉ s := fun hu => notMem_erase x S (mem_powerset.mp hs hu)
    rw [inv s h,card_insert_of_notMem h,pow_succ]
    ring
  have away (x : ℕ) (v : List ℕ) (hx : x ∉ v) (s : Finset ℕ) :
      v.map (f (insert x s)) = v.map (f s) := by
    apply List.map_congr_left
    intro d hd
    have h : d ≠ x := fun he => hx (he ▸ hd)
    simp [hf,h]
  have sub : l ⊆ u := by
    intro d hd
    by_contra hn
    exact flip d hd (fun s _ => congrArg List.prod (away d u hn s))
  obtain ⟨x,hx⟩ := (nd.subperm sub).exists_of_length_lt (by omega)
  have he : u.Perm (x :: l) := (hx.perm_of_length_le (by simp [hlen])).symm
  refine ⟨x, ?_, he⟩
  intro hxl
  apply flip x hxl
  intro s hs
  have pp : u.Perm (x :: x :: l.erase x) := he.trans ((List.perm_cons_erase hxl).cons x)
  rw [(pp.map (f (insert x s))).prod_eq,(pp.map (f s)).prod_eq]
  simp only [List.map_cons,List.prod_cons,away x _ (List.nodup_cons.mp ((List.perm_cons_erase hxl).nodup_iff.mp nd)).1 s]
  simp [hf,hs]

include hf in
lemma sum_extra (l u : List ℕ) (nd : l.Nodup) (x : ℕ) (hx : x ∉ l)
    (hu : u.Perm (x :: l)) :
    (∑ s ∈ l.toFinset.powerset, (-1:ℤ)^s.card * (u.map (f s)).prod) = 2^l.length := by
  have hterm (s : Finset ℕ) (hs : s ∈ l.toFinset.powerset) :
      (-1:ℤ)^s.card * (u.map (f s)).prod = 1 := by
    have hsub := mem_powerset.mp hs
    have hw : (l.map (f s)).prod = (-1:ℤ)^s.card := by
      rw [← List.prod_toFinset _ nd]
      have hp : ∏ x ∈ l.toFinset, f s x = ∏ _x ∈ s, (-1:ℤ) := by
        rw [← prod_subset hsub (f := f s) (by intro d _ hd; simp [hf,hd])]
        apply prod_congr rfl
        intro d hd
        simp [hf,hd]
      simpa using hp
    have hm : x ∉ s := fun hv => hx (List.mem_toFinset.mp (hsub hv))
    rw [(hu.map (f s)).prod_eq,List.map_cons,List.prod_cons,hw,hf,if_neg hm,one_mul,← mul_pow]
    simp
  rw [sum_congr rfl hterm]
  simp [List.toFinset_card_of_nodup nd]

end Signs

section Bias

variable (f : Finset ℕ → ℕ → ℤ)
    (hf : ∀ s x, f s x = if x ∈ s then -1 else 1)

include hf in
lemma flip_zero (u : List ℕ) (s : Finset ℕ) (hs : 0 ∉ s) :
    (u.map (f (insert 0 s))).prod =
      (u.map (f {0})).prod * (u.map (f s)).prod := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    have h : f (insert 0 s) x = f {0} x * f s x := by
      by_cases he : x = 0
      · simp [he,hf,hs]
      · simp [hf,he]
    simp only [List.map_cons,List.prod_cons,h,ih]
    ring

include hf in
lemma one_word (b : ℕ) (hb : 2 ≤ b) (u : List ℕ) (hlen : u.length = b - 1)
    (hbase : ∀ d ∈ u, d < b) :
    let l := List.range' 1 (b-2)
    let score := ∑ s ∈ l.toFinset.powerset, (-1:ℤ)^s.card * (u.map (f s)).prod
    let bias := ∑ s ∈ l.toFinset.powerset, (-1:ℤ)^s.card * (u.map (f (insert 0 s))).prod
    (score = 0 ∧ bias = 0) ∨
    (u.Perm (List.range (b-1)) ∧ score = 2^(b-2) ∧ bias = -score) ∨
    (u.Perm (List.range' 1 (b-1)) ∧ score = 2^(b-2) ∧ bias = score) := by
  intro l score bias
  have hd : l.Nodup := List.nodup_range' 1
  have hlen' : u.length = l.length + 1 := by simp [l,hlen]; omega
  have h0 : 0 ∉ l := by
    intro h
    obtain ⟨i,_,hi⟩ := List.mem_range'.mp h
    omega
  have hflip : bias = (u.map (f {0})).prod * score := by
    unfold bias score
    rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    have h : 0 ∉ s := fun hn => h0 (List.mem_toFinset.mp (mem_powerset.mp hs hn))
    rw [flip_zero f hf u s h]
    ring
  by_cases hn : score = 0
  · exact Or.inl ⟨hn,by rw [hflip,hn,mul_zero]⟩
  obtain ⟨x,hx,hu⟩ := detect f hf l u hd hlen' hn
  have hit : score = 2^(b-2) := by
    simpa [l,score] using sum_extra f hf l u hd x hx hu
  have hs : (l.map (f {0})).prod = 1 := by
    apply List.prod_eq_one
    intro v hv
    obtain ⟨d,hm,rfl⟩ := List.mem_map.mp hv
    have hd0 : d ≠ 0 := fun he => h0 (he ▸ hm)
    simp [hf,hd0]
  rw [(hu.map (f {0})).prod_eq,List.map_cons,List.prod_cons,hs,mul_one] at hflip
  have eq : b - 1 = (b-2)+1 := by omega
  by_cases he : x = 0
  · right;left
    subst x
    refine ⟨?_,hit,by simpa [hf] using hflip⟩
    rw [List.range_eq_range',eq,List.range'_succ]
    exact hu
  · right;right
    have hlt : x < b := hbase x (hu.mem_iff.mpr (by simp))
    have hx' : x = b-1 := by
      by_contra h
      exact hx (List.mem_range'.mpr ⟨x-1,by omega,by simp;omega⟩)
    refine ⟨?_,hit,by simpa [hf,he] using hflip⟩
    rw [eq,List.range'_concat,one_mul,show 1+(b-2)=x by omega]
    exact hu.trans (List.perm_append_comm (l₁ := [x]) (l₂ := l))

end Bias

section Pair

variable (f : Finset ℕ → ℕ → ℤ)
    (hf : ∀ s x, f s x = if x ∈ s then -1 else 1)

/-- The two orders of summation give a digital test or a sum over products. -/
lemma swap_sums (R : Finset ℕ) (w : ℕ → ℤ) (v : ℕ → List ℕ)
    (l : List ℕ) (g : Finset ℕ → ℕ → ℤ) :
    (∑ s ∈ l.toFinset.powerset, (-1:ℤ)^s.card *
        ∑ m ∈ R, w m * ((v m).map (g s)).prod) =
      ∑ m ∈ R, w m *
        ∑ s ∈ l.toFinset.powerset, (-1:ℤ)^s.card * ((v m).map (g s)).prod := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro s _
  ring

include hf in
/-- A strict bound on the absolute bias gives witnesses for BOTH digit sets.
No pairwise distinctness assumption on the sampled digits is needed. -/
lemma recover_pair (b : ℕ) (hb : 2 ≤ b) (v : ℕ → List ℕ) (R : Finset ℕ)
    (hr : ∀ m ∈ R, (v m).length = b-1 ∧ ∀ d ∈ v m, d < b) (w : ℕ → ℤ) :
    let l := List.range' 1 (b-2)
    let total := ∑ s ∈ l.toFinset.powerset, (-1:ℤ)^s.card *
      ∑ m ∈ R, w m * ((v m).map (f s)).prod
    let bias := ∑ s ∈ l.toFinset.powerset, (-1:ℤ)^s.card *
      ∑ m ∈ R, w m * ((v m).map (f (insert 0 s))).prod
    (-total) < bias → bias < total →
      (∃ m ∈ R, (v m).Perm (List.range (b-1))) ∧
      (∃ m ∈ R, (v m).Perm (List.range' 1 (b-1))) := by
  intro l total bias hlo hhi
  have at_m (m : ℕ) (hm : m ∈ R) :=
    one_word f hf b hb (v m) (hr m hm).1 (hr m hm).2
  constructor
  · by_contra hn
    have he : bias = total := by
      unfold bias total
      rw [swap_sums R w v l (fun s => f (insert 0 s)),swap_sums R w v l f]
      apply sum_congr rfl
      intro m hm
      rcases at_m m hm with ⟨hs,hz⟩ | ⟨hp,_⟩ | ⟨_,_,hp⟩
      · exact congrArg (w m * ·) (hz.trans hs.symm)
      · exact (hn ⟨m,hm,hp⟩).elim
      · exact congrArg (w m * ·) hp
    exact (ne_of_lt hhi) he
  · by_contra hn
    have he : bias = -total := by
      unfold bias total
      rw [swap_sums R w v l (fun s => f (insert 0 s)),swap_sums R w v l f,
        ← sum_neg_distrib]
      apply sum_congr rfl
      intro m hm
      rw [← mul_neg]
      rcases at_m m hm with ⟨hs,hz⟩ | ⟨_,_,hp⟩ | ⟨hp,_⟩
      · exact congrArg (w m * ·) (hz.trans (by rw [hs,neg_zero]))
      · exact congrArg (w m * ·) hp
      · exact (hn ⟨m,hm,hp⟩).elim
    exact (ne_of_lt hlo) he.symm

end Pair

lemma after_table (h : H1) (k : H2) (b : ℕ) (hb : 61 < b) (h3 : b % 4 ≠ 3) :
    (∃ m : ℕ, 0 < m ∧ (Nat.digits b (m*(m+1))).Perm (List.range (b-1))) ∧
    (∃ m : ℕ, 0 < m ∧ (Nat.digits b (m*(m+1))).Perm (List.range' 1 (b-1))) := by
  let v := fun m : ℕ => Nat.digits b (m*(m+1))
  let R := (range (b^(b-1))).filter (fun m => (v m).length = b-1)
  let f := fun (s : Finset ℕ) (x : ℕ) => if x ∈ s then (-1:ℤ) else 1
  have hr (m : ℕ) (hm : m ∈ R) :
      (v m).length = b-1 ∧ ∀ d ∈ v m, d < b :=
    ⟨(mem_filter.mp hm).2,fun _ hd => Nat.digits_lt_base (by omega : 1 < b) hd⟩
  have hpos (m : ℕ) (hm : m ∈ R) : 0 < m := by
    have ht := (hr m hm).1
    by_contra! hle
    have he : m = 0 := by omega
    simp [he,v] at ht
    omega
  have I := h b hb h3
  have J := k b hb h3
  obtain ⟨⟨m,hm,hv⟩,⟨n,hn,hw⟩⟩ :=
    recover_pair f (fun _ _ => rfl) b (by omega) v R hr (fun z => 2*(z:ℤ)+1)
      (lt_of_lt_of_le (neg_lt_neg I) J.1) (lt_of_le_of_lt J.2 I)
  exact ⟨⟨m,hpos m hm,hv⟩,⟨n,hpos n hn,hw⟩⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem zeroSide (b : ℕ) (hb : 4 < b) (hL : b ≤ 61) (hr : b % 4 ≠ 3) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits b (m * (m+1))).Perm (List.range (b-1)) := by
  interval_cases b <;> try omega
  · exact ⟨14, by decide, by decide +kernel⟩
  · exact ⟨54, by decide, by decide +kernel⟩
  · exact ⟨616, by decide, by decide +kernel⟩
  · exact ⟨2251, by decide, by decide +kernel⟩
  · exact ⟨12069, by decide, by decide +kernel⟩
  · exact ⟨251085, by decide, by decide +kernel⟩
  · exact ⟨1348305, by decide, by decide +kernel⟩
  · exact ⟨7619403, by decide, by decide +kernel⟩
  · exact ⟨269717049, by decide, by decide +kernel⟩
  · exact ⟨1698727527, by decide, by decide +kernel⟩
  · exact ⟨11061795398, by decide, by decide +kernel⟩
  · exact ⟨513383208454, by decide, by decide +kernel⟩
  · exact ⟨3648738866370, by decide, by decide +kernel⟩
  · exact ⟨26618719297968, by decide, by decide +kernel⟩
  · exact ⟨1524495582671125, by decide, by decide +kernel⟩
  · exact ⟨11941193897016731, by decide, by decide +kernel⟩
  · exact ⟨95578593301936475, by decide, by decide +kernel⟩
  · exact ⟨6510865478836888683, by decide, by decide +kernel⟩
  · exact ⟨55324396705324796861, by decide, by decide +kernel⟩
  · exact ⟨478855818873249715068, by decide, by decide +kernel⟩
  · exact ⟨37817609915967014967822, by decide, by decide +kernel⟩
  · exact ⟨370872225274633864764656, by decide, by decide +kernel⟩
  · exact ⟨3285698048666101374971577, by decide, by decide +kernel⟩
  · exact ⟨294697851385522770697293089, by decide, by decide +kernel⟩
  · exact ⟨3049593049129493522216573118, by decide, by decide +kernel⟩
  · exact ⟨28034099579103749504224307444, by decide, by decide +kernel⟩
  · exact ⟨2819260584041032881275635053581, by decide, by decide +kernel⟩
  · exact ⟨29277264730418404632441887828819, by decide, by decide +kernel⟩
  · exact ⟨298848610994687814848410327610183, by decide, by decide +kernel⟩
  · exact ⟨33303542133494315113657410881269999, by decide, by decide +kernel⟩
  · exact ⟨400206271430421106769797344874655402, by decide, by decide +kernel⟩
  · exact ⟨3892401353494848749601607780305614139, by decide, by decide +kernel⟩
  · exact ⟨476093047130745030232235753342687646021, by decide, by decide +kernel⟩
  · exact ⟨6881881540742648520232748591020177808376, by decide, by decide +kernel⟩
  · exact ⟨115560025584941007653065853842172592267781, by decide, by decide +kernel⟩
  · exact ⟨44553255965043640487896641217763077502012496, by decide, by decide +kernel⟩
  · exact ⟨575789697074710723018427896700528790911860574, by decide, by decide +kernel⟩
  · exact ⟨7860563594509333756688400011808619805358874024, by decide, by decide +kernel⟩
  · exact ⟨161771520204812896814066320803188689859454441935, by decide, by decide +kernel⟩
  · exact ⟨7563206004031317898219207420462860808903020144531, by decide, by decide +kernel⟩
  · exact ⟨57542410446244855555799562582022278048468286141386, by decide, by decide +kernel⟩
  · exact ⟨12177800662582769714818169491525318829673201158864372, by decide, by decide +kernel⟩
  · exact ⟨139146291456759343593829385490544257447058331985693389, by decide, by decide +kernel⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem topSide (b : ℕ) (hb : 5 < b) (hL : b ≤ 61) (hr : b % 4 ≠ 3) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits b (m * (m+1))).Perm (List.range' 1 (b-1)) := by
  interval_cases b <;> try omega
  · exact ⟨79, by decide, by decide +kernel⟩
  · exact ⟨650, by decide, by decide +kernel⟩
  · exact ⟨2716, by decide, by decide +kernel⟩
  · exact ⟨17846, by decide, by decide +kernel⟩
  · exact ⟨277166, by decide, by decide +kernel⟩
  · exact ⟨1472993, by decide, by decide +kernel⟩
  · exact ⟨8233003, by decide, by decide +kernel⟩
  · exact ⟨286485314, by decide, by decide +kernel⟩
  · exact ⟨1797613432, by decide, by decide +kernel⟩
  · exact ⟨11675780880, by decide, by decide +kernel⟩
  · exact ⟨538954048563, by decide, by decide +kernel⟩
  · exact ⟨3821844010905, by decide, by decide +kernel⟩
  · exact ⟨27824692448867, by decide, by decide +kernel⟩
  · exact ⟨1587841473665581, by decide, by decide +kernel⟩
  · exact ⟨12417635018180828, by decide, by decide +kernel⟩
  · exact ⟨99246128296767625, by decide, by decide +kernel⟩
  · exact ⟨6742930364132819544, by decide, by decide +kernel⟩
  · exact ⟨57228575814672196977, by decide, by decide +kernel⟩
  · exact ⟨494789896551823383745, by decide, by decide +kernel⟩
  · exact ⟨38997607084561562847324, by decide, by decide +kernel⟩
  · exact ⟨355083121994147233925967, by decide, by decide +kernel⟩
  · exact ⟨3285698048665750470901950, by decide, by decide +kernel⟩
  · exact ⟨294697851385507609062554909, by decide, by decide +kernel⟩
  · exact ⟨2853838512600422054370178473, by decide, by decide +kernel⟩
  · exact ⟨28034099579103897977233400201, by decide, by decide +kernel⟩
  · exact ⟨2819260584041028465381656177786, by decide, by decide +kernel⟩
  · exact ⟨29277264730418403627074197954899, by decide, by decide +kernel⟩
  · exact ⟨298848610994687805286052663676154, by decide, by decide +kernel⟩
  · exact ⟨33303542133494315411984251981586249, by decide, by decide +kernel⟩
  · exact ⟨400206271430421106886543622326916122, by decide, by decide +kernel⟩
  · exact ⟨3892401353494848748949955348695033454, by decide, by decide +kernel⟩
  · exact ⟨476093047130745030235190183752691103805, by decide, by decide +kernel⟩
  · exact ⟨6881881540742648520234251546054673777992, by decide, by decide +kernel⟩
  · exact ⟨121642132194674744897962557211290281866677, by decide, by decide +kernel⟩
  · exact ⟨16201183987288596541053325843435144186968210, by decide, by decide +kernel⟩
  · exact ⟨575789697074710723018427916316060099195687126, by decide, by decide +kernel⟩
  · exact ⟨5614688281792381254777428584993208713923704365, by decide, by decide +kernel⟩
  · exact ⟨485314560614438690442198962292508333291014177329, by decide, by decide +kernel⟩
  · exact ⟨8084806418102443270510187242587404796249393799531, by decide, by decide +kernel⟩
  · exact ⟨120922456734862377617259950353572446393288459982275, by decide, by decide +kernel⟩
  · exact ⟨12177800662582769714818169491525358804356438127450262, by decide, by decide +kernel⟩
  · exact ⟨139146291456759343593829385490544176203426425462612050, by decide, by decide +kernel⟩

/-- Under the same hypotheses, the companion conjecture A382050 follows. -/
theorem other_conjecture (h : H1) (k : H2) (b : ℕ) (hb : 5 < b) (hr : b % 4 ≠ 3) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits b (m*(m+1))).Perm (List.range' 1 (b-1)) := by
  by_cases t : b ≤ 61
  · exact topSide b hb t hr
  exact (after_table h k b (by omega) hr).2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a382054.main := by
  intro h k b hb hr
  by_cases t : b ≤ 61
  · exact zeroSide b hb t hr
  exact (after_table h k b (by omega) hr).1

end OMA.R_oeis_a382054_R2
