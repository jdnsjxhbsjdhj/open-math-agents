import FormalConjectures.ErdosProblems.«346»

open Finset Filter
open scoped Topology
noncomputable section
namespace OMA.E346E

private def tot (s : Finset ℕ) := ∑ x ∈ s, x
private def rep (s : Finset ℕ) (v : ℕ) := ∃ t ⊆ s, tot t = v

private lemma compl_rep {s : Finset ℕ} {x : ℕ} : rep s x → rep s (tot s - x) := by
  rintro ⟨t, ht, rfl⟩; exact ⟨s \ t, sdiff_subset, by have := sum_sdiff ht (f := id); dsimp [tot] at *; omega⟩

private def blk (b : ℕ) := Icc b (8 * b)
private def ext (b k : ℕ) := tot (Ioc (2 * b) k)

private lemma core {b x : ℕ} (hb : 2 ≤ b) (hx : b ≤ x) (hu : x < 4 * b) : rep (Icc b (2 * b)) x := by
  by_cases h : x ≤ 2 * b
  · exact ⟨{x}, by simpa using mem_Icc.2 ⟨hx, h⟩, by simp [tot]⟩
  by_cases hh : x ≤ 3 * b
  · exact ⟨{b, x - b}, insert_subset (mem_Icc.2 ⟨le_rfl, by omega⟩) (singleton_subset_iff.2 (mem_Icc.2 ⟨by omega, by omega⟩)), by simp [tot, show b ≠ x - b by omega]; omega⟩
  · exact ⟨{2 * b, x - 2 * b}, insert_subset (mem_Icc.2 ⟨by omega, le_rfl⟩) (singleton_subset_iff.2 (mem_Icc.2 ⟨by omega, by omega⟩)), by simp [tot, show 2 * b ≠ x - 2 * b by omega]; omega⟩

private lemma from_core {b : ℕ} (hb : 2 ≤ b) {k : ℕ} (hk : 2 * b ≤ k) :
    k ≤ ext b k + 2 * b ∧ ∀ x, b ≤ x → x < ext b k + 4 * b → rep (Icc b k) x := by
  induction k, hk using Nat.le_induction with
  | base => simpa [ext, tot] using And.intro (le_refl (2 * b)) (fun x => core (x := x) hb)
  | succ k hk ih =>
    have he : ext b (k + 1) = ext b k + (k + 1) := by
      have h1 : Ioc (2 * b) (k + 1) = insert (k + 1) (Ioc (2 * b) k) := by ext x; simp only [mem_Ioc, mem_insert]; omega
      simp [ext, tot, h1, add_comm]
    rw [he]; refine ⟨by omega, fun x hxl hxu => ?_⟩
    have hs : Icc b k ⊆ Icc b (k + 1) := Icc_subset_Icc le_rfl (by omega)
    by_cases h : x < ext b k + 4 * b
    · obtain ⟨u, hu, rfl⟩ := ih.2 x hxl h; exact ⟨u, hu.trans hs, rfl⟩
    obtain ⟨t, ht, het⟩ := ih.2 (x - (k + 1)) (by omega) (by omega)
    have hnot : k + 1 ∉ t := fun hm => by have := (mem_Icc.1 (ht hm)).2; omega
    exact ⟨insert (k + 1) t, insert_subset (mem_Icc.2 ⟨by omega, le_rfl⟩) (ht.trans hs), by simp only [tot, sum_insert hnot] at het ⊢; omega⟩

private lemma blk_est {b : ℕ} (hb : 2 ≤ b) : 10 * b * b ≤ tot (blk b) ∧ tot (blk b) ≤ 2 * ext b (8 * b) := by
  let lo := Icc b (2 * b); let hi := Ioc (2 * b) (8 * b)
  have eq : blk b = lo ∪ hi := by ext x; simp only [blk, lo, hi, mem_union, mem_Icc, mem_Ioc]; omega
  have hd : Disjoint lo hi := disjoint_left.2 fun x hx hy => by have := (mem_Icc.1 hx).2; have := (mem_Ioc.1 hy).1; omega
  have upper : tot lo ≤ (b + 1) * (2 * b) := by
    have hcl : lo.card = b + 1 := by simp [lo, Nat.card_Icc]; omega
    simpa [tot, hcl] using sum_le_sum (s := lo) fun x hx => (mem_Icc.1 hx).2
  have lower : (6 * b) * (2 * b) ≤ tot hi := by
    have hch : hi.card = 6 * b := by simp [hi, Nat.card_Ioc]; omega
    simpa [tot, hch] using sum_le_sum (s := hi) fun x hx => (mem_Ioc.1 hx).1.le
  rw [eq, show tot (lo ∪ hi) = tot lo + tot hi from sum_union hd]
  change _ ∧ tot lo + tot hi ≤ 2 * tot hi; constructor <;> nlinarith

private lemma blk_int {b x : ℕ} (hb : 2 ≤ b) (hl : b ≤ x) (hu : x + b ≤ tot (blk b)) : rep (blk b) x := by
  have h := (from_core hb (k := 8 * b) (by omega)).2; have ht := (blk_est hb).2
  by_cases hx : x < ext b (8 * b) + 4 * b
  · exact h _ hl hx
  · simpa [Nat.sub_sub_self (by omega : x ≤ tot (blk b))] using compl_rep (s := blk b) (h (tot (blk b) - x) (by omega) (by omega))

private def bump (j : ℕ) := if Even j then 0 else j

private def stage : ℕ → ℕ × Finset ℕ
  | 0 => (10, ∅)
  | j + 1 => let (b, s) := stage j; let u := s ∪ blk b; (tot u - b + bump j, u)

private abbrev base (j : ℕ) := (stage j).1
private abbrev pref (j : ℕ) := (stage j).2
private lemma pref_succ (j : ℕ) : pref (j + 1) = pref j ∪ blk (base j) := rfl
private lemma base_succ (j : ℕ) : base (j + 1) = tot (pref (j + 1)) - base j + bump j := rfl

private lemma inv (j : ℕ) : 2 ≤ base j ∧ j ≤ base j ∧ (∀ x ∈ pref j, x < base j) ∧ tot (pref j) ≤ 2 * base j := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨hb, hj, hp, ht⟩ := ih
    have hd : Disjoint (pref j) (blk (base j)) := disjoint_left.2 fun x hx hy => (hp x hx).not_ge (mem_Icc.1 hy).1
    have hsum : tot (pref (j + 1)) = tot (pref j) + tot (blk (base j)) := by rw [pref_succ]; exact sum_union hd
    have hbig := (blk_est hb).1
    have hquad : 10 * base j ≤ tot (blk (base j)) := by nlinarith
    have hn := base_succ j
    refine ⟨by omega, by omega, fun x hx => ?_, by omega⟩
    rw [pref_succ] at hx; rcases mem_union.1 hx with h | h
    · have := hp x h; omega
    · have := (mem_Icc.1 h).2; omega

private lemma sum_step (j : ℕ) : tot (pref (j + 1)) = tot (pref j) + tot (blk (base j)) :=
  sum_union (disjoint_left.2 fun x hx hy => ((inv j).2.2.1 x hx).not_ge (mem_Icc.1 hy).1)

private lemma grow (j : ℕ) : 9 * base j * base j ≤ base (j + 1) := by
  have hh := (blk_est (inv j).1).1; have hb := (inv j).1; have hs := sum_step j
  have hl : base j ≤ tot (pref (j + 1)) := by nlinarith
  have := Nat.sub_add_cancel hl; rw [base_succ]; nlinarith

private lemma gap (j : ℕ) : 8 * base j + 2 ≤ base (j + 1) := by have := grow j; have := (inv j).1; nlinarith
private lemma base_mono : StrictMono base := strictMono_nat_of_lt_succ fun j => by have := gap j; omega
private lemma pref_mono : Monotone pref := monotone_nat_of_le_succ fun j => by rw [pref_succ]; exact subset_union_left

private def dom : Set ℕ := {x | ∃ j, x ∈ blk (base j)}

private lemma before {j x : ℕ} (hx : x ∈ dom) (hl : x < base j) : x ∈ pref j := by
  obtain ⟨k, hk⟩ := hx
  have hkj : k < j := base_mono.lt_iff_lt.1 (by have := (mem_Icc.1 hk).1; omega)
  exact pref_mono (by omega : k + 1 ≤ j) (mem_union_right _ hk)

private lemma in_dom {j x : ℕ} (h : x ∈ pref j) : x ∈ dom := by
  induction j with
  | zero => exact False.elim (notMem_empty _ h)
  | succ j ih => rcases mem_union.1 h with h | h; exact ih h; exact ⟨_, h⟩

private def tail (J : ℕ) := dom \ (pref J : Set ℕ)

private lemma restart {J j : ℕ} (hj : J ≤ j) : pref (j + 1) \ pref J = (pref j \ pref J) ∪ blk (base j) := by
  ext x; rw [pref_succ]; simp only [Finset.mem_sdiff, Finset.mem_union]
  have : x ∈ blk (base j) → x ∉ pref J := fun h hx => ((inv j).2.2.1 x (pref_mono hj hx)).not_ge (mem_Icc.1 h).1
  tauto

private lemma central {J j x : ℕ} (hj : J ≤ j) (hl : base j ≤ x) (hu : x + base j ≤ tot (pref (j + 1) \ pref J)) :
    rep (pref (j + 1) \ pref J) x := by
  let S := pref j \ pref J; let b := base j
  have hd : Disjoint S (blk b) := disjoint_left.2 fun a ha hb => ((inv j).2.2.1 a (mem_sdiff.1 ha).1).not_ge (mem_Icc.1 hb).1
  rw [restart hj] at hu ⊢; change x + b ≤ tot (S ∪ blk b) at hu; rw [show tot (S ∪ blk b) = tot S + tot (blk b) from sum_union hd] at hu
  change rep (S ∪ blk b) x
  by_cases h : x + b ≤ tot (blk b)
  · obtain ⟨u, hu', rfl⟩ := blk_int (inv j).1 hl h; exact ⟨u, hu'.trans subset_union_right, rfl⟩
  have hS : tot S ≤ 2 * b := by have := sum_sdiff (pref_mono hj) (f := id); have := (inv j).2.2.2; dsimp [S, b, tot] at *; omega
  have hb : 2 ≤ b := (inv j).1; have := (blk_est hb).1; have h4 : 4 * b ≤ tot (blk b) := by nlinarith [Nat.mul_le_mul_left b hb]
  obtain ⟨u, hu', he⟩ := blk_int hb (by omega : b ≤ x - tot S) (by omega : x - tot S + b ≤ tot (blk b))
  refine ⟨S ∪ u, union_subset_union Subset.rfl hu', ?_⟩
  rw [show tot (S ∪ u) = tot S + tot u from sum_union (hd.mono Subset.rfl hu'), he]; omega

private lemma lift_rep {J j x : ℕ} (h : rep (pref j \ pref J) x) : x ∈ subsetSums (tail J) := by
  obtain ⟨s, hs, rfl⟩ := h; exact ⟨s, fun a ha => ⟨in_dom (mem_sdiff.1 (hs ha)).1, (mem_sdiff.1 (hs ha)).2⟩, rfl⟩

private lemma back {J i x : ℕ} (hJ : J ≤ i) (hP : tot (pref J) ≤ i)
    (hl : base (i + 1) ≤ x) (hu : x < base (i + 2)) (hx : x ∉ subsetSums (tail J)) :
    ∃ y, base i ≤ y ∧ y < base (i + 1) ∧ y ∉ subsetSums (tail J) ∧
      (base (i + 2) - x) + (base (i + 1) - y) = tot (pref J) + bump (i + 1) := by
  let s := pref (i + 2) \ pref J
  have hs : tot s + tot (pref J) = tot (pref (i + 2)) := sum_sdiff (pref_mono (by omega))
  have hb := base_succ (i + 1); simp only [Nat.add_assoc, Nat.reduceAdd] at hb
  have hbi := (inv i).2.1; have hg := gap i; have hg' := gap (i + 1)
  have hbu : bump (i + 1) ≤ i + 1 := by unfold bump; split <;> omega
  have hsum : base (i + 1) ≤ tot (pref (i + 2)) := by have := (blk_est (inv (i + 1)).1).1; rw [sum_step]; nlinarith [(inv (i + 1)).1]
  have hxs : x ≤ tot s := by omega
  let y := tot s - x
  have hy : y < base (i + 1) := by
    by_contra! hc; exact hx (lift_rep (central (J := J) (j := i + 1) (by omega) hl (show x + base (i + 1) ≤ tot s by dsimp [y] at hc; omega)))
  refine ⟨y, by dsimp [y]; omega, hy, ?_, by dsimp [y]; omega⟩
  rintro ⟨t, ht, het⟩
  have ht' : t ⊆ s := fun a ha => by
    have ha' := ht ha; have hal : a ≤ y := by rw [het]; exact single_le_sum (fun n _ => Nat.zero_le n) ha
    exact mem_sdiff.2 ⟨pref_mono (by omega : i + 1 ≤ i + 2) (before ha'.1 (by omega)), ha'.2⟩
  have hr := compl_rep (show rep s y from ⟨t, ht', het.symm⟩)
  rw [show tot s - y = x by dsimp [y]; omega] at hr; exact hx (lift_rep hr)

private lemma no_even_holes {J k x : ℕ} (hJ : J ≤ k) (hP : tot (pref J) ≤ k)
    (hp : Even (k + 3)) (hl : base (k + 3) ≤ x) (hu : x < base (k + 4)) : x ∈ subsetSums (tail J) := by
  by_contra hx
  obtain ⟨y, hly, huy, hy, ey⟩ := back (i := k + 2) (by omega) (by omega) hl hu hx
  obtain ⟨z, hlz, huz, hz, ez⟩ := back (i := k + 1) (by omega) (by omega) hly huy hy
  obtain ⟨w, hlw, huw, hw, ew⟩ := back hJ hP hlz huz hz
  have p2 : ¬ Even (k + 2) := by rw [Nat.even_iff] at *; omega
  have p1 : Even (k + 1) := by rw [Nat.even_iff] at *; omega
  simp only [Nat.add_assoc, Nat.reduceAdd, bump, if_pos hp, if_pos p1, if_neg p2] at ey ez ew; omega

private lemma tail_complete (J : ℕ) : IsAddComplete (tail J) := by
  classical
  let K := max J (tot (pref J))
  refine eventually_atTop.2 ⟨base (K + 4), fun x hx => ?_⟩
  have ex : ∃ j, x < base j := ⟨x + 1, by have := (inv (x + 1)).2.1; omega⟩
  let m := Nat.find ex; have hm : x < base m := Nat.find_spec ex
  have hlm : K + 4 < m := base_mono.lt_iff_lt.1 (lt_of_le_of_lt hx hm)
  obtain ⟨k, hk⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  have hxl : base (k + 4) ≤ x := le_of_not_gt (Nat.find_min ex (by omega : k + 4 < m))
  rw [hk] at hm
  have hJ : J ≤ k := by have := le_max_left J (tot (pref J)); dsimp [K] at hlm; omega
  have hP : tot (pref J) ≤ k := by have := le_max_right J (tot (pref J)); dsimp [K] at hlm; omega
  by_cases h : Even (k + 4)
  · exact no_even_holes (k := k + 1) (by omega) (by omega) h hxl hm
  by_contra hn
  obtain ⟨y, hly, huy, hy, _⟩ := back (i := k + 3) (by omega) (by omega) hxl hm hn
  exact hy (no_even_holes hJ hP (by rw [Nat.even_iff] at *; omega) hly huy)

private lemma destroyed {B : Set ℕ} (hs : B ⊆ dom) (hb : B.Infinite) : ¬ IsAddComplete (dom \ B) := by
  intro hc; obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  obtain ⟨t, ht, ht1⟩ := hb.exists_gt 1; obtain ⟨y, hy, hy1⟩ := hb.exists_gt (8 * (N + t + 1))
  obtain ⟨j, hj⟩ := hs hy; have hyb := mem_Icc.1 hj; have hg := gap j
  let v := base (j + 1) - 1
  obtain ⟨s, hs', he⟩ := hN v (by dsimp [v]; omega)
  have hss : s ⊆ pref (j + 1) := fun a ha => by
    have hal : a ≤ v := by rw [he]; exact single_le_sum (fun n _ => Nat.zero_le n) ha
    exact before (hs' ha).1 (by dsimp [v] at hal; omega)
  have hty : t ≠ y := by omega
  have hts : t ∉ s := fun h => (hs' h).2 ht; have hys : y ∉ s := fun h => (hs' h).2 hy
  have hle : tot (insert t (insert y s)) ≤ tot (pref (j + 1)) :=
    sum_le_sum_of_subset (insert_subset (before (hs ht) (by omega)) (insert_subset (before (hs hy) (by omega)) hss))
  simp only [tot, sum_insert (show t ∉ insert y s by simp [hty, hts]), sum_insert hys] at hle
  have heq := base_succ j; dsimp [v] at he; dsimp [tot] at he heq hle; omega

private lemma base_mem (j : ℕ) : base j ∈ dom := ⟨j, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
private lemma inf_dom : dom.Infinite := Set.infinite_iff_exists_gt.2 fun n => ⟨base (n + 1), base_mem _, by have := (inv (n + 1)).2.1; omega⟩

private noncomputable def seq : ℕ → ℕ := Nat.nth (· ∈ dom)
private lemma seq_mono : StrictMono seq := Nat.nth_strictMono inf_dom
private lemma seq_range : Set.range seq = dom := Nat.range_nth_of_infinite inf_dom
private lemma seq_pos (n : ℕ) : 0 < seq n := by
  obtain ⟨j, h⟩ := seq_range ▸ Set.mem_range_self n; have := (mem_Icc.1 h).1; have := (inv j).1; omega

private lemma seq_strong : IsAddStronglyCompleteNatSeq seq := fun n => by
  let J := seq n + 1
  apply (tail_complete J).mono
  rintro x ⟨hx, hn⟩
  have hlarge : base J ≤ x := le_of_not_gt fun h => hn (before hx h)
  rw [← seq_range] at hx; obtain ⟨m, rfl⟩ := hx
  exact ⟨m - n, congrArg seq (Nat.add_sub_of_le (seq_mono.le_iff_le.1 (by have := (inv J).2.1; dsimp [J] at *; omega)))⟩

private lemma first_step (j : ℕ) : ∃ i, seq i = base j ∧ seq (i + 1) = base j + 1 := by
  obtain ⟨i, hi⟩ := seq_range.symm ▸ base_mem j
  have h : base j + 1 ∈ Set.range seq := seq_range.symm ▸ ⟨j, mem_Icc.2 ⟨by omega, by have := (inv j).1; omega⟩⟩
  obtain ⟨k, hk⟩ := h
  have := seq_mono.monotone (show i + 1 ≤ k by have := seq_mono.lt_iff_lt.1 (by omega : seq i < seq k); omega)
  have := seq_mono (show i < i + 1 by omega); exact ⟨i, hi, by omega⟩

private lemma last_step (j : ℕ) : ∃ i, seq i = 8 * base j ∧ base (j + 1) ≤ seq (i + 1) := by
  have h : 8 * base j ∈ dom := ⟨j, mem_Icc.2 ⟨by omega, le_rfl⟩⟩
  obtain ⟨i, hi⟩ := seq_range.symm ▸ h
  refine ⟨i, hi, le_of_not_gt fun hc => ?_⟩
  have hp := before (seq_range ▸ Set.mem_range_self (i + 1)) hc; rw [pref_succ] at hp
  have hn := seq_mono (show i < i + 1 by omega)
  rcases mem_union.1 hp with hp | hp
  · have := (inv j).2.2.1 _ hp; omega
  · have := (mem_Icc.1 hp).2; omega

private def rat (n : ℕ) : ℝ := seq (n + 1) / (seq n : ℝ)

private lemma near_one {a : ℝ} (ha : 1 < a) : ∃ᶠ i in atTop, rat i ≤ a := by
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / (a - 1))
  have he := (div_lt_iff₀ (by linarith : 0 < a - 1)).1 hd
  refine frequently_atTop.2 fun N => ?_
  let j := d + seq N; obtain ⟨i, hi, hi'⟩ := first_step j; have hj := (inv j).2.1
  have hNi : N ≤ i := seq_mono.le_iff_le.1 (by change d + seq N ≤ base j at hj; omega)
  have hd' : (d : ℝ) ≤ base j := by exact_mod_cast (show d ≤ base j by change d + seq N ≤ base j at hj; omega)
  have hb : 0 < (base j : ℝ) := by exact_mod_cast (show 0 < base j by have := (inv j).1; omega)
  refine ⟨i, hNi, ?_⟩; simp only [rat, hi, hi', Nat.cast_add, Nat.cast_one]
  exact (div_le_iff₀ hb).2 (by nlinarith [mul_le_mul_of_nonneg_right hd' (sub_nonneg.2 ha.le)])

private lemma lower_rat : liminf rat atTop = 1 := by
  have hlow : ∀ n, 1 ≤ rat n := fun n => (le_div_iff₀ (by exact_mod_cast seq_pos n)).2 <| by
    simpa using (by exact_mod_cast seq_mono.monotone (by omega : n ≤ n + 1) : (seq n : ℝ) ≤ seq (n + 1))
  refine le_antisymm ?_ (le_liminf_of_le ⟨2, fun a ha => ?_⟩ (Eventually.of_forall hlow))
  · by_contra! h; obtain ⟨a, ha, ha'⟩ := exists_between h
    linarith [liminf_le_of_frequently_le (near_one ha) (show atTop.IsBoundedUnder (· ≥ ·) rat from ⟨1, show ∀ᶠ n in atTop, rat n ≥ 1 from Eventually.of_forall hlow⟩)]
  · obtain ⟨n, hn, hn'⟩ := ((near_one (by norm_num : (1 : ℝ) < 2)).and_eventually (show ∀ᶠ n in atTop, a ≤ rat n from ha)).exists
    exact hn'.trans hn

private lemma upper_rat : limsup (fun n => seq (n + 1) / (seq n : ENNReal)) atTop = ⊤ := by
  refine top_unique ?_; rw [← ENNReal.iSup_natCast]
  refine iSup_le fun d => le_limsup_of_frequently_le' (frequently_atTop.2 fun N => ?_)
  let j := d + seq N; obtain ⟨i, hi, hi'⟩ := last_step j; have hj := (inv j).2.1
  have hdb : d ≤ base j := by change d + seq N ≤ base j at hj; omega
  refine ⟨i, seq_mono.le_iff_le.1 (by change d + seq N ≤ base j at hj; omega),
    (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (seq_pos i).ne')) (Or.inl (by simp))).2 ?_⟩
  exact_mod_cast (show d * seq i ≤ seq (i + 1) by rw [hi]; have := grow j; nlinarith [Nat.mul_le_mul_right (8 * base j) hdb])

end OMA.E346E

open OMA.E346E in
theorem OMA.solution : type_of% @Erdos346.erdos_346.variants.example :=
  ⟨seq, seq_mono, seq_strong, seq_range.symm ▸ fun _ => destroyed, lower_rat, upper_rat⟩
