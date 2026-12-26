import OMAReductions.R_oeis_a300012_R1

open OMA.S_oeis_a300012

private def primeStep (u v : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (v + 1 = (u + 1) * p ∨ u + 1 = (v + 1) * p)

private def primeStepPos (x y : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (y = x * p ∨ x = y * p)

private def ValidPrefix (L : List ℕ) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.IsChain primeStep ∧
    ∀ i (hi : i < L.length) p, p.Prime → p ∣ L[i] + 1 → p ≤ Nat.nth Nat.Prime i

private lemma nth_prime_mono {i j : ℕ} (h : i ≤ j) :
    Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime j :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h

private lemma nth_prime_strictMono {i j : ℕ} (h : i < j) :
    Nat.nth Nat.Prime i < Nat.nth Nat.Prime j :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime h

private lemma nth_prime_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma le_nth_prime (i : ℕ) : i ≤ Nat.nth Nat.Prime i :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le i

private lemma primeStep_pos_symm {x y : ℕ} (h : primeStepPos x y) : primeStepPos y x := by
  obtain ⟨p, hp, h1 | h2⟩ := h
  · exact ⟨p, hp, Or.inr h1⟩
  · exact ⟨p, hp, Or.inl h2⟩

private lemma isChain_append_singleton {α : Type*} {R : α → α → Prop} {l : List α} {x : α}
    (hl : l.IsChain R) (h : ∀ a, l.getLast? = some a → R a x) :
    (l ++ [x]).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hl, List.isChain_singleton _, ?_⟩
  intro a ha b hb
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
  subst hb
  exact h a ha

private lemma isChain_append_gen {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (h : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) :
    (l₁ ++ l₂).IsChain R := by
  rw [List.isChain_append]
  refine ⟨h₁, h₂, fun a ha b hb => h a b ha hb⟩

private lemma extend_one (L : List ℕ) (hL : ValidPrefix L) :
    ∃ L' : List ℕ, ValidPrefix L' ∧ L <+: L' ∧ L'.length = L.length + 1 := by
  rcases hL with ⟨hne, hnd, hch, hbnd⟩
  set x := L.getLast hne + 1 with hx_def
  have hx_pos : 0 < x := Nat.succ_pos _
  let f : ℕ → ℕ := fun j => x * Nat.nth Nat.Prime j - 1
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : 0 < x * Nat.nth Nat.Prime i := Nat.mul_pos hx_pos (nth_prime_prime i).pos
    have h2 : 0 < x * Nat.nth Nat.Prime j := Nat.mul_pos hx_pos (nth_prime_prime j).pos
    have hmul : x * Nat.nth Nat.Prime i = x * Nat.nth Nat.Prime j := by
      dsimp only [f] at hij
      omega
    have hp : Nat.nth Nat.Prime i = Nat.nth Nat.Prime j := Nat.eq_of_mul_eq_mul_left hx_pos hmul
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hp
  have hx_mem : L.getLast hne ∈ L.toFinset := List.mem_toFinset.mpr (List.getLast_mem hne)
  have hcard_erase : (L.toFinset.erase (L.getLast hne)).card = L.length - 1 := by
    rw [Finset.card_erase_of_mem hx_mem, List.toFinset_card_of_nodup hnd]
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hcard_lt : (L.toFinset.erase (L.getLast hne)).card <
      ((Finset.range L.length).image f).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range, hcard_erase]
    omega
  obtain ⟨y, hy_img, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  obtain ⟨j, hj_lt, rfl⟩ := Finset.mem_image.mp hy_img
  rw [Finset.mem_range] at hj_lt
  set p := Nat.nth Nat.Prime j with hp_def
  have hp_prime : p.Prime := nth_prime_prime j
  have hxp_pos : 0 < x * p := Nat.mul_pos hx_pos hp_prime.pos
  have hf_ne_last : f j ≠ L.getLast hne := by
    intro heq
    have : x * p = x := by
      have := congrArg (· + 1) heq
      dsimp only [f] at this
      rw [← hp_def, Nat.sub_add_cancel hxp_pos, ← hx_def] at this
      exact this
    have hp1 : p = 1 := by
      have := Nat.eq_of_mul_eq_mul_left hx_pos (by simpa using this : x * p = x * 1)
      exact this
    exact hp_prime.ne_one hp1
  have hf_not_mem : f j ∉ L := by
    intro hm
    apply hy_not
    rw [Finset.mem_erase]
    exact ⟨hf_ne_last, List.mem_toFinset.mpr hm⟩
  refine ⟨L ++ [f j], ?_, List.prefix_append _ _, by simp⟩
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun heq => hf_not_mem (heq ▸ ha)⟩
  · apply isChain_append_singleton hch
    intro a ha
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at ha
    subst ha
    refine ⟨p, hp_prime, Or.inl ?_⟩
    dsimp only [f]
    rw [← hp_def, Nat.sub_add_cancel hxp_pos, ← hx_def]
  · intro i hi q hq hdvd
    by_cases hlt : i < L.length
    · rw [List.getElem_append_left hlt] at hdvd
      exact hbnd i hlt q hq hdvd
    · have hi_eq : i = L.length := by simp at hi; omega
      subst hi_eq
      have helem : (L ++ [f j])[L.length] = f j := by simp
      rw [helem] at hdvd
      have hdvd' : q ∣ x * p := by
        dsimp only [f] at hdvd
        have : x * p - 1 + 1 = x * p := Nat.sub_add_cancel hxp_pos
        rwa [this] at hdvd
      rcases hq.dvd_mul.mp hdvd' with hqx | hqp
      · have hlast_eq : L.getLast hne = L[L.length - 1] := by
          rw [List.getLast_eq_getElem]
        have hqx' : q ∣ L[L.length - 1] + 1 := by
          rwa [← hlast_eq]
        have hle := hbnd (L.length - 1) (by omega) q hq hqx'
        exact hle.trans (nth_prime_mono (by omega))
      · have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
        subst hqe
        exact nth_prime_mono (le_of_lt hj_lt)

private lemma extend_by (k : ℕ) (L : List ℕ) (hL : ValidPrefix L) :
    ∃ L' : List ℕ, ValidPrefix L' ∧ L <+: L' ∧ L'.length = L.length + k := by
  induction k with
  | zero => exact ⟨L, hL, List.prefix_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨L₁, hL₁, hp₁, hl₁⟩ := ih
    obtain ⟨L₂, hL₂, hp₂, hl₂⟩ := extend_one L₁ hL₁
    exact ⟨L₂, hL₂, hp₁.trans hp₂, by omega⟩

private def mulPath (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => (start * p) :: mulPath (start * p) ps

private lemma mulPath_length (start : ℕ) (ps : List ℕ) :
    (mulPath start ps).length = ps.length := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih => simp [mulPath, ih]

private lemma mulPath_mem_info {start : ℕ} {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime) :
    ∀ v ∈ mulPath start ps, ∃ d, d ∣ ps.prod ∧ 1 < d ∧ v = start * d := by
  induction ps generalizing start with
  | nil => simp [mulPath]
  | cons p ps ih =>
    intro v hv
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    simp only [mulPath, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨p, ⟨ps.prod, by simp⟩, hp.one_lt, rfl⟩
    · obtain ⟨d, hd, h1d, rfl⟩ := ih hps' v hv'
      refine ⟨p * d, ?_, ?_, by ring⟩
      · simpa only [List.prod_cons] using mul_dvd_mul_left p hd
      · nlinarith [hp.one_lt]

private lemma mulPath_ne_nil {start : ℕ} {ps : List ℕ} (hne : ps ≠ []) :
    mulPath start ps ≠ [] := by
  cases ps with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [mulPath]

private lemma mulPath_getLast_of_ne_nil {start : ℕ} {ps : List ℕ} (hne : ps ≠ []) :
    (mulPath start ps).getLast (mulPath_ne_nil hne) = start * ps.prod := by
  induction ps generalizing start with
  | nil => exact absurd rfl hne
  | cons p ps ih =>
    cases ps with
    | nil => simp [mulPath]
    | cons q qs =>
      have hsub : mulPath (start * p) (q :: qs) ≠ [] := mulPath_ne_nil (by simp)
      have hcons : (mulPath start (p :: q :: qs)).getLast (mulPath_ne_nil hne) =
          (mulPath (start * p) (q :: qs)).getLast hsub := by
        exact List.getLast_cons hsub
      rw [hcons, ih (by simp)]
      simp [List.prod_cons, mul_assoc]

private lemma mulPath_head?_cons {start p : ℕ} {ps : List ℕ} :
    (mulPath start (p :: ps)).head? = some (start * p) := by
  simp [mulPath]

private lemma mulPath_gt_start {start : ℕ} {ps : List ℕ}
    (hstart : 0 < start) (hps : ∀ p ∈ ps, p.Prime) :
    ∀ v ∈ mulPath start ps, start < v := by
  intro v hv
  obtain ⟨d, _, hd1, rfl⟩ := mulPath_mem_info hps v hv
  exact lt_mul_of_one_lt_right hstart hd1

private lemma mulPath_nodup {start : ℕ} {ps : List ℕ}
    (hstart : 0 < start) (hps : ∀ p ∈ ps, p.Prime) :
    (mulPath start ps).Nodup := by
  induction ps generalizing start with
  | nil => simp [mulPath]
  | cons p ps ih =>
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    have hsp : 0 < start * p := Nat.mul_pos hstart hp.pos
    simp only [mulPath, List.nodup_cons]
    refine ⟨?_, ih hsp hps'⟩
    intro hm
    exact (Nat.lt_irrefl _) (mulPath_gt_start hsp hps' (start * p) hm)

private lemma mulPath_isChain {start : ℕ} {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime) :
    (start :: mulPath start ps).IsChain primeStepPos := by
  induction ps generalizing start with
  | nil => simp [mulPath]
  | cons p ps ih =>
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    simp only [mulPath, List.isChain_cons_cons]
    exact ⟨⟨p, hp, Or.inl rfl⟩, ih hps'⟩

private lemma mulPath_tail_isChain {start : ℕ} {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime) :
    (mulPath start ps).IsChain primeStepPos := by
  exact (mulPath_isChain hps).tail

private lemma build_mid_path {x y P : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxP : ∀ q, q.Prime → q ∣ x → q < P)
    (hyP : ∀ q, q.Prime → q ∣ y → q < P) :
    ∃ mid : List ℕ, mid ≠ [] ∧ mid.Nodup ∧ mid.IsChain primeStepPos ∧
      mid.head? = some x ∧ mid.getLast? = some y ∧
      (∀ v ∈ mid, 0 < v ∧ ∀ q, q.Prime → q ∣ v → q < P) := by
  set g := Nat.gcd x y with hg_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  set a := x / g with ha_def
  set b := y / g with hb_def
  have hga : g * a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hgb : g * b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have ha_pos : 0 < a :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hga; omega
  have hb_pos : 0 < b :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hgb; omega
  let psa := a.primeFactorsList
  let psb := b.primeFactorsList
  have hpsa_prime : ∀ p ∈ psa, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hpsb_prime : ∀ p ∈ psb, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hpsa_prod : psa.prod = a := Nat.prod_primeFactorsList (Nat.ne_of_gt ha_pos)
  have hpsb_prod : psb.prod = b := Nat.prod_primeFactorsList (Nat.ne_of_gt hb_pos)
  let down := (g :: mulPath g psa).reverse
  let up := mulPath g psb
  have hdown_ne : down ≠ [] := by simp [down]
  have hdown_info : ∀ v ∈ down, ∃ d, d ∣ a ∧ v = g * d := by
    intro v hv
    rw [List.mem_reverse, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨1, one_dvd _, by simp⟩
    · obtain ⟨d, hd, _, rfl⟩ := mulPath_mem_info hpsa_prime v hv'
      exact ⟨d, hpsa_prod ▸ hd, rfl⟩
  have hdown_nodup : down.Nodup := by
    rw [List.nodup_reverse, List.nodup_cons]
    refine ⟨?_, mulPath_nodup hg_pos hpsa_prime⟩
    intro hm
    exact (Nat.lt_irrefl g) (mulPath_gt_start hg_pos hpsa_prime g hm)
  have hdown_chain : down.IsChain primeStepPos := by
    rw [List.isChain_reverse]
    exact (mulPath_isChain hpsa_prime).imp (fun _ _ h => primeStep_pos_symm h)
  have hdown_head : down.head? = some x := by
    rw [List.head?_reverse]
    cases hpsa : psa with
    | nil =>
      have ha1 : a = 1 := by rw [← hpsa_prod, hpsa]; rfl
      rw [mulPath, List.getLast?_singleton, ← hga, ha1, mul_one]
    | cons p ps =>
      have hne : mulPath g (p :: ps) ≠ [] := by simp [mulPath]
      rw [List.getLast?_cons_of_ne_nil]
      · rw [List.getLast?_eq_some_getLast hne]
        have hl := mulPath_getLast_of_ne_nil (start := g) (ps := p :: ps) (by simp)
        rw [hl, ← hpsa, hpsa_prod, hga]
      · exact hne
  have hdown_last : down.getLast? = some g := by
    rw [List.getLast?_reverse, List.head?_cons]
  have hdisj : List.Disjoint down up := by
    intro v hvd hvu
    obtain ⟨d₁, hd₁, rfl⟩ := hdown_info v hvd
    obtain ⟨d₂, hd₂, hd₂_gt, heq⟩ := mulPath_mem_info hpsb_prime (g * d₁) hvu
    have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left hg_pos heq
    subst hd_eq
    have hd_dvd_a : d₁ ∣ a := hd₁
    have hd_dvd_b : d₁ ∣ b := hpsb_prod ▸ hd₂
    have h1 : d₁ ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd_dvd_a hd_dvd_b
    have := Nat.le_of_dvd (by decide) h1
    omega
  refine ⟨down ++ up, by simp [hdown_ne], ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hdown_nodup, mulPath_nodup hg_pos hpsb_prime, fun u hu v hv heq =>
      hdisj hu (heq ▸ hv)⟩
  · apply isChain_append_gen hdown_chain (mulPath_tail_isChain hpsb_prime)
    intro u v hu hv
    rw [hdown_last, Option.some.injEq] at hu
    subst hu
    cases hpsb : psb with
    | nil => simp [hpsb, mulPath] at hv
    | cons p ps =>
      simp only [hpsb, mulPath_head?_cons, Option.some.injEq] at hv
      subst hv
      exact ⟨p, hpsb_prime p (by rw [hpsb]; simp), Or.inl rfl⟩
  · rw [List.head?_append_of_ne_nil _ hdown_ne, hdown_head]
  · cases hpsb : psb with
    | nil =>
      have hb1 : b = 1 := by rw [← hpsb_prod, hpsb]; rfl
      have : up = [] := by simp [up, hpsb, mulPath]
      rw [this, List.append_nil, hdown_last, ← hgb, hb1, mul_one]
    | cons p ps =>
      have hne_up : up ≠ [] := by simp [up, hpsb, mulPath]
      rw [List.getLast?_append_of_ne_nil _ hne_up, List.getLast?_eq_some_getLast hne_up]
      have hl := mulPath_getLast_of_ne_nil (start := g) (ps := p :: ps) (by simp)
      simp only [up, hpsb]
      rw [hl, ← hpsb, hpsb_prod, hgb]
  · intro v hv
    rw [List.mem_append] at hv
    rcases hv with hvd | hvu
    · obtain ⟨d, hd, rfl⟩ := hdown_info v hvd
      have hdx : g * d ∣ x := hga ▸ mul_dvd_mul_left g hd
      refine ⟨Nat.mul_pos hg_pos (Nat.pos_of_dvd_of_pos hd ha_pos), fun q hq hqv => ?_⟩
      exact hxP q hq (hqv.trans hdx)
    · obtain ⟨d, hd, _, rfl⟩ := mulPath_mem_info hpsb_prime v hvu
      have hdb : d ∣ b := hpsb_prod ▸ hd
      have hdy : g * d ∣ y := hgb ▸ mul_dvd_mul_left g hdb
      refine ⟨Nat.mul_pos hg_pos (Nat.pos_of_dvd_of_pos hdb hb_pos), fun q hq hqv => ?_⟩
      exact hyP q hq (hqv.trans hdy)

private lemma isChain_map_of {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} {l : List α} (hl : l.IsChain R) (hf : ∀ a b, R a b → S (f a) (f b)) :
    (l.map f).IsChain S := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      simp only [List.map_cons, List.isChain_cons_cons] at hl ⊢
      exact ⟨hf a b hl.1, ih hl.2⟩

private lemma isChain_map_sub_one {l : List ℕ} (hpos : ∀ w ∈ l, 0 < w)
    (hch : l.IsChain primeStepPos) :
    (l.map (· - 1)).IsChain primeStep := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      simp only [List.map_cons, List.isChain_cons_cons] at hch ⊢
      have ha : 0 < a := hpos a (by simp)
      have hb : 0 < b := hpos b (by simp)
      refine ⟨?_, ih (fun w hw => hpos w (by simp [hw])) hch.2⟩
      obtain ⟨p, hp, h | h⟩ := hch.1
      · exact ⟨p, hp, Or.inl (by rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, h])⟩
      · exact ⟨p, hp, Or.inr (by rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, h])⟩

private lemma extend_to_mem (L : List ℕ) (hL : ValidPrefix L) (m : ℕ) :
    ∃ L' : List ℕ, ValidPrefix L' ∧ L <+: L' ∧ m ∈ L' := by
  by_cases hmL : m ∈ L
  · exact ⟨L, hL, List.prefix_rfl, hmL⟩
  obtain ⟨L₁, hL₁, hp₁, hlen₁⟩ := extend_by (m + 2) L hL
  by_cases hm₁ : m ∈ L₁
  · exact ⟨L₁, hL₁, hp₁, hm₁⟩
  rcases hL₁ with ⟨hne₁, hnd₁, hch₁, hbnd₁⟩
  set x := L₁.getLast hne₁ + 1 with hx_def
  have hx_pos : 0 < x := Nat.succ_pos _
  set y := m + 1 with hy_def
  have hy_pos : 0 < y := Nat.succ_pos _
  set P := Nat.nth Nat.Prime L₁.length with hP_def
  have hP_prime : P.Prime := nth_prime_prime L₁.length
  have hP_gt_y : y < P := by
    have := le_nth_prime L₁.length
    omega
  have hP_not_dvd_L₁ : ∀ u ∈ L₁, ¬ P ∣ u + 1 := by
    intro u hu hdvd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have hle := hbnd₁ i hi P hP_prime hdvd
    have hlt := nth_prime_strictMono hi
    omega
  have hP_not_dvd_y : ¬ P ∣ y := by
    intro hdvd
    have := Nat.le_of_dvd hy_pos hdvd
    omega
  have hxP : ∀ q, q.Prime → q ∣ x → q < P := by
    intro q hq hdvd
    have hlast_eq : L₁.getLast hne₁ = L₁[L₁.length - 1] := List.getLast_eq_getElem hne₁
    have hdvd' : q ∣ L₁[L₁.length - 1] + 1 := by rwa [← hlast_eq]
    have hlen_pos : 0 < L₁.length := List.length_pos_of_ne_nil hne₁
    have hle := hbnd₁ (L₁.length - 1) (by omega) q hq hdvd'
    exact lt_of_le_of_lt hle (nth_prime_strictMono (by omega))
  have hyP : ∀ q, q.Prime → q ∣ y → q < P := by
    intro q _ hdvd
    exact lt_of_le_of_lt (Nat.le_of_dvd hy_pos hdvd) hP_gt_y
  obtain ⟨mid, hmid_ne, hmid_nd, hmid_ch, hmid_head, hmid_last, hmid_info⟩ :=
    build_mid_path hx_pos hy_pos hxP hyP
  let scaled : List ℕ := mid.map (· * P)
  let tailPos : List ℕ := scaled ++ [y]
  let tail : List ℕ := tailPos.map (· - 1)
  have htailPos_pos : ∀ w ∈ tailPos, 0 < w := by
    intro w hw
    simp only [tailPos, scaled, List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with ⟨v, hv, rfl⟩ | rfl
    · exact Nat.mul_pos (hmid_info v hv).1 hP_prime.pos
    · exact hy_pos
  have hscaled_nd : scaled.Nodup := by
    apply List.Nodup.map (fun a b h => Nat.eq_of_mul_eq_mul_right hP_prime.pos h) hmid_nd
  have htailPos_nd : tailPos.Nodup := by
    rw [List.nodup_append]
    refine ⟨hscaled_nd, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [scaled, List.mem_map] at ha
    obtain ⟨v, _, rfl⟩ := ha
    exact hP_not_dvd_y ⟨v, by linarith⟩
  have htail_nd : tail.Nodup := by
    apply List.Nodup.map_on _ htailPos_nd
    intro a ha b hb hab
    have ha_pos := htailPos_pos a ha
    have hb_pos := htailPos_pos b hb
    omega
  have htail_disj : List.Disjoint L₁ tail := by
    intro u hu hut
    simp only [tail, List.mem_map] at hut
    obtain ⟨w, hw, hw_eq⟩ := hut
    have hw_pos := htailPos_pos w hw
    have hu_eq : u + 1 = w := by omega
    simp only [tailPos, scaled, List.mem_append, List.mem_map, List.mem_singleton] at hw
    rcases hw with ⟨v, _, rfl⟩ | rfl
    · exact hP_not_dvd_L₁ u hu ⟨v, by linarith⟩
    · have : u = m := by omega
      exact hm₁ (this ▸ hu)
  have hscaled_ch : scaled.IsChain primeStepPos := by
    apply isChain_map_of hmid_ch
    rintro a b ⟨p, hp, h1 | h2⟩
    · exact ⟨p, hp, Or.inl (by rw [h1]; ring)⟩
    · exact ⟨p, hp, Or.inr (by rw [h2]; ring)⟩
  have htailPos_ch : tailPos.IsChain primeStepPos := by
    apply isChain_append_singleton hscaled_ch
    intro a ha
    have : scaled.getLast? = some (y * P) := by
      simp [scaled, List.getLast?_map, hmid_last]
    rw [this, Option.some.injEq] at ha
    subst ha
    exact ⟨P, hP_prime, Or.inr rfl⟩
  have htail_ch : tail.IsChain primeStep :=
    isChain_map_sub_one htailPos_pos htailPos_ch
  have htail_head : tail.head? = some (x * P - 1) := by
    simp [tail, tailPos, scaled, List.head?_map, hmid_head]
  have hm_in_tail : m ∈ tail := by
    simp only [tail, List.mem_map]
    exact ⟨y, by simp [tailPos], by omega⟩
  refine ⟨L₁ ++ tail, ?_, hp₁.trans (List.prefix_append _ _), List.mem_append_right _ hm_in_tail⟩
  refine ⟨by simp [hne₁], ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hnd₁, htail_nd, fun u hu v hv heq => htail_disj hu (heq ▸ hv)⟩
  · apply isChain_append_gen hch₁ htail_ch
    intro a b ha hb
    rw [List.getLast?_eq_some_getLast hne₁, Option.some.injEq] at ha
    subst ha
    rw [htail_head, Option.some.injEq] at hb
    subst hb
    refine ⟨P, hP_prime, Or.inl ?_⟩
    rw [Nat.sub_add_cancel (Nat.mul_pos hx_pos hP_prime.pos), ← hx_def]
  · intro i hi q hq hdvd
    by_cases hlt : i < L₁.length
    · rw [List.getElem_append_left hlt] at hdvd
      exact hbnd₁ i hlt q hq hdvd
    · have hge : L₁.length ≤ i := Nat.le_of_not_lt hlt
      have hP_le : P ≤ Nat.nth Nat.Prime i := nth_prime_mono hge
      rw [List.getElem_append_right hge] at hdvd
      have hmem_t : tail[i - L₁.length]'(by simp at hi; omega) ∈ tail := List.getElem_mem _
      simp only [tail, List.mem_map] at hmem_t
      obtain ⟨w, hw, hw_eq⟩ := hmem_t
      have hw_pos := htailPos_pos w hw
      have hdvd_w : q ∣ w := by
        have : tail[i - L₁.length]'(by simp at hi; omega) + 1 = w := by
          rw [← hw_eq, Nat.sub_add_cancel hw_pos]
        rwa [this] at hdvd
      simp only [tailPos, scaled, List.mem_append, List.mem_map, List.mem_singleton] at hw
      rcases hw with ⟨v, hv, rfl⟩ | rfl
      · rcases hq.dvd_mul.mp hdvd_w with hqv | hqP
        · exact (le_of_lt ((hmid_info v hv).2 q hq hqv)).trans hP_le
        · have hqe : q = P := (Nat.prime_dvd_prime_iff_eq hq hP_prime).mp hqP
          exact hqe.symm ▸ hP_le
      · exact (le_of_lt (hyP q hq hdvd_w)).trans hP_le

theorem OMA.solution : OMA.R_oeis_a300012_R1.H1 := by
  intro L hhead hnd hch hbnd
  have hne : L ≠ [] := by intro h; simp [h] at hhead
  have hL0 : ValidPrefix L := ⟨hne, hnd, hch, hbnd⟩
  let seq : ℕ → { l : List ℕ // ValidPrefix l } :=
    Nat.rec ⟨L, hL0⟩ (fun k prev =>
      let hex := extend_to_mem prev.1 prev.2 k
      ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩)
  have hstep_pref : ∀ k, (seq k).1 <+: (seq (k + 1)).1 := fun k =>
    (Classical.choose_spec (extend_to_mem (seq k).1 (seq k).2 k)).2.1
  have hstep_mem : ∀ k, k ∈ (seq (k + 1)).1 := fun k =>
    (Classical.choose_spec (extend_to_mem (seq k).1 (seq k).2 k)).2.2
  have hmono_pref : ∀ {m n}, m ≤ n → (seq m).1 <+: (seq n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_rfl
    | @step n _ ih => exact ih.trans (hstep_pref n)
  have hmem_all : ∀ {j n}, j < n → j ∈ (seq n).1 := by
    intro j n hjn
    exact (hmono_pref (Nat.succ_le_of_lt hjn)).subset (hstep_mem j)
  have hlen_gt : ∀ i, i < (seq (i + 1)).1.length := by
    intro i
    have hsub : Finset.range (i + 1) ⊆ (seq (i + 1)).1.toFinset := by
      intro j hj
      rw [Finset.mem_range] at hj
      exact List.mem_toFinset.mpr (hmem_all hj)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup (seq (i + 1)).2.2.1] at hcard
    exact hcard
  let f : ℕ → ℕ := fun i => (seq (i + 1)).1[i]'(hlen_gt i)
  have hcoh : ∀ n i (hi : i < (seq n).1.length), f i = (seq n).1[i]'hi := by
    intro n i hi
    rcases le_total (i + 1) n with hle | hle
    · exact (hmono_pref hle).getElem (hlen_gt i)
    · exact ((hmono_pref hle).getElem hi).symm
  have hf_inj : Function.Injective f := by
    intro i j hij
    let n := max i j + 1
    have hi : i < (seq n).1.length := lt_of_le_of_lt (Nat.le_max_left i j)
      (lt_of_lt_of_le (hlen_gt (max i j)) le_rfl)
    have hj : j < (seq n).1.length := lt_of_le_of_lt (Nat.le_max_right i j)
      (lt_of_lt_of_le (hlen_gt (max i j)) le_rfl)
    have heq : (seq n).1[i]'hi = (seq n).1[j]'hj := by
      rw [← hcoh n i hi, ← hcoh n j hj, hij]
    exact (List.Nodup.getElem_inj_iff (seq n).2.2.1).mp heq
  have hf_surj : Function.Surjective f := by
    intro k
    have hmem : k ∈ (seq (k + 1)).1 := hstep_mem k
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, (hcoh (k + 1) i hi).trans heq⟩
  let t : Equiv.Perm ℕ := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i
    let n := i + 2
    have hi1 : i + 1 < (seq n).1.length := hlen_gt (i + 1)
    have hi0 : i < (seq n).1.length := by omega
    change primeStep (f i) (f (i + 1))
    rw [hcoh n i hi0, hcoh n (i + 1) hi1]
    exact List.isChain_iff_getElem.mp (seq n).2.2.2.1 i (by omega)
  · intro i p hp hdvd
    change p ∣ f i + 1 at hdvd
    exact (seq (i + 1)).2.2.2.2 i (hlen_gt i) p hp hdvd
  · intro i hi
    change f i = L[i]'hi
    exact hcoh 0 i hi
