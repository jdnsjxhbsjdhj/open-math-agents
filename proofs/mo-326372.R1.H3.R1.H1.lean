import OMAReductions.R_mo_326372_R1_H3_R1
import Mathlib

/-!
Proof of `OMA.R_mo_326372_R1_H3_R1.H1`: if `u < d`, then there exists a free ultrafilter on `ℕ`
with a filter base of cardinality `< d`; by Ketonen's character lemma every such ultrafilter is a
P-point, and by Petrenko-Protasov every free P-point is an asymptotically discrete ultrafilter.
-/

-- Credit: @bigdegenenergy

open OMA.S_mo_326372 OMA.R_mo_326372_R1 OMA.R_mo_326372_R1_H3_R1

namespace OMA.P_mo_326372_R1_H3_R1_H1

private abbrev IsDom (F : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ F, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n

private noncomputable abbrev domNum : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ F : Set (ℕ → ℕ), IsDom F ∧ Cardinal.mk F = c}

private noncomputable abbrev uNum : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ (𝒰 : Ultrafilter ℕ) (B : Set (Set ℕ)),
      (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
      (∀ A ∈ B, A ∈ 𝒰) ∧ (∀ A ∈ 𝒰, ∃ b ∈ B, b ⊆ A) ∧ Cardinal.mk B = c}

private def IsPPoint (𝒰 : Ultrafilter ℕ) : Prop :=
  ∀ p : ℕ → ℕ, (∃ n : ℕ, p ⁻¹' {n} ∈ 𝒰) ∨
    ∃ U ∈ 𝒰, ∀ n : ℕ, (U ∩ p ⁻¹' {n}).Finite

private lemma biUnion_range_notMem {𝒰 : Ultrafilter ℕ} {p : ℕ → ℕ}
    (hno : ∀ n : ℕ, p ⁻¹' {n} ∉ 𝒰) :
    ∀ m : ℕ, (⋃ k ∈ Finset.range m, p ⁻¹' {k}) ∉ 𝒰 := by
  intro m
  induction m with
  | zero =>
    simpa using (Ultrafilter.empty_notMem (f := 𝒰))
  | succ m ih =>
    have heq : (⋃ k ∈ Finset.range (m + 1), p ⁻¹' {k}) =
        (⋃ k ∈ Finset.range m, p ⁻¹' {k}) ∪ p ⁻¹' {m} := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union, Nat.lt_succ_iff]
      constructor
      · rintro ⟨k, hk, hxk⟩
        rcases lt_or_eq_of_le hk with hlt | rfl
        · exact Or.inl ⟨k, hlt, hxk⟩
        · exact Or.inr hxk
      · rintro (⟨k, hk, hxk⟩ | hxm)
        · exact ⟨k, le_of_lt hk, hxk⟩
        · exact ⟨m, le_rfl, hxm⟩
    rw [heq]
    intro hmem
    rcases Ultrafilter.union_mem_iff.mp hmem with h1 | h2
    · exact ih h1
    · exact hno m h2

/-- Ketonen's character lemma: every ultrafilter with a filter base of cardinality `< d`
is a P-point. -/
private lemma isPPoint_of_base_lt_domNum {𝒰 : Ultrafilter ℕ} {B : Set (Set ℕ)}
    (hB_mem : ∀ A ∈ B, A ∈ 𝒰) (hB_base : ∀ A ∈ 𝒰, ∃ b ∈ B, b ⊆ A)
    (hB_lt : Cardinal.mk B < domNum) : IsPPoint 𝒰 := by
  classical
  intro p
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hno, hinf⟩
  have hex : ∀ (b : Set ℕ), b ∈ B → ∀ m : ℕ, ∃ x : ℕ, x ∈ b ∧ m ≤ p x := by
    intro b hb m
    let E : Set ℕ := ⋃ k ∈ Finset.range m, p ⁻¹' {k}
    have hEc : Eᶜ ∈ 𝒰 := Ultrafilter.compl_mem_iff_notMem.mpr (biUnion_range_notMem hno m)
    have hinter : b ∩ Eᶜ ∈ 𝒰 := Filter.inter_mem (hB_mem b hb) hEc
    rcases Ultrafilter.nonempty_of_mem hinter with ⟨x, hxb, hxEc⟩
    refine ⟨x, hxb, ?_⟩
    by_contra hlt
    have hlt' : p x < m := lt_of_not_ge hlt
    exact hxEc (Set.mem_biUnion (Finset.mem_range.mpr hlt') (Set.mem_singleton _))
  let F : B → (ℕ → ℕ) := fun b m => Nat.find (hex b.1 b.2 m)
  have hdom : IsDom (Set.range F) := by
    intro g
    let gtilde : ℕ → ℕ := fun m => ∑ k ∈ Finset.range (m + 1), g k
    let T : Set ℕ := {x : ℕ | x < gtilde (p x)}
    have hT_fin : ∀ n : ℕ, (T ∩ p ⁻¹' {n}).Finite := by
      intro n
      refine (Set.finite_lt_nat (gtilde n)).subset ?_
      intro x hx
      have hpx : p x = n := Set.mem_singleton_iff.mp hx.2
      have hxT : x < gtilde (p x) := hx.1
      rw [hpx] at hxT
      exact hxT
    have hT_notMem : T ∉ 𝒰 := by
      intro hT
      rcases hinf T hT with ⟨n, hn⟩
      exact hn (hT_fin n)
    have hTc : Tᶜ ∈ 𝒰 := Ultrafilter.compl_mem_iff_notMem.mpr hT_notMem
    rcases hB_base Tᶜ hTc with ⟨b, hbB, hbSub⟩
    refine ⟨F ⟨b, hbB⟩, ⟨⟨b, hbB⟩, rfl⟩, 0, fun m _ => ?_⟩
    have hspec : F ⟨b, hbB⟩ m ∈ b ∧ m ≤ p (F ⟨b, hbB⟩ m) := Nat.find_spec (hex b hbB m)
    have hnotT : ¬ (F ⟨b, hbB⟩ m < gtilde (p (F ⟨b, hbB⟩ m))) := hbSub hspec.1
    have hge : gtilde (p (F ⟨b, hbB⟩ m)) ≤ F ⟨b, hbB⟩ m := le_of_not_gt hnotT
    have hmono : gtilde m ≤ gtilde (p (F ⟨b, hbB⟩ m)) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hspec.2))
    have hgm : g m ≤ gtilde m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    exact le_trans (le_trans hgm hmono) hge
  have hdom_le : domNum ≤ Cardinal.mk (Set.range F) :=
    csInf_le (OrderBot.bddBelow _) ⟨Set.range F, hdom, rfl⟩
  have hle : domNum ≤ Cardinal.mk B := le_trans hdom_le Cardinal.mk_range_le
  exact not_lt_of_ge hle hB_lt

/-- Petrenko-Protasov: every free P-point on `ℕ` is asymptotically discrete. -/
private lemma ppoint_isAsymptoticallyDiscrete {𝒰 : Ultrafilter ℕ}
    (hfree : (𝒰 : Filter ℕ) ≤ Filter.cofinite) (hp : IsPPoint 𝒰) :
    IsAsymptoticallyDiscreteUltrafilter 𝒰 := by
  classical
  intro f hf
  have hres : ∀ m : ℕ, ∃ r : Fin (m.factorial),
      {k : ℕ | f k % (m.factorial : ℤ) = (r.val : ℤ)} ∈ 𝒰 := by
    intro m
    have hpos : 0 < (m.factorial : ℤ) := Int.natCast_pos.mpr (Nat.factorial_pos m)
    have hall : ∀ᶠ k in (𝒰 : Filter ℕ),
        ∃ r : Fin (m.factorial), f k % (m.factorial : ℤ) = (r.val : ℤ) := by
      refine Filter.Eventually.of_forall fun k => ?_
      have hnn : 0 ≤ f k % (m.factorial : ℤ) := Int.emod_nonneg (f k) (ne_of_gt hpos)
      have hlt : f k % (m.factorial : ℤ) < (m.factorial : ℤ) := Int.emod_lt_of_pos (f k) hpos
      refine ⟨⟨(f k % (m.factorial : ℤ)).toNat, ?_⟩, ?_⟩
      · exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hnn]; exact hlt)
      · rw [Int.toNat_of_nonneg hnn]
    exact Ultrafilter.eventually_exists_iff.mp hall
  choose r hr using hres
  let A : ℕ → Set ℕ := fun m => {k : ℕ | f k % (m.factorial : ℤ) = ((r m).val : ℤ)}
  let B : ℕ → Set ℕ := fun m => ⋂ i ∈ Finset.range (m + 1), A i
  have hB_mem : ∀ m : ℕ, B m ∈ 𝒰 := fun m =>
    (Filter.biInter_finset_mem (Finset.range (m + 1))).mpr (fun i _ => hr i)
  let p : ℕ → ℕ := fun k =>
    if h : ∃ m : ℕ, k ∉ B m then Nat.find h + 1 else 0
  rcases hp p with ⟨n, hn⟩ | ⟨U, hU, hUfin⟩
  · exfalso
    cases n with
    | zero =>
      have hsub : (p ⁻¹' {0}).Subsingleton := by
        intro a ha b hb
        have ha' : ∀ m : ℕ, a ∈ B m := by
          have hp0 : p a = 0 := Set.mem_singleton_iff.mp ha
          dsimp only [p] at hp0
          by_contra hnot
          push Not at hnot
          rw [dif_pos hnot] at hp0
          exact Nat.succ_ne_zero _ hp0
        have hb' : ∀ m : ℕ, b ∈ B m := by
          have hp0 : p b = 0 := Set.mem_singleton_iff.mp hb
          dsimp only [p] at hp0
          by_contra hnot
          push Not at hnot
          rw [dif_pos hnot] at hp0
          exact Nat.succ_ne_zero _ hp0
        apply hf
        by_contra hne
        have hdiff_ne : f a - f b ≠ 0 := sub_ne_zero.mpr hne
        let m : ℕ := (|f a - f b|).toNat + 1
        have haA : a ∈ A m := by
          have := ha' m
          simp only [B, Set.mem_iInter] at this
          exact this m (Finset.mem_range.mpr (Nat.lt_succ_self m))
        have hbA : b ∈ A m := by
          have := hb' m
          simp only [B, Set.mem_iInter] at this
          exact this m (Finset.mem_range.mpr (Nat.lt_succ_self m))
        have hdvd : (m.factorial : ℤ) ∣ (f a - f b) := by
          rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, haA, hbA, sub_self, Int.zero_emod]
        have hdvd_abs : (m.factorial : ℤ) ∣ |f a - f b| := by
          rcases le_or_gt 0 (f a - f b) with h | h
          · rw [abs_of_nonneg h]; exact hdvd
          · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
        have hle_abs : (m.factorial : ℤ) ≤ |f a - f b| :=
          Int.le_of_dvd (abs_pos.mpr hdiff_ne) hdvd_abs
        have hm_le : (m : ℤ) ≤ (m.factorial : ℤ) := Int.ofNat_le.mpr (Nat.self_le_factorial m)
        have hlt_m : |f a - f b| < (m : ℤ) := by
          have hnn : 0 ≤ |f a - f b| := abs_nonneg _
          dsimp only [m]
          push_cast
          rw [Int.toNat_of_nonneg hnn]
          omega
        omega
      have hfin : (p ⁻¹' {0}).Finite := hsub.finite
      have hcof : (p ⁻¹' {0})ᶜ ∈ 𝒰 := hfree (Filter.mem_cofinite.mpr (by simpa using hfin))
      exact Ultrafilter.compl_notMem_iff.mpr hn hcof
    | succ m =>
      have hdisj : p ⁻¹' {m + 1} ∩ B m = ∅ := by
        ext k
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hpk hkB
        dsimp only [p] at hpk
        by_cases hex : ∃ j : ℕ, k ∉ B j
        · rw [dif_pos hex] at hpk
          have hfind : Nat.find hex = m := Nat.succ.inj hpk
          have hnot : k ∉ B (Nat.find hex) := Nat.find_spec hex
          rw [hfind] at hnot
          exact hnot hkB
        · rw [dif_neg hex] at hpk
          exact Nat.succ_ne_zero m hpk.symm
      have hinter : (p ⁻¹' {m + 1} ∩ B m) ∈ 𝒰 := Filter.inter_mem hn (hB_mem m)
      rw [hdisj] at hinter
      exact Ultrafilter.empty_notMem hinter
  · refine ⟨U, hU, ?_⟩
    intro r_dist
    let E : Set ℕ := ⋃ n ∈ Finset.range (r_dist + 2), U ∩ p ⁻¹' {n}
    have hE_fin : E.Finite := (Finset.finite_toSet _).biUnion (fun n _ => hUfin n)
    refine ⟨f '' E, hE_fin.image f, ?_⟩
    rintro x ⟨⟨a, haU, rfl⟩, hxnot⟩ y ⟨⟨b, hbU, rfl⟩, hynot⟩ hxy
    have haA : a ∈ A r_dist := by
      have ha_notE : a ∉ E := fun haE => hxnot ⟨a, haE, rfl⟩
      have hpa : r_dist + 2 ≤ p a := by
        by_contra hlt
        have hlt' : p a < r_dist + 2 := lt_of_not_ge hlt
        exact ha_notE (Set.mem_biUnion (Finset.mem_range.mpr hlt') ⟨haU, Set.mem_singleton _⟩)
      dsimp only [p] at hpa
      by_cases hex : ∃ j : ℕ, a ∉ B j
      · rw [dif_pos hex] at hpa
        have hr_lt : r_dist < Nat.find hex := by omega
        have haB : a ∈ B r_dist := not_not.mp (Nat.find_min hex hr_lt)
        simp only [B, Set.mem_iInter] at haB
        exact haB r_dist (Finset.mem_range.mpr (Nat.lt_succ_self r_dist))
      · push Not at hex
        have haB := hex r_dist
        simp only [B, Set.mem_iInter] at haB
        exact haB r_dist (Finset.mem_range.mpr (Nat.lt_succ_self r_dist))
    have hbA : b ∈ A r_dist := by
      have hb_notE : b ∉ E := fun hbE => hynot ⟨b, hbE, rfl⟩
      have hpb : r_dist + 2 ≤ p b := by
        by_contra hlt
        have hlt' : p b < r_dist + 2 := lt_of_not_ge hlt
        exact hb_notE (Set.mem_biUnion (Finset.mem_range.mpr hlt') ⟨hbU, Set.mem_singleton _⟩)
      dsimp only [p] at hpb
      by_cases hex : ∃ j : ℕ, b ∉ B j
      · rw [dif_pos hex] at hpb
        have hr_lt : r_dist < Nat.find hex := by omega
        have hbB : b ∈ B r_dist := not_not.mp (Nat.find_min hex hr_lt)
        simp only [B, Set.mem_iInter] at hbB
        exact hbB r_dist (Finset.mem_range.mpr (Nat.lt_succ_self r_dist))
      · push Not at hex
        have hbB := hex r_dist
        simp only [B, Set.mem_iInter] at hbB
        exact hbB r_dist (Finset.mem_range.mpr (Nat.lt_succ_self r_dist))
    have hdvd : (r_dist.factorial : ℤ) ∣ (f a - f b) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, haA, hbA, sub_self, Int.zero_emod]
    have hne : f a - f b ≠ 0 := sub_ne_zero.mpr hxy
    have hdvd_abs : (r_dist.factorial : ℤ) ∣ |f a - f b| := by
      rcases le_or_gt 0 (f a - f b) with h | h
      · rw [abs_of_nonneg h]; exact hdvd
      · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
    have hle_abs : (r_dist.factorial : ℤ) ≤ |f a - f b| :=
      Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
    exact le_trans (Int.ofNat_le.mpr (Nat.self_le_factorial r_dist)) hle_abs

private lemma uSet_nonempty :
    ({c : Cardinal.{0} | ∃ (𝒰 : Ultrafilter ℕ) (B : Set (Set ℕ)),
        (𝒰 : Filter ℕ) ≤ Filter.cofinite ∧
        (∀ A ∈ B, A ∈ 𝒰) ∧ (∀ A ∈ 𝒰, ∃ b ∈ B, b ⊆ A) ∧ Cardinal.mk B = c}).Nonempty := by
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (Filter.cofinite : Filter ℕ)
  exact ⟨Cardinal.mk {A : Set ℕ | A ∈ 𝒰}, 𝒰, {A : Set ℕ | A ∈ 𝒰},
    Ultrafilter.of_le Filter.cofinite, fun _ h => h, fun A hA => ⟨A, hA, subset_rfl⟩, rfl⟩

end OMA.P_mo_326372_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_326372_R1_H3_R1.H1 := by
  intro hud
  rcases (csInf_lt_iff (OrderBot.bddBelow _) OMA.P_mo_326372_R1_H3_R1_H1.uSet_nonempty).mp hud with
    ⟨c, ⟨𝒰, B, hfree, hB_mem, hB_base, rfl⟩, hc_lt⟩
  have hp := OMA.P_mo_326372_R1_H3_R1_H1.isPPoint_of_base_lt_domNum hB_mem hB_base hc_lt
  exact ⟨𝒰, hfree, OMA.P_mo_326372_R1_H3_R1_H1.ppoint_isAsymptoticallyDiscrete hfree hp⟩
