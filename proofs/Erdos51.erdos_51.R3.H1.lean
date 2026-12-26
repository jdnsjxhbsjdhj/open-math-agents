import OMAReductions.R_Erdos51_erdos_51_R3

-- Credit: @longvvy
-- Credit: @Ethant35

/-!
# Erdős 51, step `R3.H1`: finite-colour recurrence for bounded finite labels

Let `E m` be the set of finite sums from the tail `a.drop m` that exceed `m` and are divisible by
`m!`. By pigeonhole on prefix sums modulo `d`, every tail contains arbitrarily large nonempty
disjoint finite sums divisible by `d`, so every `E m` is nonempty. Since the compact
subsemigroup `⋂ m, {U | E m ∈ U}` of `Ultrafilter ℕ` is nonempty and closed under ultrafilter
addition, it contains an idempotent ultrafilter `U` with `U + U = U` and `E m ∈ U` for all `m`.

Passing to a `U`-large colour `i ∈ B` with witness labels `L x` of cardinality at most `b`,
define the core `C x` as the finite set of labels `q` such that `q ∈ L (x + y)` for `U`-almost
all `y`. Idempotence yields core persistence `C x ⊆ C (x + y)` for `U`-almost all `y`. Fixing
the cardinality `r = (C x).card` on a `U`-large set upgrades persistence to equality
`C (x + y) = C x` and implies `C z ⊆ L z` for `U`-almost all `z`. Taking `A` to be the
`U`-stable subset of `{z | P i z (L z) ∧ C 0 ⊆ C z ∧ C z ⊆ L z ∧ (C z).card = r}` allows any
finite `F ⊆ A`, finite `D`, and bound `N` to be simultaneously handled by intersecting finitely
many `U`-large sets.
-/

namespace OMA.E51R3H1

open Filter Finset
open scoped Nat Classical

/-- Any tail of a stream with `0 ∉ Hindman.FS a` contains a nonempty finite sum divisible by `d`. -/
lemma exists_block_dvd {a : Stream' ℕ} {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ∃ s : Finset ℕ, s.Nonempty ∧ (∀ i ∈ s, m ≤ i) ∧ d ∣ s.sum a.get := by
  let P : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, a.get (m + i)
  let f : Fin (d + 1) → Fin d := fun j => ⟨P j.val % d, Nat.mod_lt _ hd⟩
  have hcard : Fintype.card (Fin d) < Fintype.card (Fin (d + 1)) := by simp
  obtain ⟨j₁, j₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmod : P j₁.val % d = P j₂.val % d := congrArg Fin.val hfeq
  wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm hfeq.symm hmod.symm (by
      have : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
      omega)
  let s := Finset.Ico (m + j₁.val) (m + j₂.val)
  refine ⟨s, Finset.nonempty_Ico.mpr (by omega), fun i hi => by
    have := (Finset.mem_Ico.mp hi).1; omega, ?_⟩
  have hsplit : P j₁.val + ∑ i ∈ Finset.Ico j₁.val j₂.val, a.get (m + i) = P j₂.val :=
    Finset.sum_range_add_sum_Ico (fun i => a.get (m + i)) hlt.le
  have hshift : ∑ i ∈ Finset.Ico j₁.val j₂.val, a.get (m + i) = s.sum a.get := by
    simpa [s, add_comm] using Finset.sum_Ico_add (fun i => a.get i) j₁.val j₂.val m
  have hdiv : d ∣ P j₂.val - P j₁.val := (Nat.modEq_iff_dvd' (by omega)).mp hmod
  rwa [← hsplit, Nat.add_sub_cancel_left, hshift] at hdiv

/-- Any tail of a stream with `0 ∉ Hindman.FS a` contains a nonempty finite sum greater than `k`
and divisible by `d`. -/
lemma exists_large_block_dvd {a : Stream' ℕ} (ha : 0 ∉ Hindman.FS a) {d : ℕ} (hd : 0 < d) :
    ∀ k m : ℕ, ∃ s : Finset ℕ, s.Nonempty ∧ (∀ i ∈ s, m ≤ i) ∧ k < s.sum a.get ∧ d ∣ s.sum a.get := by
  intro k
  induction k with
  | zero =>
    intro m
    obtain ⟨s, hne, hm, hdiv⟩ := exists_block_dvd (a := a) hd m
    have hpos : 0 < s.sum a.get := Nat.pos_of_ne_zero fun hz =>
      ha (hz ▸ Hindman.FS.finsetSum a s hne)
    exact ⟨s, hne, hm, hpos, hdiv⟩
  | succ k ih =>
    intro m
    obtain ⟨s₁, hne₁, hm₁, hdiv₁⟩ := exists_block_dvd (a := a) hd m
    have hpos₁ : 0 < s₁.sum a.get := Nat.pos_of_ne_zero fun hz =>
      ha (hz ▸ Hindman.FS.finsetSum a s₁ hne₁)
    obtain ⟨s₂, hne₂, hm₂, hgt₂, hdiv₂⟩ := ih (s₁.sup id + 1)
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ => by
      have h1 : i ≤ s₁.sup id := Finset.le_sup (f := id) hi₁
      have h2 : s₁.sup id + 1 ≤ i := hm₂ i hi₂
      omega
    refine ⟨s₁ ∪ s₂, hne₁.mono Finset.subset_union_left, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · exact hm₁ i hi₁
      · have h2 := hm₂ i hi₂
        obtain ⟨j, hj⟩ := hne₁
        have hjm := hm₁ j hj
        have hjs : j ≤ s₁.sup id := Finset.le_sup (f := id) hj
        omega
    · change k + 1 < ∑ i ∈ s₁ ∪ s₂, a.get i
      rw [Finset.sum_union hdisj]
      change k + 1 < s₁.sum a.get + s₂.sum a.get
      omega
    · rw [Finset.sum_union hdisj]
      exact dvd_add hdiv₁ hdiv₂

/-- Tail finite sums exceeding `m` and divisible by `m!`. -/
def E (a : Stream' ℕ) (m : ℕ) : Set ℕ :=
  {v | v ∈ Hindman.FS (a.drop m) ∧ m < v ∧ m.factorial ∣ v}

lemma E_nonempty {a : Stream' ℕ} (ha : 0 ∉ Hindman.FS a) (m : ℕ) : (E a m).Nonempty := by
  obtain ⟨s, hne, hm, hgt, hdiv⟩ := exists_large_block_dvd ha (Nat.factorial_pos m) m m
  let t : Finset ℕ := s.image (fun i => i - m)
  have ht : t.Nonempty := hne.image _
  have hsum : t.sum (a.drop m).get = s.sum a.get := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Stream'.get_drop, add_comm, Nat.sub_add_cancel (hm i hi)]
    · intro i hi j hj hij
      have h1 := hm i hi
      have h2 := hm j hj
      dsimp at hij
      omega
  refine ⟨s.sum a.get, ?_, hgt, hdiv⟩
  rw [← hsum]
  exact Hindman.FS.finsetSum (a.drop m) t ht

lemma exists_idempotent_tail_factorial {a : Stream' ℕ} (ha : 0 ∉ Hindman.FS a) :
    ∃ U : Ultrafilter ℕ,
      (∀ p : ℕ → Prop, ((∀ᶠ x in U, p x) ↔ ∀ᶠ x in U, ∀ᶠ y in U, p (x + y))) ∧
      (∀ m : ℕ, E a m ∈ U) := by
  let _ : Add (Ultrafilter ℕ) := Ultrafilter.add
  let _ : AddSemigroup (Ultrafilter ℕ) := Ultrafilter.addSemigroup
  let S : Set (Ultrafilter ℕ) := ⋂ m : ℕ, {U | E a m ∈ U}
  have hcont : ∀ V : Ultrafilter ℕ, Continuous (· + V) := Ultrafilter.continuous_add_left
  have hS_ne : S.Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro m U hU
      refine Filter.mem_of_superset hU fun v hv => ?_
      obtain ⟨hfs, hgt, hdiv⟩ := hv
      refine ⟨?_, by omega, (Nat.factorial_dvd_factorial (Nat.le_succ m)).trans hdiv⟩
      have htail : a.drop (m + 1) = (a.drop m).tail := by
        ext i; simp [Stream'.get_drop, add_comm]
      rw [htail] at hfs
      exact Hindman.FS.tail _ _ hfs
    · intro m
      obtain ⟨v, hv⟩ := E_nonempty ha m
      exact ⟨pure v, mem_pure.mpr hv⟩
    · exact (ultrafilter_isClosed_basic _).isCompact
    · intro m
      exact ultrafilter_isClosed_basic _
  have hS_comp : IsCompact S :=
    IsClosed.isCompact (isClosed_iInter fun _ => ultrafilter_isClosed_basic _)
  have hS_mul : ∀ U ∈ S, ∀ V ∈ S, U + V ∈ S := by
    intro U hU V hV
    rw [Set.mem_iInter] at hU hV ⊢
    intro m
    show ∀ᶠ z in ↑(U + V), z ∈ E a m
    rw [Ultrafilter.eventually_add]
    filter_upwards [hU m] with x hx
    obtain ⟨hxfs, hxgt, hxdiv⟩ := hx
    obtain ⟨n, hn⟩ := Hindman.FS.add hxfs
    filter_upwards [hV (n + m)] with y hy
    obtain ⟨hyfs, -, hydiv⟩ := hy
    refine ⟨?_, by omega, dvd_add hxdiv
      ((Nat.factorial_dvd_factorial (Nat.le_add_left m n)).trans hydiv)⟩
    apply hn
    simpa only [Stream'.drop_drop, add_comm] using hyfs
  obtain ⟨U, hUS, hUidem⟩ :=
    exists_idempotent_in_compact_add_subsemigroup hcont S hS_ne hS_comp hS_mul
  refine ⟨U, ?_, fun m => Set.mem_iInter.mp hUS m⟩
  intro p
  rw [← Ultrafilter.eventually_add, hUidem]

lemma exists_mem_of_biUnion_mem {α : Type*} {U : Ultrafilter ℕ} {B : Finset α}
    {f : α → Set ℕ} (h : (⋃ i ∈ B, f i) ∈ U) : ∃ i ∈ B, f i ∈ U := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at h
    exact (U.neBot.ne (Filter.empty_mem_iff_bot.mp h)).elim
  | @insert a B ha ih =>
    rw [Finset.set_biUnion_insert] at h
    rcases Ultrafilter.union_mem_iff.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a B, h1⟩
    · obtain ⟨i, hi, hfi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

theorem main : OMA.R_Erdos51_erdos_51_R3.H1 := by
  intro I B b a ha P hcover
  obtain ⟨U, hUidem, hUE⟩ := exists_idempotent_tail_factorial ha
  have hFS : Hindman.FS a ∈ U := Filter.mem_of_superset (hUE 0) fun v hv => by
    simpa only [Stream'.drop_zero] using hv.1
  have hcovU : (⋃ i ∈ B, {x ∈ Hindman.FS a | ∃ L, P i x L ∧ L.card ≤ b}) ∈ U :=
    Filter.mem_of_superset hFS fun x hx => by
      obtain ⟨i, hi, L, hP, hcard⟩ := hcover x hx
      exact Set.mem_biUnion hi ⟨hx, L, hP, hcard⟩
  obtain ⟨i, hiB, hA0⟩ := exists_mem_of_biUnion_mem hcovU
  let A₀ : Set ℕ := {x ∈ Hindman.FS a | ∃ L, P i x L ∧ L.card ≤ b}
  let L : ℕ → Finset ℕ := fun x =>
    if hx : ∃ L, P i x L ∧ L.card ≤ b then hx.choose else ∅
  have hL_spec : ∀ x ∈ A₀, P i x (L x) ∧ (L x).card ≤ b := fun x hx => by
    dsimp only [L]
    rw [dif_pos hx.2]
    exact hx.2.choose_spec
  let star (s : Set ℕ) : Set ℕ := {x ∈ s | ∀ᶠ y in U, x + y ∈ s}
  have star_mem : ∀ {s : Set ℕ}, s ∈ U → star s ∈ U := fun hs =>
    Filter.inter_mem hs ((hUidem _).mp hs)
  have star_shift : ∀ {s : Set ℕ} {x : ℕ}, x ∈ star s → ∀ᶠ y in U, x + y ∈ star s := by
    intro s x hx
    have h1 : ∀ᶠ y in U, x + y ∈ s := hx.2
    have h2 : ∀ᶠ y in U, ∀ᶠ z in U, (x + y) + z ∈ s := by
      have := (hUidem (fun w => x + w ∈ s)).mp h1
      simpa only [add_assoc] using this
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  let Cset (x : ℕ) : Set ℕ := {q : ℕ | ∀ᶠ y in U, q ∈ L (x + y)}
  have hC_fin : ∀ {x : ℕ}, (∀ᶠ y in U, x + y ∈ A₀) → (Cset x).Finite := by
    intro x hx
    by_contra hinf
    obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (b + 1)
    have hTall : ∀ᶠ y in U, x + y ∈ A₀ ∧ ∀ q ∈ T, q ∈ L (x + y) := by
      filter_upwards [hx, (Filter.eventually_all_finset T).mpr fun q hq => hTsub hq] with y hy hq
      exact ⟨hy, hq⟩
    obtain ⟨y, hyA, hyT⟩ := hTall.exists
    have hle : T.card ≤ (L (x + y)).card := Finset.card_le_card fun q hq => hyT q hq
    have hb : (L (x + y)).card ≤ b := (hL_spec _ hyA).2
    omega
  let C (x : ℕ) : Finset ℕ := if h : (Cset x).Finite then h.toFinset else ∅
  have mem_C_iff : ∀ {x q : ℕ}, (∀ᶠ y in U, x + y ∈ A₀) → (q ∈ C x ↔ ∀ᶠ y in U, q ∈ L (x + y)) := by
    intro x q hx
    dsimp only [C]
    rw [dif_pos (hC_fin hx), Set.Finite.mem_toFinset]
    rfl
  have hC_card_le : ∀ {x : ℕ}, (∀ᶠ y in U, x + y ∈ A₀) → (C x).card ≤ b := by
    intro x hx
    have hTall : ∀ᶠ y in U, x + y ∈ A₀ ∧ ∀ q ∈ C x, q ∈ L (x + y) := by
      filter_upwards [hx, (Filter.eventually_all_finset (C x)).mpr
        fun q hq => (mem_C_iff hx).mp hq] with y hy hq
      exact ⟨hy, hq⟩
    obtain ⟨y, hyA, hyT⟩ := hTall.exists
    exact (Finset.card_le_card fun q hq => hyT q hq).trans (hL_spec _ hyA).2
  have hC_persist : ∀ {x : ℕ}, (∀ᶠ y in U, x + y ∈ A₀) → ∀ᶠ y in U, C x ⊆ C (x + y) := by
    intro x hx
    have h1 : ∀ᶠ y in U, ∀ᶠ z in U, (x + y) + z ∈ A₀ := by
      have := (hUidem (fun w => x + w ∈ A₀)).mp hx
      simpa only [add_assoc] using this
    have h2 : ∀ᶠ y in U, ∀ q ∈ C x, ∀ᶠ z in U, q ∈ L ((x + y) + z) := by
      refine (Filter.eventually_all_finset (C x)).mpr fun q hq => ?_
      have := (hUidem (fun w => q ∈ L (x + w))).mp ((mem_C_iff hx).mp hq)
      simpa only [add_assoc] using this
    filter_upwards [h1, h2] with y hy1 hy2 q hq
    exact (mem_C_iff hy1).mpr (hy2 q hq)
  have h0A0 : ∀ᶠ y in U, 0 + y ∈ A₀ := by
    have : ∀ᶠ y in U, y ∈ A₀ := hA0
    simpa only [zero_add] using this
  have hC0_sub : ∀ᶠ y in U, C 0 ⊆ C y := by simpa only [zero_add] using hC_persist h0A0
  have hAr_cov : (⋃ r ∈ Finset.range (b + 1), {x ∈ star A₀ | (C x).card = r}) ∈ U :=
    Filter.mem_of_superset (star_mem hA0) fun x hx =>
      Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le (hC_card_le hx.2))) ⟨hx, rfl⟩
  obtain ⟨r, -, hAr⟩ := exists_mem_of_biUnion_mem hAr_cov
  let A_r : Set ℕ := {x ∈ star A₀ | (C x).card = r}
  have hCL_sub : ∀ᶠ z in U, C z ⊆ L z := by
    have hdouble : ∀ᶠ x in U, ∀ᶠ y in U, C (x + y) ⊆ L (x + y) := by
      filter_upwards [star_mem hAr] with x hx
      have hCxL : ∀ᶠ y in U, C x ⊆ L (x + y) := by
        filter_upwards [(Filter.eventually_all_finset (C x)).mpr
          fun q hq => (mem_C_iff hx.1.1.2).mp hq] with y hy q hq
        exact hy q hq
      filter_upwards [hx.2, hC_persist hx.1.1.2, hCxL] with y hyAr hsub hLsub
      have heq : C (x + y) = C x :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hyAr.2, hx.1.2])).symm
      rwa [heq]
    exact (hUidem (fun z => C z ⊆ L z)).mpr hdouble
  let A₁ : Set ℕ := {z ∈ A_r | C 0 ⊆ C z ∧ C z ⊆ L z}
  have hA1 : A₁ ∈ U := Filter.inter_mem hAr (Filter.inter_mem hC0_sub hCL_sub)
  let A : Set ℕ := star A₁
  have hA : A ∈ U := star_mem hA1
  refine ⟨i, hiB, A, L, C, r, fun x hx => hx.1.1.1.1.1, ?_, ?_⟩
  · intro x hx
    exact ⟨(hL_spec x hx.1.1.1.1).1, hx.1.2.1, hx.1.2.2, hx.1.1.2⟩
  · intro F D hF N
    have hD0 : ∀ᶠ v in U, ∀ q ∈ D \ C 0, q ∉ L v :=
      (Filter.eventually_all_finset (D \ C 0)).mpr fun q hq => by
        have hnot : q ∉ C 0 := (Finset.mem_sdiff.mp hq).2
        have hn : ¬ ∀ᶠ v in U, q ∈ L v := by
          intro hall
          exact hnot ((mem_C_iff h0A0).mpr (by simpa only [zero_add] using hall))
        exact Ultrafilter.eventually_not.mpr hn
    have hFall : ∀ᶠ v in U, ∀ u ∈ F, u + v ∈ A ∧ C u ⊆ C (u + v) ∧ ∀ q ∈ D \ C u, q ∉ L (u + v) := by
      refine (Filter.eventually_all_finset F).mpr fun u hu => ?_
      have huA : u ∈ A := hF hu
      have huA0 : ∀ᶠ y in U, u + y ∈ A₀ := huA.1.1.1.2
      have hDu : ∀ᶠ v in U, ∀ q ∈ D \ C u, q ∉ L (u + v) :=
        (Filter.eventually_all_finset (D \ C u)).mpr fun q hq => by
          have hnot : q ∉ C u := (Finset.mem_sdiff.mp hq).2
          have hn : ¬ ∀ᶠ v in U, q ∈ L (u + v) := fun hall =>
            hnot ((mem_C_iff huA0).mpr hall)
          exact Ultrafilter.eventually_not.mpr hn
      filter_upwards [star_shift huA, hC_persist huA0, hDu] with v hvA hsub hvD
      exact ⟨hvA, hsub, hvD⟩
    have hall : ∀ᶠ v in U, v ∈ E a N ∧ v ∈ A ∧ (∀ q ∈ D \ C 0, q ∉ L v) ∧
        ∀ u ∈ F, u + v ∈ A ∧ C u ⊆ C (u + v) ∧ ∀ q ∈ D \ C u, q ∉ L (u + v) := by
      filter_upwards [hUE N, hA, hD0, hFall] with v hvE hvA hvD0 hvF
      exact ⟨hvE, hvA, hvD0, hvF⟩
    obtain ⟨v, hvE, hvA, hvD0, hvF⟩ := hall.exists
    refine ⟨v, hvE.2.1, hvE.2.2, hvA, ?_, ?_⟩
    · intro q hq
      obtain ⟨hqL, hqD⟩ := Finset.mem_inter.mp hq
      by_contra hnot
      exact hvD0 q (Finset.mem_sdiff.mpr ⟨hqD, hnot⟩) hqL
    · intro u hu
      obtain ⟨huvA, hsub, huvD⟩ := hvF u hu
      have huA : u ∈ A := hF hu
      have heq : C (u + v) = C u :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [huvA.1.1.2, huA.1.1.2])).symm
      refine ⟨huvA, heq, fun q hq => ?_⟩
      obtain ⟨hqL, hqD⟩ := Finset.mem_inter.mp hq
      by_contra hnot
      exact huvD q (Finset.mem_sdiff.mpr ⟨hqD, hnot⟩) hqL

end OMA.E51R3H1

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R3.H1 :=
  OMA.E51R3H1.main
