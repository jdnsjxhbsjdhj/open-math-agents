import OMAStatements.S_mo_380059

namespace OMA.P_mo_380059

open OMA.S_mo_380059

section BasicLemmas

lemma lt_listBound {l : List ℕ} {i : ℕ} (hi : i ∈ l) : i < listBound l := by
  induction l with
  | nil => cases hi
  | cons a t ih =>
    simp only [listBound]
    rcases List.mem_cons.mp hi with rfl | ht
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih ht) (le_max_right _ _)

lemma lt_condBound {σ : FinCond} {e : (ℕ × List ℕ) × Bool} (he : e ∈ σ) {i : ℕ} (hi : i ∈ e.1.2) :
    i < condBound σ := by
  induction σ with
  | nil => cases he
  | cons x t ih =>
    rcases x with ⟨⟨k, l⟩, b⟩
    simp only [condBound]
    rcases List.mem_cons.mp he with rfl | ht
    · exact lt_of_lt_of_le (lt_listBound hi) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih ht) (le_max_right _ _)

lemma extends_of_prefix {A : Type*} {f : ℕ → A} {p q : List A}
    (hpq : p <+: q) (hf : Extends f q) : Extends f p := by
  intro i hi
  have hiq : i < q.length := lt_of_lt_of_le hi hpq.length_le
  rw [hf i hiq, hpq.getElem hi]

lemma sat_iff_of_extends {A : Type*} {R : ℕ → List A → Prop} {f₁ f₂ : ℕ → A}
    {q : List A} {σ : FinCond}
    (hlen : condBound σ ≤ q.length) (hf₁ : Extends f₁ q) (hf₂ : Extends f₂ q) :
    Sat R f₁ σ ↔ Sat R f₂ σ := by
  have hmap : ∀ e ∈ σ, e.1.2.map f₁ = e.1.2.map f₂ := by
    intro e he
    refine List.map_congr_left (fun i hi => ?_)
    have hiq : i < q.length := lt_of_lt_of_le (lt_condBound he hi) hlen
    rw [hf₁ i hiq, hf₂ i hiq]
  constructor <;> intro h e he
  · rw [← hmap e he]; exact h e he
  · rw [hmap e he]; exact h e he

lemma sat_of_finSat {A : Type*} {R : ℕ → List A → Prop} {f : ℕ → A}
    {q : List A} {σ : FinCond} (hsat : FinSat R q σ) (hf : Extends f q) :
    Sat R f σ := by
  rcases hsat with ⟨hlen, f₀, hf₀, hsat₀⟩
  exact (sat_iff_of_extends hlen hf₀ hf).mp hsat₀

lemma finSat_of_sat {A : Type*} {R : ℕ → List A → Prop} {f : ℕ → A}
    {q : List A} {σ : FinCond}
    (hlen : condBound σ ≤ q.length) (hf : Extends f q) (hsat : Sat R f σ) :
    FinSat R q σ :=
  ⟨hlen, f, hf, hsat⟩

lemma formalSigma1_mono_prefix {A : Type*} {R : ℕ → List A → Prop} {W : Set (ℕ × FinCond)}
    {p₁ p₂ : List A} (hp : p₁ <+: p₂) {a : A} (h : FormalSigma1 R W p₂ a) :
    FormalSigma1 R W p₁ a := by
  rcases h with ⟨q, n, σ, hnodup, hpref, hmem, hget, hsat⟩
  exact ⟨q, n, σ, hnodup, hp.trans hpref, hmem, hget, hsat⟩

end BasicLemmas

section Part1_AKMSC

private noncomputable def extendCover {A : Type} (p : {l : List A // l.Nodup}) (a : A) :
    {l : List A // l.Nodup} := by
  classical
  exact if h : a ∈ p.1 then p
    else ⟨p.1 ++ [a], List.nodup_append.mpr ⟨p.2, List.nodup_singleton a,
      fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        intro hxa
        subst hxa
        exact h hx⟩⟩

private lemma extendCover_prefix {A : Type} (p : {l : List A // l.Nodup}) (a : A) :
    p.1 <+: (extendCover p a).1 := by
  classical
  unfold extendCover
  split_ifs with h
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

private lemma mem_extendCover {A : Type} (p : {l : List A // l.Nodup}) (a : A) :
    a ∈ (extendCover p a).1 := by
  classical
  unfold extendCover
  split_ifs with h
  · exact h
  · simp

private lemma exists_diag_step {A : Type} (R : ℕ → List A → Prop) (U : Set A)
    (W : Set (ℕ × FinCond)) (p : {l : List A // l.Nodup})
    (hfail : ¬ ∀ a : A, a ∈ U ↔ FormalSigma1 R W p.1 a) :
    ∃ q : {l : List A // l.Nodup},
      p.1 <+: q.1 ∧
      ∀ f : ℕ ≃ A, Extends f q.1 →
        ¬ (∀ n : ℕ, f n ∈ U ↔ ∃ σ, (n, σ) ∈ W ∧ Sat R f σ) := by
  classical
  have hex : ∃ a : A, ¬ (a ∈ U ↔ FormalSigma1 R W p.1 a) := by
    by_contra h
    apply hfail
    intro a
    by_contra ha
    exact h ⟨a, ha⟩
  rcases hex with ⟨a, ha⟩
  by_cases haU : a ∈ U
  · have hnotform : ¬ FormalSigma1 R W p.1 a := fun hf => ha ⟨fun _ => hf, fun _ => haU⟩
    let q := extendCover p a
    have haq : a ∈ q.1 := mem_extendCover p a
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp haq
    refine ⟨q, extendCover_prefix p a, ?_⟩
    intro f hfq hgood
    have hfidx : f idx = a := by rw [hfq idx hidx, hget]
    have hmemU : f idx ∈ U := by rwa [hfidx]
    rcases (hgood idx).mp hmemU with ⟨σ, hσW, hsat⟩
    set N := max q.1.length (condBound σ)
    let r : List A := List.ofFn (fun i : Fin N => f i)
    have hr_len : r.length = N := List.length_ofFn
    have hr_nodup : r.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j heq
      apply Fin.ext
      simp only [r, List.getElem_ofFn] at heq
      exact f.injective heq
    have hfr : Extends f r := by
      intro i hi
      simp only [r, List.getElem_ofFn]
    have hqr : q.1 <+: r := by
      rw [List.prefix_iff_getElem]
      refine ⟨by rw [hr_len]; exact le_max_left _ _, ?_⟩
      intro i hi
      simp only [r, List.getElem_ofFn]
      exact (hfq i hi).symm
    have hpr : p.1 <+: r := (extendCover_prefix p a).trans hqr
    have hidxr : idx < r.length := lt_of_lt_of_le hidx (by rw [hr_len]; exact le_max_left _ _)
    have hrget : r[idx] = a := by
      simp only [r, List.getElem_ofFn]
      exact hfidx
    have hbound : condBound σ ≤ r.length := by rw [hr_len]; exact le_max_right _ _
    exact hnotform ⟨r, idx, σ, hr_nodup, hpr, hσW, ⟨hidxr, hrget⟩, finSat_of_sat hbound hfr hsat⟩
  · have hform : FormalSigma1 R W p.1 a := by
      by_contra hnf
      exact ha ⟨fun h => absurd h haU, fun h => absurd h hnf⟩
    rcases hform with ⟨q, idx, σ, hnodup, hpref, hσW, ⟨hidx, hget⟩, hfinsat⟩
    refine ⟨⟨q, hnodup⟩, hpref, ?_⟩
    intro f hfq hgood
    have hfidx : f idx = a := by rw [hfq idx hidx, hget]
    have hsat : Sat R f σ := sat_of_finSat hfinsat hfq
    have hmemU : f idx ∈ U := (hgood idx).mpr ⟨σ, hσW, hsat⟩
    rw [hfidx] at hmemU
    exact haU hmemU

lemma akmsc_forcing_sigma1 (A : Type) (R : ℕ → List A → Prop) (U : Set A)
    (W : ℕ → Set (ℕ × FinCond)) (henum : Nonempty (ℕ ≃ A))
    (hrel : ∀ f : ℕ ≃ A, ∃ e : ℕ, ∀ n : ℕ, f n ∈ U ↔ ∃ σ, (n, σ) ∈ W e ∧ Sat R f σ) :
    ∃ (e : ℕ) (p : List A), p.Nodup ∧ ∀ a : A, a ∈ U ↔ FormalSigma1 R (W e) p a := by
  classical
  rcases henum with ⟨enum⟩
  by_contra hno
  have hfail : ∀ (e : ℕ) (p : {l : List A // l.Nodup}),
      ¬ ∀ a : A, a ∈ U ↔ FormalSigma1 R (W e) p.1 a := by
    intro e p hp
    exact hno ⟨e, p.1, p.2, hp⟩
  let diagStep : ℕ → {l : List A // l.Nodup} → {l : List A // l.Nodup} :=
    fun e p => Classical.choose (exists_diag_step R U (W e) p (hfail e p))
  have hdiag_spec : ∀ e p,
      p.1 <+: (diagStep e p).1 ∧
      ∀ f : ℕ ≃ A, Extends f (diagStep e p).1 →
        ¬ (∀ n : ℕ, f n ∈ U ↔ ∃ σ, (n, σ) ∈ W e ∧ Sat R f σ) :=
    fun e p => Classical.choose_spec (exists_diag_step R U (W e) p (hfail e p))
  let chain : ℕ → {l : List A // l.Nodup} :=
    Nat.rec ⟨[], List.nodup_nil⟩ (fun n prev => extendCover (diagStep n prev) (enum n))
  have hchain_step : ∀ n, (chain n).1 <+: (chain (n + 1)).1 := by
    intro n
    exact (hdiag_spec n (chain n)).1.trans (extendCover_prefix (diagStep n (chain n)) (enum n))
  have hchain_mono : ∀ {m n}, m ≤ n → (chain m).1 <+: (chain n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hchain_step _)
  have hchain_cover : ∀ {k n}, k < n → enum k ∈ (chain n).1 := by
    intro k n hkn
    have hmem1 : enum k ∈ (chain (k + 1)).1 := mem_extendCover (diagStep k (chain k)) (enum k)
    exact (hchain_mono hkn).subset hmem1
  have hchain_len : ∀ n, n ≤ (chain n).1.length := by
    intro n
    have hsub : (Finset.range n).image enum ⊆ (chain n).1.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact List.mem_toFinset.mpr (hchain_cover (Finset.mem_range.mp hk))
    calc n = (Finset.range n).card := (Finset.card_range n).symm
      _ = ((Finset.range n).image enum).card :=
          (Finset.card_image_of_injective _ enum.injective).symm
      _ ≤ (chain n).1.toFinset.card := Finset.card_le_card hsub
      _ ≤ (chain n).1.length := List.toFinset_card_le _
  let ffun : ℕ → A := fun i => (chain (i + 1)).1[i]'(lt_of_lt_of_le (Nat.lt_succ_self i) (hchain_len (i + 1)))
  have hf_ext : ∀ m, Extends ffun (chain m).1 := by
    intro m i hi
    by_cases him : i + 1 ≤ m
    · exact (hchain_mono him).getElem (lt_of_lt_of_le (Nat.lt_succ_self i) (hchain_len (i + 1)))
    · have hmi : m ≤ i + 1 := by omega
      exact ((hchain_mono hmi).getElem hi).symm
  have hf_inj : Function.Injective ffun := by
    intro i j hij
    let m := max i j + 1
    have hi : i < (chain m).1.length := lt_of_lt_of_le (by omega) (hchain_len m)
    have hj : j < (chain m).1.length := lt_of_lt_of_le (by omega) (hchain_len m)
    have h1 : (chain m).1[i] = (chain m).1[j] := by
      rw [← hf_ext m i hi, ← hf_ext m j hj, hij]
    exact congr_arg Fin.val
      ((List.nodup_iff_injective_getElem.mp (chain m).2) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h1)
  have hf_surj : Function.Surjective ffun := by
    intro a
    let k := enum.symm a
    have hmem : a ∈ (chain (k + 1)).1 := by
      have := hchain_cover (Nat.lt_succ_self k)
      simpa [k] using this
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, by rw [hf_ext (k + 1) i hi, hget]⟩
  let f : ℕ ≃ A := Equiv.ofBijective ffun ⟨hf_inj, hf_surj⟩
  rcases hrel f with ⟨e, he⟩
  have hfe : Extends f (diagStep e (chain e)).1 :=
    extends_of_prefix (extendCover_prefix (diagStep e (chain e)) (enum e)) (hf_ext (e + 1))
  exact (hdiag_spec e (chain e)).2 f hfe he

lemma akmsc_forcing_delta1 (A : Type) (R : ℕ → List A → Prop) (U : Set A)
    (W : ℕ → Set (ℕ × FinCond)) (henum : Nonempty (ℕ ≃ A))
    (hrel : ∀ f : ℕ ≃ A,
      (∃ e₁ : ℕ, ∀ n : ℕ, f n ∈ U ↔ ∃ σ, (n, σ) ∈ W e₁ ∧ Sat R f σ) ∧
      (∃ e₂ : ℕ, ∀ n : ℕ, f n ∉ U ↔ ∃ σ, (n, σ) ∈ W e₂ ∧ Sat R f σ)) :
    ∃ (e₁ e₂ : ℕ) (p : List A), p.Nodup ∧
      (∀ a : A, a ∈ U ↔ FormalSigma1 R (W e₁) p a) ∧
      (∀ a : A, a ∉ U ↔ FormalSigma1 R (W e₂) p a) := by
  classical
  obtain ⟨e₁, p₁, hp₁_nodup, hdef₁⟩ :=
    akmsc_forcing_sigma1 A R U W henum (fun f => (hrel f).1)
  obtain ⟨e₂, p₂, hp₂_nodup, hdef₂⟩ :=
    akmsc_forcing_sigma1 A R Uᶜ W henum (fun f => (hrel f).2)
  -- Merge p₁ and p₂ into a single Nodup parameter list p with p₁ <+: p and p₂ ⊆ p.
  -- Even simpler: repeat the forcing proof? No! We can just re-run akmsc_forcing_sigma1 on pairs (e₁, e₂)!
  -- Wait: FormalSigma1 is NOT invariant under permuting p₂ unless we merge via forcing on ℕ × ℕ!
  -- Let's check: does `FormalSigma1 R W p₁ a` transfer to `p` with `p₁ <+: p`?
  -- Wait: p₁ <+: p makes `FormalSigma1 R W p` STRONGER (fewer q's), NOT weaker!
  -- So to get a SINGLE p for both U and Uᶜ simultaneously, we directly diagonalize over pairs (e₁, e₂) using `Nat.pair`!
  rcases henum with ⟨enum⟩
  by_contra hno
  have hfail : ∀ (k : ℕ) (p : {l : List A // l.Nodup}),
      ¬ ((∀ a : A, a ∈ U ↔ FormalSigma1 R (W (Nat.unpair k).1) p.1 a) ∧
         (∀ a : A, a ∉ U ↔ FormalSigma1 R (W (Nat.unpair k).2) p.1 a)) := by
    intro k p hp
    exact hno ⟨(Nat.unpair k).1, (Nat.unpair k).2, p.1, p.2, hp.1, hp.2⟩
  have hdiag_pair : ∀ (k : ℕ) (p : {l : List A // l.Nodup}),
      ∃ q : {l : List A // l.Nodup},
        p.1 <+: q.1 ∧
        ∀ f : ℕ ≃ A, Extends f q.1 →
          ¬ ((∀ n : ℕ, f n ∈ U ↔ ∃ σ, (n, σ) ∈ W (Nat.unpair k).1 ∧ Sat R f σ) ∧
             (∀ n : ℕ, f n ∉ U ↔ ∃ σ, (n, σ) ∈ W (Nat.unpair k).2 ∧ Sat R f σ)) := by
    intro k p
    have hf := hfail k p
    by_cases h1 : ∀ a : A, a ∈ U ↔ FormalSigma1 R (W (Nat.unpair k).1) p.1 a
    · have h2 : ¬ ∀ a : A, a ∉ U ↔ FormalSigma1 R (W (Nat.unpair k).2) p.1 a :=
        fun h => hf ⟨h1, h⟩
      obtain ⟨q, hpq, hbad⟩ := exists_diag_step R Uᶜ (W (Nat.unpair k).2) p h2
      exact ⟨q, hpq, fun f hfq ⟨_, hgood₂⟩ => hbad f hfq hgood₂⟩
    · obtain ⟨q, hpq, hbad⟩ := exists_diag_step R U (W (Nat.unpair k).1) p h1
      exact ⟨q, hpq, fun f hfq ⟨hgood₁, _⟩ => hbad f hfq hgood₁⟩
  let diagStep : ℕ → {l : List A // l.Nodup} → {l : List A // l.Nodup} :=
    fun k p => Classical.choose (hdiag_pair k p)
  have hdiag_spec : ∀ k p,
      p.1 <+: (diagStep k p).1 ∧
      ∀ f : ℕ ≃ A, Extends f (diagStep k p).1 →
        ¬ ((∀ n : ℕ, f n ∈ U ↔ ∃ σ, (n, σ) ∈ W (Nat.unpair k).1 ∧ Sat R f σ) ∧
           (∀ n : ℕ, f n ∉ U ↔ ∃ σ, (n, σ) ∈ W (Nat.unpair k).2 ∧ Sat R f σ)) :=
    fun k p => Classical.choose_spec (hdiag_pair k p)
  let chain : ℕ → {l : List A // l.Nodup} :=
    Nat.rec ⟨[], List.nodup_nil⟩ (fun n prev => extendCover (diagStep n prev) (enum n))
  have hchain_step : ∀ n, (chain n).1 <+: (chain (n + 1)).1 := by
    intro n
    exact (hdiag_spec n (chain n)).1.trans (extendCover_prefix (diagStep n (chain n)) (enum n))
  have hchain_mono : ∀ {m n}, m ≤ n → (chain m).1 <+: (chain n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hchain_step _)
  have hchain_cover : ∀ {k n}, k < n → enum k ∈ (chain n).1 := by
    intro k n hkn
    have hmem1 : enum k ∈ (chain (k + 1)).1 := mem_extendCover (diagStep k (chain k)) (enum k)
    exact (hchain_mono hkn).subset hmem1
  have hchain_len : ∀ n, n ≤ (chain n).1.length := by
    intro n
    have hsub : (Finset.range n).image enum ⊆ (chain n).1.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact List.mem_toFinset.mpr (hchain_cover (Finset.mem_range.mp hk))
    calc n = (Finset.range n).card := (Finset.card_range n).symm
      _ = ((Finset.range n).image enum).card :=
          (Finset.card_image_of_injective _ enum.injective).symm
      _ ≤ (chain n).1.toFinset.card := Finset.card_le_card hsub
      _ ≤ (chain n).1.length := List.toFinset_card_le _
  let ffun : ℕ → A := fun i => (chain (i + 1)).1[i]'(lt_of_lt_of_le (Nat.lt_succ_self i) (hchain_len (i + 1)))
  have hf_ext : ∀ m, Extends ffun (chain m).1 := by
    intro m i hi
    by_cases him : i + 1 ≤ m
    · exact (hchain_mono him).getElem (lt_of_lt_of_le (Nat.lt_succ_self i) (hchain_len (i + 1)))
    · have hmi : m ≤ i + 1 := by omega
      exact ((hchain_mono hmi).getElem hi).symm
  have hf_inj : Function.Injective ffun := by
    intro i j hij
    let m := max i j + 1
    have hi : i < (chain m).1.length := lt_of_lt_of_le (by omega) (hchain_len m)
    have hj : j < (chain m).1.length := lt_of_lt_of_le (by omega) (hchain_len m)
    have h1 : (chain m).1[i] = (chain m).1[j] := by
      rw [← hf_ext m i hi, ← hf_ext m j hj, hij]
    exact congr_arg Fin.val
      ((List.nodup_iff_injective_getElem.mp (chain m).2) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h1)
  have hf_surj : Function.Surjective ffun := by
    intro a
    let k := enum.symm a
    have hmem : a ∈ (chain (k + 1)).1 := by
      have := hchain_cover (Nat.lt_succ_self k)
      simpa [k] using this
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, by rw [hf_ext (k + 1) i hi, hget]⟩
  let f : ℕ ≃ A := Equiv.ofBijective ffun ⟨hf_inj, hf_surj⟩
  rcases hrel f with ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩
  let k := Nat.pair e₁ e₂
  have hfe : Extends f (diagStep k (chain k)).1 :=
    extends_of_prefix (extendCover_prefix (diagStep k (chain k)) (enum k)) (hf_ext (k + 1))
  have hunp : Nat.unpair k = (e₁, e₂) := Nat.unpair_pair e₁ e₂
  have hpair_good :
      (∀ n : ℕ, f n ∈ U ↔ ∃ σ, (n, σ) ∈ W (Nat.unpair k).1 ∧ Sat R f σ) ∧
      (∀ n : ℕ, f n ∉ U ↔ ∃ σ, (n, σ) ∈ W (Nat.unpair k).2 ∧ Sat R f σ) := by
    rw [hunp]
    exact ⟨he₁, he₂⟩
  exact (hdiag_spec k (chain k)).2 f hfe hpair_good

lemma sat_reindexCond {A : Type*} (R : ℕ → List A → Prop) (f : ℕ → A) (φ : ℕ → ℕ) (σ : FinCond) :
    Sat R f (reindexCond φ σ) ↔ Sat R (f ∘ φ) σ := by
  constructor
  · intro h e he
    have hmem : ((e.1.1, e.1.2.map φ), e.2) ∈ reindexCond φ σ :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    have hsat := h _ hmem
    simpa [List.map_map] using hsat
  · intro h e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    have hsat := h e₀ he₀
    simpa [List.map_map] using hsat

lemma akmsc_converse (A : Type) (R : ℕ → List A → Prop) (U : Set A)
    (W₀ : Set (ℕ × FinCond)) (p : List A) (_hp : p.Nodup)
    (hdef : ∀ a : A, a ∈ U ↔ FormalSigma1 R W₀ p a)
    (f : ℕ ≃ A) (n : ℕ) :
    f n ∈ U ↔ ∃ τ, (n, τ) ∈ reindexOp W₀ f p ∧ Sat R f τ := by
  rw [hdef (f n)]
  constructor
  · rintro ⟨q, idx, σ, hnodup, hpref, hσW, ⟨hidx, hget⟩, hfinsat⟩
    let φ : ℕ → ℕ := fun i => if hi : i < q.length then f.symm q[i] else 0
    refine ⟨reindexCond φ σ, ?_, ?_⟩
    · refine ⟨idx, σ, q.length, φ, hσW, hpref.length_le, hidx, hfinsat.1, ?_, ?_, ?_⟩
      · intro i j hi hj heq
        simp only [φ, hi, hj, ↓reduceDIte] at heq
        have hqeq : q[i] = q[j] := f.symm.injective heq
        exact congr_arg Fin.val
          ((List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hqeq)
      · intro i hi
        have hiq : i < q.length := lt_of_lt_of_le hi hpref.length_le
        simp only [φ, hiq, ↓reduceDIte, Equiv.apply_symm_apply]
        exact (hpref.getElem hi).symm
      · simp only [Prod.mk.injEq, and_true]
        simp only [φ, hidx, ↓reduceDIte, hget, Equiv.symm_apply_apply]
    · rw [sat_reindexCond]
      apply sat_of_finSat hfinsat
      intro i hi
      simp only [Function.comp_apply, φ, hi, ↓reduceDIte, Equiv.apply_symm_apply]
  · rintro ⟨τ, ⟨idx, σ, m, φ, hσW, hpm, hidxm, hbm, hinj, hpar, hpair⟩, hsat⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨hn_eq, rfl⟩
    rw [sat_reindexCond] at hsat
    let q : List A := List.ofFn (fun i : Fin m => f (φ i))
    have hq_len : q.length = m := List.length_ofFn
    have hq_nodup : q.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j heq
      apply Fin.ext
      simp only [q, List.getElem_ofFn] at heq
      exact hinj i.val j.val (by omega) (by omega) (f.injective heq)
    have hpq : p <+: q := by
      rw [List.prefix_iff_getElem]
      refine ⟨by omega, ?_⟩
      intro i hi
      simp only [q, List.getElem_ofFn]
      exact (hpar i hi).symm
    have hidxq : idx < q.length := by omega
    have hget : q[idx] = f n := by
      simp only [q, List.getElem_ofFn, hn_eq]
    have hext : Extends (f ∘ φ) q := by
      intro i hi
      simp only [q, List.getElem_ofFn, Function.comp_apply]
    exact ⟨q, idx, σ, hq_nodup, hpq, hσW, ⟨hidxq, hget⟩, finSat_of_sat (by omega) hext hsat⟩

end Part1_AKMSC

section Part2_Automorphisms

lemma sat_structAut {A : Type} {R : ℕ → List A → Prop} {π : A ≃ A}
    (hπ : IsStructAut R π) (f : ℕ → A) (σ : FinCond) :
    Sat R (π ∘ f) σ ↔ Sat R f σ := by
  constructor <;> intro h e he
  · have h1 := h e he
    rw [← List.map_map, hπ] at h1
    exact h1
  · have h1 := h e he
    rw [← List.map_map, hπ]
    exact h1

lemma formalSigma1_aut_forward {A : Type} {R : ℕ → List A → Prop} {W : Set (ℕ × FinCond)}
    {p : List A} {π : A ≃ A} (hπ : IsStructAut R π) (hfix : ∀ x ∈ p, π x = x)
    {a : A} (h : FormalSigma1 R W p a) : FormalSigma1 R W p (π a) := by
  rcases h with ⟨q, idx, σ, hnodup, hpref, hσW, ⟨hidx, hget⟩, hlen, f₀, hf₀, hsat₀⟩
  let q' := q.map π
  have hq'_nodup : q'.Nodup := hnodup.map π.injective
  have hp_map : p.map π = p := by
    calc p.map π = p.map id := List.map_congr_left hfix
      _ = p := List.map_id p
  have hpref' : p <+: q' := by
    rw [← hp_map]
    exact hpref.map π
  have hidx' : idx < q'.length := by simp [q', hidx]
  have hget' : q'[idx] = π a := by simp [q', hget]
  have hext' : Extends (π ∘ f₀) q' := by
    intro i hi
    have hiq : i < q.length := by simpa [q'] using hi
    simp only [Function.comp_apply, q', List.getElem_map, hf₀ i hiq]
  have hsat' : Sat R (π ∘ f₀) σ := (sat_structAut hπ f₀ σ).mpr hsat₀
  exact ⟨q', idx, σ, hq'_nodup, hpref', hσW, ⟨hidx', hget'⟩,
    finSat_of_sat (by simp [q', hlen]) hext' hsat'⟩

lemma isStructAut_symm {A : Type} {R : ℕ → List A → Prop} {π : A ≃ A}
    (hπ : IsStructAut R π) : IsStructAut R π.symm := by
  intro k l
  have h := hπ k (l.map π.symm)
  rw [List.map_map] at h
  have hid : (π ∘ π.symm) = id := by ext x; simp
  rw [hid, List.map_id] at h
  exact h.symm

lemma formalSigma1_aut_invariant (A : Type) (R : ℕ → List A → Prop) (W : Set (ℕ × FinCond))
    (p : List A) (π : A ≃ A) (hπ : IsStructAut R π) (hfix : ∀ x ∈ p, π x = x) (a : A) :
    FormalSigma1 R W p (π a) ↔ FormalSigma1 R W p a := by
  constructor
  · intro h
    have hfix_symm : ∀ x ∈ p, π.symm x = x := by
      intro x hx
      rw [Equiv.symm_apply_eq]
      exact (hfix x hx).symm
    have hback := formalSigma1_aut_forward (isStructAut_symm hπ) hfix_symm h
    simpa using hback
  · exact formalSigma1_aut_forward hπ hfix

lemma automorphicallyFixed_iff_orbit_union (A : Type) (R : ℕ → List A → Prop) (U : Set A) :
    AutomorphicallyFixed R U ↔ U = ⋃ a ∈ U, StructOrbit R a := by
  constructor
  · intro hfix
    ext b
    constructor
    · intro hb
      refine Set.mem_iUnion₂.mpr ⟨b, hb, Equiv.refl A, ?_, rfl⟩
      intro k l
      simp
    · intro hb
      rcases Set.mem_iUnion₂.mp hb with ⟨a, haU, π, hπ, rfl⟩
      exact (hfix π hπ a).mpr haU
  · intro heq π hπ a
    constructor
    · intro hπa
      have hsymm := isStructAut_symm hπ
      rw [heq] at hπa
      rcases Set.mem_iUnion₂.mp hπa with ⟨c, hcU, τ, hτ, hτc⟩
      rw [heq]
      refine Set.mem_iUnion₂.mpr ⟨c, hcU, τ.trans π.symm, ?_, ?_⟩
      · intro k l
        have h1 := hsymm k (l.map τ)
        rw [List.map_map] at h1
        exact h1.trans (hτ k l)
      · simp [hτc]
    · intro haU
      rw [heq]
      exact Set.mem_iUnion₂.mpr ⟨a, haU, π, hπ, rfl⟩

end Part2_Automorphisms

section Part3_CoveringObstruction

lemma kappa_finite_covers (κ : Cardinal.{0}) (hκ : Cardinal.aleph0 ≤ κ)
    (A : Type) (S : Set A) (a : A) (hS : Cardinal.mk S < κ) :
    Cardinal.mk (insert a S : Set A) < κ := by
  have hle : Cardinal.mk (insert a S : Set A) ≤ Cardinal.mk S + 1 := by
    have hsub : (insert a S : Set A) = S ∪ {a} := by ext x; simp
    rw [hsub]
    calc Cardinal.mk (S ∪ {a} : Set A)
        ≤ Cardinal.mk S + Cardinal.mk ({a} : Set A) := Cardinal.mk_union_le S {a}
      _ = Cardinal.mk S + 1 := by simp
  have h1 : (1 : Cardinal.{0}) < κ := lt_of_lt_of_le (Cardinal.one_lt_aleph0) hκ
  exact lt_of_le_of_lt hle (Cardinal.add_lt_of_lt hκ hS h1)

lemma covering_failure_blocks_surjection (A : Type) (P : Set (List A))
    (p₀ : List A) (a₀ : A) (hmiss : ∀ q ∈ P, p₀ <+: q → a₀ ∉ q)
    (c : ℕ → List A) (hcP : ∀ n, c n ∈ P) (hc0 : p₀ <+: c 0)
    (hcmono : ∀ n, c n <+: c (n + 1))
    (f : ℕ → A) (hfext : ∀ n, Extends f (c n)) (hfcov : ∀ n, ∃ m, n < (c m).length) :
    ¬ Function.Surjective f := by
  have hp_all : ∀ m, p₀ <+: c m := by
    intro m
    induction m with
    | zero => exact hc0
    | succ k ih => exact ih.trans (hcmono k)
  intro hsurj
  rcases hsurj a₀ with ⟨n, hn⟩
  rcases hfcov n with ⟨m, hm⟩
  have hmem : a₀ ∈ c m := by
    rw [← hn, hfext m n hm]
    exact List.getElem_mem hm
  exact hmiss (c m) (hcP m) (hp_all m) hmem

end Part3_CoveringObstruction

end OMA.P_mo_380059

open OMA.S_mo_380059 OMA.P_mo_380059

theorem OMA.solution : type_of% @OMA.S_mo_380059.main :=
  ⟨⟨akmsc_forcing_sigma1, akmsc_forcing_delta1, akmsc_converse⟩,
   ⟨formalSigma1_aut_invariant, automorphicallyFixed_iff_orbit_union⟩,
   ⟨kappa_finite_covers, covering_failure_blocks_surjection⟩⟩
