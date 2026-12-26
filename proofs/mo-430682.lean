import OMAStatements.S_mo_430682
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_430682

/-- Definability over M without further parameters. -/
def D (M : Set ZFSet.{0}) (P : (ℕ → ZFSet.{0}) → Prop) : Prop :=
  ∃ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → (Sat M p v ↔ P v)

variable {M : Set ZFSet.{0}}

theorem D.congr {P Q : (ℕ → ZFSet.{0}) → Prop}
    (h : ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → (P v ↔ Q v)) (hP : D M P) : D M Q := by
  obtain ⟨p, hp⟩ := hP
  exact ⟨p, fun v hv => (hp v hv).trans (h v hv)⟩

theorem D.mem (i j : ℕ) : D M (fun v => v i ∈ v j) := ⟨.mem i j, fun _ _ => Iff.rfl⟩
theorem D.eq (i j : ℕ) : D M (fun v => v i = v j) := ⟨.eq i j, fun _ _ => Iff.rfl⟩

theorem D.not {P : (ℕ → ZFSet.{0}) → Prop} (hP : D M P) : D M (fun v => ¬ P v) := by
  obtain ⟨p, hp⟩ := hP
  exact ⟨.neg p, fun v hv => not_congr (hp v hv)⟩

theorem D.and {P Q : (ℕ → ZFSet.{0}) → Prop} (hP : D M P) (hQ : D M Q) :
    D M (fun v => P v ∧ Q v) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  exact ⟨.and p q, fun v hv => and_congr (hp v hv) (hq v hv)⟩

theorem D.imp {P Q : (ℕ → ZFSet.{0}) → Prop} (hP : D M P) (hQ : D M Q) :
    D M (fun v => P v → Q v) :=
  D.congr (fun v _ => by tauto) (D.not (D.and hP (D.not hQ)))

theorem D.or {P Q : (ℕ → ZFSet.{0}) → Prop} (hP : D M P) (hQ : D M Q) :
    D M (fun v => P v ∨ Q v) :=
  D.congr (fun v _ => by tauto) (D.not (D.and (D.not hP) (D.not hQ)))

theorem D.iff {P Q : (ℕ → ZFSet.{0}) → Prop} (hP : D M P) (hQ : D M Q) :
    D M (fun v => (P v ↔ Q v)) :=
  D.congr (fun v _ => by tauto) (D.and (D.imp hP hQ) (D.imp hQ hP))

theorem D.all {P : ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop}
    (h : D M (fun v => P (v 0) (fun n => v (n + 1)))) : D M (fun v => ∀ x ∈ M, P x v) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨.all p, fun v hv => forall_congr' fun x => forall_congr' fun hx => ?_⟩
  exact hp (cons x v) (fun n => by cases n; exacts [hx, hv _])

theorem D.ball (ht : ∀ x ∈ M, ∀ y ∈ x, y ∈ M) {P : ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (i : ℕ)
    (h : D M (fun v => P (v 0) (fun n => v (n + 1)))) : D M (fun v => ∀ x ∈ v i, P x v) := by
  refine D.congr (P := fun v => ∀ x ∈ M, x ∈ v i → P x v) (fun v hv => ?_)
    (D.all (P := fun x v => x ∈ v i → P x v) (D.imp (D.mem 0 (i + 1)) h))
  exact ⟨fun H x hx => H x (ht _ (hv i) _ hx) hx, fun H x _ hx => H x hx⟩

theorem D.bex (ht : ∀ x ∈ M, ∀ y ∈ x, y ∈ M) {P : ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (i : ℕ)
    (h : D M (fun v => P (v 0) (fun n => v (n + 1)))) : D M (fun v => ∃ x ∈ v i, P x v) :=
  D.congr (fun v _ => by push Not; rfl) (D.not (D.ball ht (P := fun x v => ¬ P x v) i (D.not h)))

theorem D.sub (ht : ∀ x ∈ M, ∀ y ∈ x, y ∈ M) (i j : ℕ) : D M (fun v => v i ⊆ v j) :=
  D.congr (P := fun v => ∀ x ∈ v i, x ∈ v j) (fun _ _ => Iff.rfl) (D.ball ht i (D.mem 0 (j + 1)))

theorem D.upair (ht : ∀ x ∈ M, ∀ y ∈ x, y ∈ M) (i j k : ℕ) :
    D M (fun v => v i = ({v j, v k} : ZFSet.{0})) := by
  refine D.congr (P := fun v => (v j ∈ v i ∧ v k ∈ v i) ∧ ∀ x ∈ v i, x = v j ∨ x = v k)
    (fun v _ => ?_) (((D.mem _ _).and (D.mem _ _)).and
      (D.ball ht i ((D.eq 0 (j + 1)).or (D.eq 0 (k + 1)))))
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    ext z
    rw [ZFSet.mem_pair]
    refine ⟨h3 z, ?_⟩
    rintro (rfl | rfl) <;> assumption
  · intro h
    rw [h]
    simp

theorem D.pairMem (ht : ∀ x ∈ M, ∀ y ∈ x, y ∈ M) (i j k : ℕ) :
    D M (fun v => ZFSet.pair (v i) (v j) ∈ v k) := by
  refine D.congr (P := fun v => ∃ p ∈ v k, ((∃ z ∈ p, z = ({v i, v i} : ZFSet.{0})) ∧
      (∃ z ∈ p, z = ({v i, v j} : ZFSet.{0}))) ∧
      ∀ z ∈ p, z = ({v i, v i} : ZFSet.{0}) ∨ z = ({v i, v j} : ZFSet.{0})) (fun v _ => ?_) ?_
  · have key : ∀ p : ZFSet.{0}, (((∃ z ∈ p, z = ({v i, v i} : ZFSet.{0})) ∧
      (∃ z ∈ p, z = ({v i, v j} : ZFSet.{0}))) ∧
      ∀ z ∈ p, z = ({v i, v i} : ZFSet.{0}) ∨ z = ({v i, v j} : ZFSet.{0})) ↔
        p = ZFSet.pair (v i) (v j) := by
      intro p
      have hs : ({v i, v i} : ZFSet.{0}) = {v i} := by ext; simp
      rw [hs]
      constructor
      · rintro ⟨⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩, h3⟩
        ext z
        rw [ZFSet.pair, ZFSet.mem_pair]
        refine ⟨h3 z, ?_⟩
        rintro (rfl | rfl) <;> assumption
      · rintro rfl
        simp [ZFSet.pair]
    simp only [key]
    simp
  · refine D.bex ht k (((D.bex ht 0 ?_).and (D.bex ht 0 ?_)).and (D.ball ht 0 (D.or ?_ ?_)))
    · exact D.upair ht 0 (i + 2) (i + 2)
    · exact D.upair ht 0 (i + 2) (j + 2)
    · exact D.upair ht 0 (i + 2) (i + 2)
    · exact D.upair ht 0 (i + 2) (j + 2)

theorem isOrd_iff (x : ZFSet.{0}) : IsOrd x ↔ x.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_mem_range_toZFSet]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem omega_mem_iff (a : Ordinal.{0}) : Ordinal.omega0.toZFSet ∈ a.toZFSet ↔
    ∃ w ∈ a.toZFSet, (∃ x ∈ w, x = x) ∧ ∀ x ∈ w, ∃ y ∈ w, x ∈ y := by
  constructor
  · intro h
    refine ⟨_, h, ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.2 Ordinal.omega0_pos, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    refine ⟨(Order.succ c).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 ?_,
      Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ c)⟩
    exact Ordinal.isSuccLimit_omega0.succ_lt hc
  · rintro ⟨w, hw, ⟨x, hx, -⟩, h⟩
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hw
    rw [Ordinal.toZFSet_mem_toZFSet_iff]
    refine lt_of_le_of_lt (Ordinal.omega0_le.2 fun n => le_of_lt ?_) hb
    induction n with
    | zero =>
      obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
      exact lt_of_le_of_lt (by simp) hc
    | succ n ih =>
      obtain ⟨y, hy, hny⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.2 ih)
      obtain ⟨d, hd, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
      refine lt_of_le_of_lt ?_ hd
      have := Order.succ_le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.1 hny)
      simpa using this

theorem D.ordOmega (ht : ∀ x ∈ M, ∀ y ∈ x, y ∈ M) (i : ℕ) :
    D M (fun v => IsOrd (v i) ∧ Ordinal.omega0.toZFSet ∈ v i) := by
  refine D.congr (P := fun v => ((∀ y ∈ v i, y ⊆ v i) ∧ ∀ y ∈ v i, ∀ z ∈ y, z ⊆ y) ∧
    ∃ w ∈ v i, (∃ x ∈ w, x = x) ∧ ∀ x ∈ w, ∃ y ∈ w, x ∈ y) (fun v _ => ?_) ?_
  · have h : ((∀ y ∈ v i, y ⊆ v i) ∧ ∀ y ∈ v i, ∀ z ∈ y, z ⊆ y) ↔ IsOrd (v i) := by
      rw [isOrd_iff, ZFSet.isOrdinal_iff_forall_mem_isTransitive]; rfl
    rw [h]
    refine and_congr_right ?_
    rintro ⟨a, ha⟩
    rw [ha]
    exact (omega_mem_iff a).symm
  · refine ((D.ball ht i (D.sub ht 0 (i + 1))).and
      (D.ball ht i (D.ball ht 0 (D.sub ht 0 1)))).and
      (D.bex ht i ((D.bex ht 0 (D.eq 0 0)).and (D.ball ht 0 (D.bex ht 1 (D.mem 1 0)))))

theorem D.meas (hz : InnerZF M) (i : ℕ) : D M (fun v => Meas M (v i)) := by
  have ht := hz.trans
  unfold Meas
  refine D.congr (fun v _ => and_assoc) ((D.ordOmega ht i).and ?_)
  have hex : ∀ {P : ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop},
      D M (fun v => P (v 0) (fun n => v (n + 1))) → D M (fun v => ∃ x ∈ M, P x v) := fun {P} h =>
    D.congr (fun v _ => by push Not; rfl) (D.not (D.all (P := fun x v => ¬ P x v) (D.not h)))
  refine hex (D.and ?_ (D.and ?_ (D.and ?_ (D.and ?_ ?_))))
  · exact D.ball ht 0 (D.sub ht 0 (i + 2))
  · exact D.all ((D.sub ht 0 (i + 2)).imp ((D.mem 0 1).iff
      (D.not (D.bex ht 1 (D.ball ht (i + 3) ((D.mem 0 1).iff (D.not (D.mem 0 2))))))))
  · exact D.ball ht 0 (D.all ((D.sub ht 1 0).imp ((D.sub ht 0 (i + 3)).imp (D.mem 0 2))))
  · exact D.ball ht (i + 1) (D.ball ht 1 (D.bex ht 0 (D.not (D.eq 0 2))))
  · refine D.ball ht (i + 1) (D.all (D.imp ?_ ?_))
    · exact D.ball ht 1 (D.bex ht 3 (D.ball ht 0 (D.pairMem ht 2 0 3)))
    · exact D.bex ht 2 (D.ball ht 0 (D.ball ht 3 (D.pairMem ht 0 1 3)))

theorem inner_of (A : Set ZFSet.{0}) (r : ZFSet.{0}) (N : Set ZFSet.{0}) (j : ZFSet.{0} → ZFSet.{0})
    (hN : InnerZF N) (ho : ∀ a : Ordinal.{0}, a.toZFSet ∈ N) (hr : r ∈ N)
    (hj : Emb A (L A r) N j) : Inner A r N := by
  refine ⟨hN, ho, hr, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hj.cofinal x hx
  have hb : ZFSet.sep (fun z => z ∈ A) y ∈ L A r := by
    intro K hK
    obtain ⟨b, hb, h⟩ := hK.amen y (hy K hK)
    have : ZFSet.sep (fun z => z ∈ A) y = b := by
      ext z; rw [ZFSet.mem_sep, h]
    rwa [this]
  have h := hj.resp y hy _ hb (fun z => ZFSet.mem_sep)
  obtain ⟨c, hc, h'⟩ := hN.sep (.mem 0 1) (fun _ => j (ZFSet.sep (fun z => z ∈ A) y))
    (fun _ => hj.maps _ hb) x hx
  refine ⟨c, hc, fun z => (h' z).trans (and_congr_right fun hz => ?_)⟩
  exact (h z).trans (and_iff_right (hxy hz))

end OMA_Helpers

open OMA.S_mo_430682 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_430682.main := by
  intro A r N j hN ho hr hNL hj
  have hI := inner_of A r N j hN ho hr hj
  have hE : N = L A r := Set.Subset.antisymm hNL (fun x hx => hx N hI)
  refine ⟨hE, fun k hk => ?_⟩
  rw [← hE] at hj hk
  obtain ⟨hkN, hkm, hkl⟩ := hk
  have hD : D N (fun v => Meas N (v 0) ∧ ∀ b ∈ v 0, ¬ Meas N b) :=
    (D.meas hN 0).and (D.ball hN.trans 0 (D.not (D.meas hN 0)))
  obtain ⟨p, hp⟩ := hD
  have h1 := (hp (fun _ => k) (fun _ => hkN)).2 ⟨hkm, hkl⟩
  have h2 := (hp (fun _ => j k) (fun _ => hj.maps k hkN)).1
    ((hj.elem p (fun _ => k) (fun _ => hkN)).1 h1)
  obtain ⟨h3, h4⟩ := h2
  rcases ((isOrd_iff _).1 h3.1).mem_trichotomous ((isOrd_iff _).1 hkm.1) with h | h | h
  · exact absurd h3 (hkl _ h)
  · exact h
  · exact absurd hkm (h4 _ h)
