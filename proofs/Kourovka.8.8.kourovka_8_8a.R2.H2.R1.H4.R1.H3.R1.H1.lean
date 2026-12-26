import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
import Mathlib

/-! Adding one ordinary generator preserves the linear relative area bound. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H1
open Monoid.Coprod

private def signed {W A : Type} [Group W] (a : A → W) (z : A × Bool) : W :=
  cond z.2 (a z.1) (a z.1)⁻¹

private def word {W A : Type} [Group W] (a : A → W) (l : List (A × Bool)) : W :=
  (l.map (signed a)).prod

private theorem word_append {W A : Type} [Group W] (a : A → W) (u v : List (A × Bool)) :
    word a (u ++ v) = word a u * word a v := by
  simp [word, List.prod_append]

private def inverseWord {A : Type} (l : List (A × Bool)) :=
  l.reverse.map fun z => (z.1, !z.2)

private theorem word_inverse {W A : Type} [Group W] (a : A → W) (l : List (A × Bool)) :
    word a (inverseWord l) = (word a l)⁻¹ := by
  induction l with
  | nil => simp [inverseWord, word]
  | cons z l ih =>
    rcases z with ⟨v, b⟩
    have he : inverseWord ((v, b) :: l) = inverseWord l ++ [(v, !b)] := by
      simp [inverseWord]
    rw [he, word_append, ih]
    cases b <;> simp [word, signed, mul_inv_rev]

private def products {W : Type} [Group W] (L : List (W × W)) : W :=
  (L.map fun (u, r) => u * r * u⁻¹).prod

private def Fills {W : Type} [Group W] (R : Set W) (n : ℕ) (w : W) : Prop :=
  ∃ L : List (W × W), L.length ≤ n ∧
    (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧ w = products L

private def area {W G A : Type} [Group W] [Group G] (p : W →* G) (a : A → W) : Prop :=
  ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
    ∀ l : List (A × Bool), p (word a l) = 1 → Fills R (C * l.length) (word a l)

private theorem Fills.one {W : Type} [Group W] (R : Set W) (n : ℕ) : Fills R n (1 : W) :=
  ⟨[], Nat.zero_le _, by simp, rfl⟩

private theorem Fills.single {W : Type} [Group W] {R : Set W} (u r : W)
    (hr : r ∈ R ∨ r⁻¹ ∈ R) : Fills R 1 (u * r * u⁻¹) :=
  ⟨[(u, r)], by simp, by simpa using hr, by simp [products]⟩

private theorem Fills.replacement {W : Type} [Group W] (u v : W) (sign : Bool) :
    Fills {u * v⁻¹} 1 (cond sign u u⁻¹ * (cond sign v v⁻¹)⁻¹) := by
  cases sign
  · have hm : ((u * v⁻¹)⁻¹)⁻¹ ∈ ({u * v⁻¹} : Set W) := by simp
    have hh := Fills.single u⁻¹ (u * v⁻¹)⁻¹ (Or.inr hm)
    have eq : u⁻¹ * (u * v⁻¹)⁻¹ * (u⁻¹)⁻¹ = u⁻¹ * v := by group
    rw [eq] at hh
    simpa using hh
  · simpa using Fills.single (R := ({u * v⁻¹} : Set W)) 1 (u * v⁻¹) (Or.inl rfl)

private theorem Fills.mul {W : Type} [Group W] {R : Set W} {m n : ℕ} {v w : W}
    (hv : Fills R m v) (hw : Fills R n w) : Fills R (m + n) (v * w) := by
  obtain ⟨L, hL, hR, rfl⟩ := hv
  obtain ⟨M, hM, hS, rfl⟩ := hw
  refine ⟨L ++ M, by simpa using Nat.add_le_add hL hM, ?_, ?_⟩
  · intro q hq
    exact (List.mem_append.mp hq).elim (hR q) (hS q)
  · simp [products, List.prod_append]

private theorem products_conj {W : Type} [Group W] (u : W) (L : List (W × W)) :
    products (L.map fun (v, r) => (u * v, r)) = u * products L * u⁻¹ := by
  induction L with
  | nil => simp [products]
  | cons q L ih =>
    rcases q with ⟨v, r⟩
    change (u * v * r * (u * v)⁻¹) * products (L.map fun (v, r) => (u * v, r)) =
      u * ((v * r * v⁻¹) * products L) * u⁻¹
    rw [ih]
    group

private theorem Fills.conj {W : Type} [Group W] {R : Set W} {n : ℕ} {w : W}
    (hw : Fills R n w) (u : W) : Fills R n (u * w * u⁻¹) := by
  obtain ⟨L, hL, hR, rfl⟩ := hw
  refine ⟨L.map (fun (v, r) => (u * v, r)), by simpa using hL, ?_, (products_conj u L).symm⟩
  rintro _ h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact hR q hq

private theorem Fills.map {U W : Type} [Group U] [Group W] {R : Set U} {S : Set W}
    {n : ℕ} {w : U} (hw : Fills R n w) (i : U →* W) (hi : i '' R ⊆ S) :
    Fills S n (i w) := by
  obtain ⟨L, hL, hR, rfl⟩ := hw
  refine ⟨L.map (fun (u, r) => (i u, i r)), by simpa using hL, ?_, ?_⟩
  · rintro _ h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    rcases hR q hq with h | h
    · exact Or.inl (hi ⟨q.2, h, rfl⟩)
    · exact Or.inr (hi ⟨q.2⁻¹, h, map_inv i q.2⟩)
  · simp only [products, map_list_prod, List.map_map, Function.comp_def, map_mul, map_inv]

-- Replace each letter by a bounded old word and account for each replacement by one conjugate.
private theorem extend_area {U W G A B : Type} [Group U] [Group W] [Group G]
    {p : U →* G} {q : W →* G} {a : A → U} {b : B → W}
    (i : U →* W) (hi : q.comp i = p) (d : W) (hd : q d = 1)
    (s : B × Bool → List (A × Bool)) (K : ℕ)
    (hlen : ∀ z, (s z).length ≤ K)
    (hstep : ∀ z, Fills {d} 1 (signed b z * (i (word a (s z)))⁻¹))
    (h : area p a) : area q b := by
  obtain ⟨R, C, hp, hR, hpR, hfill⟩ := h
  have hcomm (u : U) : q (i u) = p u := DFunLike.congr_fun hi u
  let S := insert d (i '' R)
  refine ⟨S, 1 + C * K, ?_, (hR.image i).insert d, ?_, ?_⟩
  · intro g
    obtain ⟨u, rfl⟩ := hp g
    exact ⟨i u, hcomm u⟩
  · intro r hr
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact hd
    · obtain ⟨u, hu, rfl⟩ := hr
      exact (hcomm u).trans (hpR u hu)
  · let replace (l : List (B × Bool)) := l.flatMap s
    have replace_cons (z : B × Bool) (l : List (B × Bool)) :
        replace (z :: l) = s z ++ replace l := rfl
    have hbound (l : List (B × Bool)) : (replace l).length ≤ K * l.length := by
      induction l with
      | nil => simp [replace]
      | cons z l ih =>
        rw [replace_cons, List.length_append, List.length_cons, Nat.mul_succ]
        have := hlen z
        omega
    have hdiff (l : List (B × Bool)) :
        Fills S l.length (word b l * (i (word a (replace l)))⁻¹) := by
      induction l with
      | nil => simpa [replace, word] using Fills.one S 0
      | cons z l ih =>
        let u := i (word a (s z))
        have hz : Fills S 1 (signed b z * u⁻¹) := by
          obtain ⟨L, hL, hmem, he⟩ := hstep z
          refine ⟨L, hL, ?_, he⟩
          intro r hr
          exact (hmem r hr).imp (fun h => Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp h)))
            (fun h => Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp h)))
        have hh := hz.mul (ih.conj u)
        rw [Nat.add_comm] at hh
        rw [List.length_cons, replace_cons, word_append, map_mul]
        change Fills S (l.length + 1)
          ((signed b z * word b l) * (u * i (word a (replace l)))⁻¹)
        convert hh using 1
        group
    intro l hl
    have he : q (word b l * (i (word a (replace l)))⁻¹) = 1 := by
      obtain ⟨L, _, hmem, heq⟩ := hdiff l
      rw [heq, products, map_list_prod, List.map_map]
      apply List.prod_eq_one
      intro v hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
      have hr' : q r.2 = 1 := by
        have vanish (z : W) (hz : z ∈ S) : q z = 1 := by
          rcases Set.mem_insert_iff.mp hz with rfl | hz
          · exact hd
          · obtain ⟨u, hu, rfl⟩ := hz
            exact (hcomm u).trans (hpR u hu)
        rcases hmem r hr with h | h
        · exact vanish _ h
        · simpa using vanish _ h
      simp [hr']
    have hnull : p (word a (replace l)) = 1 := by
      simpa [hl, hcomm] using he
    have hnew := (hfill _ hnull).map i (Set.subset_insert d _)
    obtain ⟨L, hL, hmem, hprod⟩ := (hdiff l).mul hnew
    refine ⟨L, hL.trans ?_, hmem, ?_⟩
    · rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left C (hbound l) |>.trans_eq (Nat.mul_assoc ..).symm) _
    · rw [← hprod]
      group

private theorem spans_free (A : Type) : Function.Surjective (word (FreeGroup.of : A → FreeGroup A)) := by
  intro g
  refine FreeGroup.induction_on g ⟨[], rfl⟩ (fun a => ⟨[(a, true)], by simp [word, signed]⟩)
    (fun a _ => ⟨[(a, false)], by simp [word, signed]⟩) ?_
  rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
  exact ⟨u ++ v, word_append _ _ _⟩

private theorem spans_coprod {U V A B : Type} [Group U] [Group V]
    {a : A → U} {b : B → V} (ha : Function.Surjective (word a))
    (hb : Function.Surjective (word b)) :
    Function.Surjective (word (Sum.elim (fun z => inl (a z)) (fun z => inr (b z))) :
      List ((A ⊕ B) × Bool) → Monoid.Coprod U V) := by
  let c : A ⊕ B → Monoid.Coprod U V := Sum.elim (fun z => inl (a z)) (fun z => inr (b z))
  change Function.Surjective (word c)
  intro g
  refine Monoid.Coprod.induction_on g ?_ ?_ ?_
  · intro u
    obtain ⟨l, rfl⟩ := ha u
    refine ⟨l.map (fun z => (Sum.inl z.1, z.2)), ?_⟩
    induction l with
    | nil => simp [word]
    | cons z l ih =>
      obtain ⟨z, sign⟩ := z
      cases sign
      · simpa [word, signed, c] using congrArg (fun w => inl ((a z)⁻¹) * w) ih
      · simpa [word, signed, c] using congrArg (fun w => inl (a z) * w) ih
  · intro v
    obtain ⟨l, rfl⟩ := hb v
    refine ⟨l.map (fun z => (Sum.inr z.1, z.2)), ?_⟩
    induction l with
    | nil => simp [word]
    | cons z l ih =>
      obtain ⟨z, sign⟩ := z
      cases sign
      · simpa [word, signed, c] using congrArg (fun w => inr ((b z)⁻¹) * w) ih
      · simpa [word, signed, c] using congrArg (fun w => inr (b z) * w) ih
  · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u ++ v, word_append _ _ _⟩


private abbrev Alphabet (m : ℕ) (H : Type) (P : Type) (Q : Type) :=
  ((Fin m ⊕ H) ⊕ P) ⊕ Q

private abbrev Presentation (m : ℕ) (H : Type) (P : Type) (Q : Type)
    [Group H] [Group P] [Group Q] :=
  Monoid.Coprod (Monoid.Coprod (Monoid.Coprod (FreeGroup (Fin m)) H) P) Q

private def letters (m : ℕ) (H P Q : Type) [Group H] [Group P] [Group Q] :
    Alphabet m H P Q → Presentation m H P Q :=
  Sum.elim (fun z => inl (z.elim (fun a => inl (a.elim (fun j => inl (FreeGroup.of j)) inr)) inr)) inr

private def evaluation {m : ℕ} {H P Q G : Type}
    [Group H] [Group P] [Group Q] [Group G]
    (X : Fin m → G) (h : H →* G) (p : P →* G) (q : Q →* G) :
    Presentation m H P Q →* G :=
  lift (lift (lift (FreeGroup.lift X) h) p) q

private theorem spans_letters (m : ℕ) (H P Q : Type) [Group H] [Group P] [Group Q] :
    Function.Surjective (word (letters m H P Q)) := by
  have spans_id (M : Type) [Group M] : Function.Surjective (word (id : M → M)) :=
    fun v => ⟨[(v, true)], by simp [word, signed]⟩
  exact spans_coprod (spans_coprod (spans_coprod (spans_free _) (spans_id H)) (spans_id P)) (spans_id Q)

private theorem add_generator {m : ℕ} {H P Q G : Type}
    [Group H] [Group P] [Group Q] [Group G]
    (X : Fin m → G) (h : H →* G) (p : P →* G) (q : Q →* G) (t : G)
    (ha : area (evaluation X h p q) (letters m H P Q)) :
    area (evaluation (Fin.lastCases t X) h p q) (letters (m + 1) H P Q) := by
  let a := letters m H P Q
  let b := letters (m + 1) H P Q
  let eval := evaluation X h p q
  let eval' := evaluation (Fin.lastCases t X) h p q
  let i : Presentation m H P Q →* Presentation (m + 1) H P Q :=
    Monoid.Coprod.map (Monoid.Coprod.map (Monoid.Coprod.map (FreeGroup.map Fin.castSucc)
      (.id H)) (.id P)) (.id Q)
  have hcomm : eval'.comp i = eval := by
    apply Monoid.Coprod.hom_ext
    · apply Monoid.Coprod.hom_ext
      · apply Monoid.Coprod.hom_ext
        · apply FreeGroup.ext_hom
          intro j
          simp [eval', eval, evaluation, i, FreeGroup.map_eq_lift]
        · ext j
          simp [eval', eval, evaluation, i]
      · ext j
        simp [eval', eval, evaluation, i]
    · ext j
      simp [eval', eval, evaluation, i]
  obtain ⟨v, hv⟩ := ha.choose_spec.choose_spec.1 t
  obtain ⟨w, hw⟩ := spans_letters m H P Q v
  have hw' : eval (word a w) = t := by rw [show word a w = v from hw]; exact hv
  let z : Alphabet (m + 1) H P Q := Sum.inl (Sum.inl (Sum.inl (Fin.last m)))
  let d := b z * (i (word a w))⁻¹
  have hd : eval' d = 1 := by
    have he : eval' (i (word a w)) = t := (DFunLike.congr_fun hcomm (word a w)).trans hw'
    have hz : eval' (b z) = t := by simp [eval', b, letters, z, evaluation]
    calc
      eval' d = eval' (b z) * eval' ((i (word a w))⁻¹) := eval'.map_mul _ _
      _ = eval' (b z) * (eval' (i (word a w)))⁻¹ :=
        congrArg (fun g : G => eval' (b z) * g) (map_inv eval' (i (word a w)))
      _ = t * t⁻¹ := congrArg₂ (fun u v : G => u * v⁻¹) hz he
      _ = 1 := mul_inv_cancel t
  let e : Alphabet m H P Q → Alphabet (m + 1) H P Q :=
    Sum.map (Sum.map (Sum.map Fin.castSucc id) id) id
  have he (u : Alphabet m H P Q) : b (e u) = i (a u) := by
    rcases u with (((j | j) | j) | j) <;> simp [b, e, i, a, letters, FreeGroup.map_eq_lift]
  let s (u : Alphabet (m + 1) H P Q) (sign : Bool) : List (Alphabet m H P Q × Bool) :=
    u.elim
      (fun v => v.elim
        (fun v => v.elim
          (Fin.lastCases (cond sign w (inverseWord w))
            (fun j => [(Sum.inl (Sum.inl (Sum.inl j)), sign)]))
          (fun j => [(Sum.inl (Sum.inl (Sum.inr j)), sign)]))
        (fun j => [(Sum.inl (Sum.inr j), sign)]))
      (fun j => [(Sum.inr j, sign)])
  have hs_old (u : Alphabet m H P Q) (sign : Bool) : s (e u) sign = [(u, sign)] := by
    rcases u with (((j | j) | j) | j) <;> simp [s, e]
  have hs_new (sign : Bool) : s z sign = cond sign w (inverseWord w) := by simp [s, z]
  have hc (u : Alphabet (m + 1) H P Q) : (∃ v, e v = u) ∨ u = z := by
    rcases u with (((j | j) | j) | j)
    · cases j using Fin.lastCases with
      | last => exact Or.inr rfl
      | cast j => exact Or.inl ⟨Sum.inl (Sum.inl (Sum.inl j)), rfl⟩
    · exact Or.inl ⟨Sum.inl (Sum.inl (Sum.inr j)), rfl⟩
    · exact Or.inl ⟨Sum.inl (Sum.inr j), rfl⟩
    · exact Or.inl ⟨Sum.inr j, rfl⟩
  apply extend_area i hcomm d hd (fun v => s v.1 v.2) (max 1 w.length) _ _ ha
  · rintro ⟨u, sign⟩
    rcases hc u with ⟨v, rfl⟩ | rfl
    · simp [hs_old]
    · cases sign <;> simp [hs_new, inverseWord]
  · rintro ⟨u, sign⟩
    rcases hc u with ⟨v, rfl⟩ | rfl
    · change Fills {d} 1 (signed b (e v, sign) * (i (word a (s (e v) sign)))⁻¹)
      have hsign : signed b (e v, sign) = i (word a [(v, sign)]) := by
        cases sign <;> simp only [word, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, signed, cond_false, cond_true, he, map_inv]
      rw [hs_old, hsign]
      exact (mul_inv_cancel (i (word a [(v, sign)]))).symm ▸ Fills.one {d} 1
    · change Fills {d} 1 (signed b (z, sign) * (i (word a (s z sign)))⁻¹)
      have hsval :
          i (word a (s z sign)) = cond sign (i (word a w)) (i (word a w))⁻¹ := by
        rw [hs_new]
        cases sign <;> simp only [cond_false, cond_true, word_inverse, map_inv]
      rw [hsval]
      exact Fills.replacement (b z) (i (word a w)) sign

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H1

set_option maxHeartbeats 2000000 in
open OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1.H1 := by
  intro G inst H x y t hr
  change ∃ (m : ℕ) (X : Fin m → G),
    area (evaluation X H.subtype (Subgroup.zpowers x).subtype (Subgroup.zpowers y).subtype)
      (letters m H (Subgroup.zpowers x) (Subgroup.zpowers y)) at hr
  obtain ⟨m, X, ha⟩ := hr
  refine ⟨m + 1, Fin.lastCases t X, Fin.last m, by simp, ?_⟩
  change area
    (evaluation (Fin.lastCases t X) H.subtype (Subgroup.zpowers x).subtype (Subgroup.zpowers y).subtype)
    (letters (m + 1) H (Subgroup.zpowers x) (Subgroup.zpowers y))
  exact add_generator X H.subtype (Subgroup.zpowers x).subtype (Subgroup.zpowers y).subtype t ha
