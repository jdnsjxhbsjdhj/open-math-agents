import OMAReductions.R_mo_396018_R1

/-!
# Proof of `mo-396018.R1.H2`: 9-point rank-3 signotopes contain a convex pentagon

We prove `OMA.R_mo_396018_R1.H2`: every rank-3 signotope on `Fin 9` contains a 5-element subset
forming a convex pentagon (the `n = 5` Happy Ending theorem for signotopes).

## Proof Strategy
1. By global Boolean complement symmetry (`col ↦ !col`), we may assume `col 0 1 2 = false`.
2. Every signotope 4-tuple constraint is equivalent to eight 3-clauses forbidding non-monotone
   triples `(F, T, F)` and `(T, F, T)`.
3. On any 5-element subset `a < b < c < d < e`, we verify over all `2^10` Boolean assignments
   that under the signotope axioms, eight 3-literal patterns characterize every convex pentagon.
   Thus assuming no convex pentagon yields 3-clauses on all 5-subsets.
4. A pre-built depth-10 binary trie stores 425 original 3-clauses followed by 96 Reverse Unit
   Propagation (RUP) learned clauses ending in the empty clause. Each entry is checked in
   small chunks by `decide`, and strong induction on the clause index derives `False`.
-/

namespace MO396018H2Proof

private def encLit (a b c : Nat) (v : Bool) : Nat :=
  ((a * 9 + b) * 9 + c) * 2 + if v then 0 else 1

private def negLit (l : Nat) : Nat :=
  if l % 2 = 0 then l + 1 else l - 1

private def litSat (col : Fin 9 → Fin 9 → Fin 9 → Bool) (l : Nat) : Prop :=
  col (Fin.ofNat 9 (l / 162)) (Fin.ofNat 9 ((l / 18) % 9)) (Fin.ofNat 9 ((l / 2) % 9)) =
    (l % 2 == 0)

private def clauseSat (col : Fin 9 → Fin 9 → Fin 9 → Bool) (c : List Nat) : Prop :=
  ∃ l ∈ c, litSat col l

private lemma litSat_encLit (col : Fin 9 → Fin 9 → Fin 9 → Bool)
    (a b c : Fin 9) (v : Bool) :
    litSat col (encLit a.val b.val c.val v) ↔ col a b c = v := by
  unfold litSat encLit
  have ha : a.val < 9 := a.isLt
  have hb : b.val < 9 := b.isLt
  have hc : c.val < 9 := c.isLt
  cases v
  · have h1 : Fin.ofNat 9 ((((a.val * 9 + b.val) * 9 + c.val) * 2 + 1) / 162) = a :=
      Fin.ext (by simp only [Fin.val_ofNat]; omega)
    have h2 : Fin.ofNat 9 (((((a.val * 9 + b.val) * 9 + c.val) * 2 + 1) / 18) % 9) = b :=
      Fin.ext (by simp only [Fin.val_ofNat]; omega)
    have h3 : Fin.ofNat 9 (((((a.val * 9 + b.val) * 9 + c.val) * 2 + 1) / 2) % 9) = c :=
      Fin.ext (by simp only [Fin.val_ofNat]; omega)
    have h4 : ((((a.val * 9 + b.val) * 9 + c.val) * 2 + 1) % 2 == 0) = false := by
      simp
    simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4]
  · have h1 : Fin.ofNat 9 ((((a.val * 9 + b.val) * 9 + c.val) * 2 + 0) / 162) = a :=
      Fin.ext (by simp only [Fin.val_ofNat]; omega)
    have h2 : Fin.ofNat 9 (((((a.val * 9 + b.val) * 9 + c.val) * 2 + 0) / 18) % 9) = b :=
      Fin.ext (by simp only [Fin.val_ofNat]; omega)
    have h3 : Fin.ofNat 9 (((((a.val * 9 + b.val) * 9 + c.val) * 2 + 0) / 2) % 9) = c :=
      Fin.ext (by simp only [Fin.val_ofNat]; omega)
    have h4 : ((((a.val * 9 + b.val) * 9 + c.val) * 2 + 0) % 2 == 0) = true := by
      simp
    simp only [↓reduceIte, h1, h2, h3, h4]

private lemma not_litSat_of_negLit (col : Fin 9 → Fin 9 → Fin 9 → Bool) {l : Nat}
    (h1 : litSat col l) (h2 : litSat col (negLit l)) : False := by
  unfold litSat at h1 h2
  unfold negLit at h2
  by_cases hp : l % 2 = 0
  · rw [if_pos hp] at h2
    have h162 : (l + 1) / 162 = l / 162 := by omega
    have h18 : (l + 1) / 18 = l / 18 := by omega
    have h2d : (l + 1) / 2 = l / 2 := by omega
    have hm1 : (l % 2 == 0) = true := by simp [hp]
    have hm2 : ((l + 1) % 2 == 0) = false := by
      have : (l + 1) % 2 ≠ 0 := by omega
      simp [this]
    rw [h162, h18, h2d, hm2] at h2
    rw [hm1] at h1
    exact Bool.noConfusion (h1.symm.trans h2)
  · rw [if_neg hp] at h2
    have h162 : (l - 1) / 162 = l / 162 := by omega
    have h18 : (l - 1) / 18 = l / 18 := by omega
    have h2d : (l - 1) / 2 = l / 2 := by omega
    have hm1 : (l % 2 == 0) = false := by simp [hp]
    have hm2 : ((l - 1) % 2 == 0) = true := by
      have : (l - 1) % 2 = 0 := by omega
      simp [this]
    rw [h162, h18, h2d, hm2] at h2
    rw [hm1] at h1
    exact Bool.noConfusion (h1.symm.trans h2)

private lemma litSat_negLit_of_not (col : Fin 9 → Fin 9 → Fin 9 → Bool) {l : Nat}
    (h : ¬ litSat col l) : litSat col (negLit l) := by
  unfold litSat at h ⊢
  unfold negLit
  by_cases hp : l % 2 = 0
  · rw [if_pos hp]
    have h162 : (l + 1) / 162 = l / 162 := by omega
    have h18 : (l + 1) / 18 = l / 18 := by omega
    have h2d : (l + 1) / 2 = l / 2 := by omega
    have hm1 : (l % 2 == 0) = true := by simp [hp]
    have hm2 : ((l + 1) % 2 == 0) = false := by
      have : (l + 1) % 2 ≠ 0 := by omega
      simp [this]
    rw [h162, h18, h2d, hm2]
    rw [hm1] at h
    cases hc : col (Fin.ofNat 9 (l / 162)) (Fin.ofNat 9 ((l / 18) % 9)) (Fin.ofNat 9 ((l / 2) % 9))
    · rfl
    · exact absurd hc h
  · rw [if_neg hp]
    have h162 : (l - 1) / 162 = l / 162 := by omega
    have h18 : (l - 1) / 18 = l / 18 := by omega
    have h2d : (l - 1) / 2 = l / 2 := by omega
    have hm1 : (l % 2 == 0) = false := by simp [hp]
    have hm2 : ((l - 1) % 2 == 0) = true := by
      have : (l - 1) % 2 = 0 := by omega
      simp [this]
    rw [h162, h18, h2d, hm2]
    rw [hm1] at h
    cases hc : col (Fin.ofNat 9 (l / 162)) (Fin.ofNat 9 ((l / 18) % 9)) (Fin.ofNat 9 ((l / 2) % 9))
    · exact absurd hc h
    · rfl

private inductive Orig where
  | wlog : Orig
  | sig (a b c d : Fin 9) (idx : Fin 8) : Orig
  | gon5 (a b c d e : Fin 9) (idx : Fin 8) : Orig

private def origClause : Orig → Option (List Nat)
  | .wlog => some [encLit 0 1 2 false]
  | .sig a b c d idx =>
    if a < b ∧ b < c ∧ c < d then
      let av := a.val; let bv := b.val; let cv := c.val; let dv := d.val
      some (match idx.val with
        | 0 => [encLit av bv cv true,  encLit av bv dv false, encLit av cv dv true]
        | 1 => [encLit av bv cv false, encLit av bv dv true,  encLit av cv dv false]
        | 2 => [encLit av bv cv true,  encLit av bv dv false, encLit bv cv dv true]
        | 3 => [encLit av bv cv false, encLit av bv dv true,  encLit bv cv dv false]
        | 4 => [encLit av bv cv true,  encLit av cv dv false, encLit bv cv dv true]
        | 5 => [encLit av bv cv false, encLit av cv dv true,  encLit bv cv dv false]
        | 6 => [encLit av bv dv true,  encLit av cv dv false, encLit bv cv dv true]
        | _ => [encLit av bv dv false, encLit av cv dv true,  encLit bv cv dv false])
    else none
  | .gon5 a b c d e idx =>
    if a < b ∧ b < c ∧ c < d ∧ d < e then
      let av := a.val; let bv := b.val; let cv := c.val; let dv := d.val; let ev := e.val
      some (match idx.val with
        | 0 => [encLit av bv cv true,  encLit bv cv dv true,  encLit cv dv ev true]
        | 1 => [encLit av bv cv false, encLit bv cv dv false, encLit cv dv ev false]
        | 2 => [encLit av bv ev false, encLit av cv dv true,  encLit cv dv ev true]
        | 3 => [encLit av bv ev true,  encLit av cv dv false, encLit cv dv ev false]
        | 4 => [encLit av bv dv true,  encLit av cv ev false, encLit bv dv ev true]
        | 5 => [encLit av bv dv false, encLit av cv ev true,  encLit bv dv ev false]
        | 6 => [encLit av bv cv false, encLit av dv ev true,  encLit bv cv ev false]
        | _ => [encLit av bv cv true,  encLit av dv ev false, encLit bv cv ev true])
    else none

private def sig4b (u v w z : Bool) : Bool :=
  (u == v && v == w) || (u == v && w == z) || (v == w && w == z)

private def poly4b (u v w z : Bool) : Bool :=
  u == v && w == z

private lemma sig_bool_sound (u v w z : Bool) (idx : Fin 8)
    (h : (u = v ∧ v = w) ∨ (u = v ∧ w = z) ∨ (v = w ∧ w = z)) :
    match idx.val with
    | 0 => u = true ∨ v = false ∨ w = true
    | 1 => u = false ∨ v = true ∨ w = false
    | 2 => u = true ∨ v = false ∨ z = true
    | 3 => u = false ∨ v = true ∨ z = false
    | 4 => u = true ∨ w = false ∨ z = true
    | 5 => u = false ∨ w = true ∨ z = false
    | 6 => v = true ∨ w = false ∨ z = true
    | _ => v = false ∨ w = true ∨ z = false := by
  fin_cases idx <;> cases u <;> cases v <;> cases w <;> cases z <;> simp_all

private def gon5Check (b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 : Bool) : Bool :=
  !(sig4b b012 b013 b023 b123 && sig4b b012 b014 b024 b124 &&
    sig4b b013 b014 b034 b134 && sig4b b023 b024 b034 b234 &&
    sig4b b123 b124 b134 b234) ||
  (poly4b b012 b013 b023 b123 && poly4b b012 b014 b024 b124 &&
   poly4b b013 b014 b034 b134 && poly4b b023 b024 b034 b234 &&
   poly4b b123 b124 b134 b234) ||
  ((b012 || b123 || b234) && (!b012 || !b123 || !b234) &&
   (!b014 || b023 || b234) && (b014 || !b023 || !b234) &&
   (b013 || !b024 || b134) && (!b013 || b024 || !b134) &&
   (!b012 || b034 || !b124) && (b012 || !b034 || b124))

private theorem gon5Check_true :
    ∀ b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 : Bool,
      gon5Check b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 = true := by
  decide

private lemma sig4b_of_prop {u v w z : Bool}
    (h : (u = v ∧ v = w) ∨ (u = v ∧ w = z) ∨ (v = w ∧ w = z)) : sig4b u v w z = true := by
  cases u <;> cases v <;> cases w <;> cases z <;> simp_all [sig4b]

private lemma origClause_sound (col : Fin 9 → Fin 9 → Fin 9 → Bool)
    (hsig : ∀ a b c d, a < b → b < c → c < d →
      ((col a b c = col a b d ∧ col a b d = col a c d) ∨
       (col a b c = col a b d ∧ col a c d = col b c d) ∨
       (col a b d = col a c d ∧ col a c d = col b c d)))
    (hno5 : ∀ T : Finset (Fin 9), T.card = 5 →
      ¬ ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
        col a b c = col a b d ∧ col a c d = col b c d)
    (hwlog : col 0 1 2 = false)
    (o : Orig) (cl : List Nat) (ho : origClause o = some cl) :
    clauseSat col cl := by
  cases o with
  | wlog =>
    simp only [origClause, Option.some.injEq] at ho
    subst ho
    refine ⟨encLit 0 1 2 false, by simp, ?_⟩
    exact (litSat_encLit col 0 1 2 false).mpr hwlog
  | sig a b c d idx =>
    simp only [origClause] at ho
    split_ifs at ho with hlt
    · simp only [Option.some.injEq] at ho
      subst ho
      obtain ⟨hab, hbc, hcd⟩ := hlt
      have hs := sig_bool_sound (col a b c) (col a b d) (col a c d) (col b c d) idx
        (hsig a b c d hab hbc hcd)
      fin_cases idx <;>
        (rcases hs with h | h | h
         · exact ⟨_, by simp, (litSat_encLit col _ _ _ _).mpr h⟩
         · exact ⟨_, by simp, (litSat_encLit col _ _ _ _).mpr h⟩
         · exact ⟨_, by simp, (litSat_encLit col _ _ _ _).mpr h⟩)
  | gon5 a b c d e idx =>
    simp only [origClause] at ho
    split_ifs at ho with hlt
    · simp only [Option.some.injEq] at ho
      subst ho
      obtain ⟨hab, hbc, hcd, hde⟩ := hlt
      have hcard : ({a, b, c, d, e} : Finset (Fin 9)).card = 5 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        all_goals simp only [Finset.mem_insert, Finset.mem_singleton]
        all_goals omega
      have hsig0 := sig4b_of_prop (hsig a b c d hab hbc hcd)
      have hsig1 := sig4b_of_prop (hsig a b c e hab hbc (lt_trans hcd hde))
      have hsig2 := sig4b_of_prop (hsig a b d e hab (lt_trans hbc hcd) hde)
      have hsig3 := sig4b_of_prop (hsig a c d e (lt_trans hab hbc) hcd hde)
      have hsig4 := sig4b_of_prop (hsig b c d e hbc hcd hde)
      have hnp : ¬ (poly4b (col a b c) (col a b d) (col a c d) (col b c d) &&
                    poly4b (col a b c) (col a b e) (col a c e) (col b c e) &&
                    poly4b (col a b d) (col a b e) (col a d e) (col b d e) &&
                    poly4b (col a c d) (col a c e) (col a d e) (col c d e) &&
                    poly4b (col b c d) (col b c e) (col b d e) (col c d e)) = true := by
        intro hp
        apply hno5 {a, b, c, d, e} hcard
        simp only [Bool.and_eq_true, poly4b, beq_iff_eq] at hp
        obtain ⟨⟨⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ⟨h2a, h2b⟩⟩, ⟨h3a, h3b⟩⟩, ⟨h4a, h4b⟩⟩ := hp
        intro x hx y hy z hz w hw hxy hyz hzw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz hw
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨h0a, h0b⟩ | exact ⟨h1a, h1b⟩ | exact ⟨h2a, h2b⟩
              | exact ⟨h3a, h3b⟩ | exact ⟨h4a, h4b⟩ | omega
      have hchk := gon5Check_true (col a b c) (col a b d) (col a b e) (col a c d)
        (col a c e) (col a d e) (col b c d) (col b c e) (col b d e) (col c d e)
      unfold gon5Check at hchk
      rw [hsig0, hsig1, hsig2, hsig3, hsig4] at hchk
      simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hchk
      have hnpf : (poly4b (col a b c) (col a b d) (col a c d) (col b c d) &&
                   poly4b (col a b c) (col a b e) (col a c e) (col b c e) &&
                   poly4b (col a b d) (col a b e) (col a d e) (col b d e) &&
                   poly4b (col a c d) (col a c e) (col a d e) (col c d e) &&
                   poly4b (col b c d) (col b c e) (col b d e) (col c d e)) = false :=
        Bool.eq_false_iff.mpr hnp
      rw [hnpf, Bool.false_or] at hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
      obtain ⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩ := hchk
      fin_cases idx
      · rcases hc0 with (h | h) | h
        · exact ⟨_, by simp, (litSat_encLit col a b c true).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col b c d true).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col c d e true).mpr h⟩
      · rcases hc1 with (h | h) | h
        · exact ⟨_, by simp, (litSat_encLit col a b c false).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col b c d false).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col c d e false).mpr h⟩
      · rcases hc2 with (h | h) | h
        · exact ⟨_, by simp, (litSat_encLit col a b e false).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col a c d true).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col c d e true).mpr h⟩
      · rcases hc3 with (h | h) | h
        · exact ⟨_, by simp, (litSat_encLit col a b e true).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col a c d false).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col c d e false).mpr h⟩
      · rcases hc4 with (h | h) | h
        · exact ⟨_, by simp, (litSat_encLit col a b d true).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col a c e false).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col b d e true).mpr h⟩
      · rcases hc5 with (h | h) | h
        · exact ⟨_, by simp, (litSat_encLit col a b d false).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col a c e true).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col b d e false).mpr h⟩
      · rcases hc6 with (h | h) | h
        · exact ⟨_, by simp, (litSat_encLit col a b c false).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col a d e true).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col b c e false).mpr h⟩
      · rcases hc7 with (h | h) | h
        · exact ⟨_, by simp, (litSat_encLit col a b c true).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col a d e false).mpr h⟩
        · exact ⟨_, by simp, (litSat_encLit col b c e true).mpr h⟩

private inductive ClauseEntry where
  | orig (o : Orig) : ClauseEntry
  | learnt (cl : List Nat) (hints : List (Nat × Option Nat)) : ClauseEntry

private inductive BTree (α : Type) where
  | leaf : BTree α
  | node (v : Option α) (l r : BTree α) : BTree α

private def BTree.getAux {α : Type} : Nat → BTree α → Nat → Option α
  | 0, _, _ => none
  | _ + 1, .leaf, _ => none
  | _ + 1, .node v _ _, 0 => v
  | d + 1, .node _ l r, n + 1 =>
    if n % 2 = 0 then l.getAux d (n / 2) else r.getAux d (n / 2)

private def entryClause : ClauseEntry → Option (List Nat)
  | .orig o => origClause o
  | .learnt cl _ => some cl

private def certLL : BTree ClauseEntry :=
  (.node (some (.orig (.sig 0 1 2 5 2)))
    (.node (some (.orig (.sig 0 1 5 6 3)))
      (.node (some (.orig (.sig 1 2 3 4 3)))
        (.node (some (.orig (.sig 1 2 5 6 5)))
          (.node (some (.orig (.sig 2 3 4 6 0)))
            (.node (some (.orig (.gon5 0 1 2 5 6 0)))
              (.node (some (.orig (.gon5 1 2 3 7 8 1)))
                (.node (some (.learnt [204, 22, 570, 771] [(1, some 25), (106, some 388), (110, some 390), (114, some 392), (115, some 394), (142, some 224), (507, some 206), (266, some 409), (315, some 589), (334, some 772), (508, some 932), (509, some 208), (272, some 427), (346, some 934), (510, some 751), (312, some 406), (260, some 753), (265, some 755), (419, some 1115), (420, some 952), (277, some 429), (342, some 609), (352, some 446), (218, some 66), (113, some 210), (178, some 44), (274, some 266), (118, some 28), (170, none)])) .leaf .leaf)
                .leaf)
              (.node (some (.orig (.gon5 3 4 5 6 7 1))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 3 7 8 1)))
              (.node (some (.orig (.gon5 2 3 4 5 7 2))) .leaf .leaf)
              (.node (some (.learnt [590, 571, 224, 264, 266, 933, 390, 446, 211, 205, 22] [(90, some 589), (242, some 226), (387, some 771), (446, some 228), (298, some 609), (329, some 411), (351, some 1114), (125, some 206), (227, some 103), (259, some 409), (153, some 25), (196, some 44), (104, none)])) .leaf .leaf)))
          (.node (some (.orig (.sig 4 5 6 7 4)))
            (.node (some (.orig (.gon5 0 1 3 7 8 1)))
              (.node (some (.orig (.gon5 1 3 4 5 7 7))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 5 6 7 8 7))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 4 5 7 8 0)))
              (.node (some (.orig (.gon5 2 3 6 7 8 0))) .leaf .leaf)
              (.node (some (.learnt [770, 82, 589, 44, 390, 609, 22] [(196, some 408), (478, some 406), (313, some 751), (13, some 85), (220, some 932), (224, some 1114), (409, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 3 5 7 1)))
          (.node (some (.orig (.sig 2 4 5 7 4)))
            (.node (some (.orig (.gon5 0 1 3 4 6 1)))
              (.node (some (.orig (.gon5 1 2 4 7 8 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 5 7 8 6))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 4 5 7 0)))
              (.node (some (.orig (.gon5 2 3 4 7 8 0))) .leaf .leaf)
              (.node (some (.learnt [952, 571, 770, 772, 24, 608, 265, 932, 388, 207, 386] [(348, some 590), (460, some 224), (461, some 1114), (462, some 568), (86, some 572), (279, some 751), (292, some 284), (295, some 791), (355, some 406), (171, some 31), (220, some 82), (7, some 29), (118, some 45), (175, some 42), (199, some 410), (329, some 390), (111, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 6 3)))
            (.node (some (.orig (.gon5 0 2 3 4 5 7)))
              (.node (some (.orig (.gon5 1 4 5 6 7 1))) .leaf .leaf)
              (.node (some (.learnt [770, 45, 47, 1115, 426, 428, 209, 589, 751, 388, 406, 266, 386, 22] [(325, some 570), (429, some 952), (430, some 568), (279, some 225), (390, some 935), (394, some 753), (104, some 24), (152, some 227), (381, some 467), (134, some 212), (246, some 590), (261, some 244), (280, some 228), (413, some 610), (158, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 7 2)))
              (.node (some (.orig (.gon5 2 4 5 7 8 0))) .leaf .leaf)
              (.node (some (.learnt [750, 1114, 85, 427, 22] [(13, some 82), (120, some 208), (272, some 933), (416, none)])) .leaf .leaf)))))
      (.node (some (.orig (.sig 1 2 3 8 3)))
        (.node (some (.orig (.sig 1 3 4 6 2)))
          (.node (some (.orig (.sig 2 3 5 8 4)))
            (.node (some (.orig (.gon5 0 1 3 4 5 0)))
              (.node (some (.orig (.gon5 1 2 4 5 7 6)))
                (.node (some (.learnt [1114, 568, 22, 387, 572, 574, 207, 408, 205, 771] [(512, some 208), (518, some 426), (258, some 246), (272, some 933), (408, some 588), (164, some 27), (226, some 102), (241, some 389), (103, some 43), (185, some 390), (187, some 592), (250, some 609), (410, none)])) .leaf .leaf)
                .leaf)
              (.node (some (.orig (.gon5 3 4 5 6 8 3))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 4 7 8 0)))
              (.node (some (.orig (.gon5 2 3 4 6 7 2))) .leaf .leaf)
              (.node (some (.learnt [388, 569, 1115, 227, 590, 588, 229, 608, 386, 267] [(314, some 409), (338, some 932), (348, some 952), (170, some 29), (309, some 265), (4, some 25), (454, some 224), (283, some 571), (288, some 755), (325, some 770), (419, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 4 3)))
            (.node (some (.orig (.gon5 0 1 5 6 7 1)))
              (.node (some (.orig (.gon5 1 3 4 7 8 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 4 5 6 7 8 7))) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 5 5)))
              (.node (some (.orig (.gon5 2 4 5 6 7 4))) .leaf .leaf)
              (.node (some (.learnt [408, 932, 26, 226, 228, 247, 770, 267] [(28, some 206), (231, some 407), (355, some 750), (359, some 429), (33, some 208), (243, some 427), (280, some 245), (119, some 47), (200, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 4 6 7 5)))
          (.node (some (.orig (.sig 3 4 6 7 4)))
            (.node (some (.orig (.gon5 0 1 3 5 6 0)))
              (.node (some (.orig (.gon5 1 3 4 5 6 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 6 7 8 7))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 5 6 7 1)))
              (.node (some (.orig (.gon5 2 3 5 6 7 6))) .leaf .leaf)
              (.node (some (.learnt [426, 1114, 568, 751, 388, 609, 267, 386, 22] [(376, some 932), (127, some 208), (221, some 83), (229, some 224), (303, some 245), (32, some 212), (470, some 226), (140, some 25), (296, some 589), (345, some 934), (422, some 790), (295, some 573), (332, some 447), (204, some 48), (11, some 46), (112, some 228), (119, some 26), (166, some 249), (291, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 4 5 4)))
            (.node (some (.orig (.gon5 0 2 3 5 6 0)))
              (.node (some (.orig (.gon5 2 3 4 5 6 1))) .leaf .leaf)
              (.node (some (.learnt [411, 932, 953, 209, 266, 386, 205] [(357, some 426), (67, some 572), (243, some 228), (298, some 609), (329, some 390), (384, some 588), (241, some 389), (254, some 611), (321, some 590), (413, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 5 7 5)))
              (.node (some (.orig (.gon5 2 4 6 7 8 7))) .leaf .leaf)
              (.node (some (.learnt [408, 751, 770, 932, 209, 22, 387] [(66, some 571), (327, some 393), (386, some 591), (114, some 204), (240, some 575), (501, some 588), (241, some 389), (348, some 952), (391, some 935), (186, some 42), (103, some 26), (160, some 245), (502, some 213), (134, some 466), (375, some 772), (381, some 426), (165, some 247), (258, none)])) .leaf .leaf))))))
    (.node (some (.orig (.sig 0 2 5 6 2)))
      (.node (some (.orig (.sig 1 2 3 5 5)))
        (.node (some (.orig (.sig 1 2 5 8 7)))
          (.node (some (.orig (.sig 2 3 4 7 4)))
            (.node (some (.orig (.gon5 0 1 2 5 8 0)))
              (.node (some (.orig (.gon5 1 2 4 5 6 6)))
                (.node (some (.learnt [388, 750, 753, 447, 588, 209, 22, 387, 572, 574] [(183, some 42), (344, some 590), (396, some 953), (103, some 26), (162, some 245), (257, some 211), (133, some 448), (347, some 592), (380, some 428), (397, some 790), (166, some 249), (262, none)])) .leaf .leaf)
                .leaf)
              (.node (some (.orig (.gon5 3 4 5 6 7 5))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 4 5 8 0)))
              (.node (some (.orig (.gon5 2 3 4 5 8 0))) .leaf .leaf)
              (.node (some (.learnt [206, 608, 267, 386, 205, 22] [(14, some 225), (117, some 406), (125, some 410), (126, some 412), (287, some 572), (329, some 390), (62, some 568), (68, some 574), (244, some 264), (254, some 611), (388, some 753), (403, some 1114), (309, some 933), (384, some 588), (241, some 389), (321, some 590), (413, some 953), (223, some 82), (368, some 428), (120, some 208), (175, some 42), (275, some 284), (111, some 30), (171, none)])) .leaf .leaf)))
          (.node (some (.orig (.sig 4 6 7 8 0)))
            (.node (some (.orig (.gon5 0 1 4 5 8 1)))
              (.node (some (.orig (.gon5 1 3 4 6 7 5))) .leaf .leaf)
              (.node (some (.orig (.gon5 4 5 6 7 8 3))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 5 6 7 8 1)))
              (.node (some (.orig (.gon5 2 4 5 6 7 0))) .leaf .leaf)
              (.node (some (.learnt [750, 771, 406, 1114, 25, 226, 569, 267, 22] [(77, some 427), (95, some 932), (127, some 208), (363, some 934), (482, some 210), (242, some 588), (257, some 244), (414, some 628), (159, some 231), (215, some 65), (252, some 447), (290, some 247), (139, some 27), (204, some 48), (123, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 3 6 7 3)))
          (.node (some (.orig (.sig 2 5 7 8 4)))
            (.node (some (.orig (.gon5 0 1 3 4 7 0)))
              (.node (some (.orig (.gon5 1 2 5 6 7 6))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 6 7 8 2))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 4 6 8 1)))
              (.node (some (.orig (.gon5 2 3 5 6 7 2))) .leaf .leaf)
              (.node (some (.learnt [1114, 608, 755, 386] [(351, some 390), (418, some 770), (64, some 570), (88, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 8 0)))
            (.node (some (.orig (.gon5 0 2 3 4 6 5)))
              (.node (some (.orig (.gon5 1 4 5 7 8 1))) .leaf .leaf)
              (.node (some (.learnt [752, 569, 224, 589, 406, 427, 22] [(79, some 429), (129, some 208), (194, some 44), (243, some 228), (367, some 952), (104, some 24), (152, some 227), (158, some 611), (393, some 755), (413, some 591), (246, some 213), (370, some 467), (134, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 5 6 5)))
              (.node (some (.orig (.gon5 2 4 6 7 8 0))) .leaf .leaf)
              (.node (some (.learnt [206, 568, 1115, 770, 22, 387] [(2, some 45), (8, some 43), (105, some 63), (117, some 406), (207, some 752), (209, some 570), (361, some 446), (0, some 25), (135, some 224), (235, some 210), (278, none)])) .leaf .leaf)))))
      (.node (some (.orig (.sig 1 2 4 6 3)))
        (.node (some (.orig (.sig 1 3 4 7 5)))
          (.node (some (.orig (.sig 2 3 7 8 4)))
            (.node (some (.orig (.gon5 0 1 3 4 5 5)))
              (.node (some (.orig (.gon5 1 2 4 6 7 2))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 5 7 8 2))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 5 7 8 0)))
              (.node (some (.orig (.gon5 2 3 4 6 7 6))) .leaf .leaf)
              (.node (some (.learnt [408, 571, 770, 24, 229, 608, 932, 388, 267, 386, 205, 22] [(63, some 391), (196, some 44), (341, some 429), (351, some 1114), (454, some 224), (293, some 773), (458, some 568), (279, some 751), (285, some 753), (355, some 406), (118, some 28), (130, some 50), (170, some 953), (201, some 102), (438, some 284), (6, some 30), (171, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 5 3)))
            (.node (some (.orig (.gon5 0 1 6 7 8 1)))
              (.node (some (.orig (.gon5 1 3 5 6 7 6))) .leaf .leaf)
              (.node (some (.learnt [409, 388, 390, 1115, 228, 447, 22] [(236, some 207), (314, some 588), (409, some 933), (81, some 426), (117, some 406), (243, some 209), (313, some 751), (120, some 83), (220, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 6 3)))
              (.node (some (.orig (.gon5 2 4 5 6 8 0))) .leaf .leaf)
              (.node (some (.learnt [1114, 408, 571, 227, 245, 207] [(371, some 770), (387, some 590), (154, some 25), (289, some 225), (301, some 953), (104, some 45), (193, some 103), (197, some 772), (226, some 932), (303, some 751), (420, some 752), (192, some 406), (260, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 5 7 8 2)))
          (.node (some (.orig (.sig 3 5 6 7 5)))
            (.node (some (.orig (.gon5 0 1 3 5 8 1)))
              (.node (some (.orig (.gon5 1 3 4 5 6 6))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 5 6 7 8 3))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 6 7 8 1)))
              (.node (some (.orig (.gon5 2 3 5 6 8 7))) .leaf .leaf)
              (.node (some (.learnt [406, 25, 449, 447, 209, 569] [(362, some 752), (366, some 754), (394, some 953), (399, some 628), (159, some 231), (247, some 429), (380, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 4 6 4)))
            (.node (some (.orig (.gon5 0 2 3 5 8 0)))
              (.node (some (.orig (.gon5 2 3 4 5 6 5))) .leaf .leaf)
              (.node (some (.learnt [932, 266, 392, 446, 211, 386, 205, 22] [(58, some 285), (436, some 406), (62, some 568), (320, some 753), (97, some 771), (325, some 570), (437, some 208), (34, some 429), (438, some 952), (439, some 411), (125, some 206), (231, some 226), (256, some 751), (299, some 591), (92, some 609), (440, some 228), (442, some 24), (4, some 28), (136, some 225), (152, some 589), (158, some 611), (384, some 573), (239, some 213), (294, some 790), (423, some 934), (134, some 466), (168, some 265), (244, some 391), (354, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 6 7 2)))
              (.node (some (.orig (.gon5 2 5 6 7 8 3))) .leaf .leaf)
              (.node (some (.learnt [206, 225, 22, 570, 771] [(105, some 63), (117, some 406), (121, some 408), (206, some 103), (210, some 772), (360, some 428), (372, some 1115), (226, some 932), (356, some 751), (205, some 568), (230, some 208), (277, some 953), (285, some 753), (420, none)])) .leaf .leaf)))))))

private def certLR : BTree ClauseEntry :=
  (.node (some (.orig (.sig 0 1 3 6 3)))
    (.node (some (.orig (.sig 0 2 3 6 2)))
      (.node (some (.orig (.sig 1 2 3 5 2)))
        (.node (some (.orig (.sig 1 2 5 7 4)))
          (.node (some (.orig (.sig 2 3 4 6 4)))
            (.node (some (.orig (.gon5 0 1 2 5 7 0)))
              (.node (some (.orig (.gon5 1 2 4 5 6 2)))
                (.node (some (.learnt [750, 49, 211, 406, 1114, 568, 387] [(257, some 244), (312, some 391), (351, some 608), (389, some 752), (9, some 42), (103, some 26), (162, none)])) .leaf .leaf)
                .leaf)
              (.node (some (.orig (.gon5 3 4 5 6 7 3))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 4 5 6 7)))
              (.node (some (.orig (.gon5 2 3 4 5 7 4))) .leaf .leaf)
              (.node (some (.learnt [1115, 933, 225, 771, 386] [(417, some 751), (419, some 754), (288, some 569), (310, none)])) .leaf .leaf)))
          (.node (some (.orig (.sig 4 5 6 7 6)))
            (.node (some (.orig (.gon5 0 1 4 5 6 6)))
              (.node (some (.orig (.gon5 1 3 4 6 7 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 4 5 6 7 8 1))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 4 6 7 8 1)))
              (.node (some (.orig (.gon5 2 3 6 7 8 3))) .leaf .leaf)
              (.node (some (.learnt [24, 224, 226, 569, 571, 390, 609, 205, 22] [(104, some 45), (141, some 83), (151, some 588), (479, some 770), (402, some 1115), (480, some 932), (383, some 751), (192, some 406), (222, some 934), (231, some 207), (414, some 628), (121, some 408), (255, some 393), (328, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 3 5 7 5)))
          (.node (some (.orig (.sig 2 5 6 7 4)))
            (.node (some (.orig (.gon5 0 1 3 4 6 5)))
              (.node (some (.orig (.gon5 1 2 5 6 7 4))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 6 7 8 0))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 4 6 7 0)))
              (.node (some (.orig (.gon5 2 3 4 7 8 7))) .leaf .leaf)
              (.node (some (.learnt [770, 24, 589, 229, 608, 265, 932, 388, 207, 267, 386, 205, 22] [(325, some 570), (459, some 408), (270, some 773), (463, some 952), (170, some 29), (421, some 753), (318, some 568), (464, some 750), (78, some 426), (256, some 407), (279, some 225), (435, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 6 7)))
            (.node (some (.orig (.gon5 0 2 3 4 6 2)))
              (.node (some (.orig (.gon5 1 4 5 6 7 5))) .leaf .leaf)
              (.node (some (.learnt [224, 568, 571, 410, 207, 266, 446, 386, 22] [(135, some 24), (229, some 209), (3, some 29), (129, some 428), (131, some 430), (169, some 952), (322, some 572), (350, some 394), (352, some 1114), (369, some 790), (402, some 771), (405, some 610), (158, some 229), (236, some 409), (359, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 5 6 1)))
              (.node (some (.orig (.gon5 2 4 5 7 8 4))) .leaf .leaf)
              (.node (some (.learnt [932, 750, 1115, 22, 387] [(220, some 82), (382, some 568), (120, some 208), (228, some 205), (114, some 392), (115, some 394), (339, some 426), (30, some 210), (31, some 264), (276, some 935), (278, some 447), (331, some 573), (423, some 791), (212, some 62), (336, some 410), (105, some 206), (137, some 28), (269, some 284), (7, some 30), (171, none)])) .leaf .leaf)))))
      (.node (some (.orig (.sig 1 2 4 5 2)))
        (.node (some (.orig (.sig 1 3 4 6 5)))
          (.node (some (.orig (.sig 2 3 6 7 4)))
            (.node (some (.orig (.gon5 0 1 3 4 5 3)))
              (.node (some (.orig (.gon5 1 2 4 5 8 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 5 6 8 6))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 5 6 7 2)))
              (.node (some (.orig (.gon5 2 3 4 6 7 4))) .leaf .leaf)
              (.node (some (.learnt [588, 229, 608, 207, 267, 386, 205] [(44, some 226), (89, some 591), (452, some 1114), (453, some 568), (85, some 751), (455, some 388), (60, some 406), (265, some 755), (419, some 771), (325, some 570), (456, some 265), (56, some 932), (101, some 952), (170, some 29), (259, some 409), (283, some 225), (454, some 24), (4, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 4 7)))
            (.node (some (.orig (.gon5 0 1 5 7 8 0)))
              (.node (some (.orig (.gon5 1 3 5 6 7 4))) .leaf .leaf)
              (.node (some (.learnt [790, 228, 609, 84, 390, 447, 449, 266, 392, 205, 22] [(374, some 410), (263, some 207), (117, some 406), (121, some 408), (313, some 751), (328, some 771), (99, some 773), (198, some 53), (224, some 1114), (353, some 394), (411, some 592), (24, some 232), (116, some 25), (249, some 389), (314, some 588), (409, some 933), (45, some 227), (141, some 83), (220, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 6 1)))
              (.node (some (.orig (.gon5 2 4 5 6 7 6))) .leaf .leaf)
              (.node (some (.learnt [389, 575, 571, 390, 609, 267, 205] [(245, some 591), (249, some 593), (387, some 771), (395, some 952), (411, some 1115), (170, some 29), (224, some 84), (107, some 43), (180, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 5 6 7 3)))
          (.node (some (.orig (.sig 3 5 6 7 0)))
            (.node (some (.orig (.gon5 0 1 3 5 6 6)))
              (.node (some (.orig (.gon5 1 3 4 5 6 4))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 5 6 7 8 1))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 5 7 8 0)))
              (.node (some (.orig (.gon5 2 3 5 6 8 0))) .leaf .leaf)
              (.node (some (.learnt [224, 568, 1115, 408, 265, 267] [(229, some 209), (284, some 570), (402, some 771), (33, some 428), (359, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 4 6 0)))
            (.node (some (.orig (.gon5 0 2 3 5 6 7)))
              (.node (some (.orig (.gon5 2 3 4 5 6 3))) .leaf .leaf)
              (.node (some (.learnt [790, 24, 410, 266, 386] [(199, some 44), (335, some 572), (104, some 224), (286, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 5 8 1)))
              (.node (some (.orig (.gon5 2 5 6 7 8 1))) .leaf .leaf)
              (.node (some (.learnt [570, 751, 770, 772, 932, 1115, 406, 409, 209, 22, 387] [(386, some 591), (407, some 629), (504, some 393), (75, some 467), (114, some 204), (134, some 212), (190, some 42), (501, some 588), (103, some 26), (160, some 245), (184, some 389), (261, some 752), (348, some 952), (421, none)])) .leaf .leaf))))))
    (.node (some (.orig (.sig 0 4 5 6 2)))
      (.node (some (.orig (.sig 1 2 3 6 3)))
        (.node (some (.orig (.sig 1 3 4 5 3)))
          (.node (some (.orig (.sig 2 3 5 6 2)))
            (.node (some (.orig (.gon5 0 1 2 6 8 0)))
              (.node (some (.orig (.gon5 1 2 4 5 7 2)))
                (.node (some (.learnt [406, 588, 933, 426, 1114, 209, 22, 568, 572, 574, 771, 387, 205] [(514, some 446), (362, some 752), (516, some 750), (303, some 245), (232, some 389), (344, some 590), (345, some 934), (396, some 953), (422, some 790), (183, some 42), (103, some 26), (166, some 249), (262, some 429), (268, some 211), (380, some 449), (133, none)])) .leaf .leaf)
                .leaf)
              (.node (some (.orig (.gon5 3 4 5 6 7 7))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 4 6 8 0)))
              (.node (some (.orig (.gon5 2 3 4 6 7 0))) .leaf .leaf)
              (.node (some (.learnt [568, 1115, 588, 386] [(61, some 389), (310, some 750), (338, some 932), (417, none)])) .leaf .leaf)))
          (.node (some (.orig (.sig 5 6 7 8 5)))
            (.node (some (.orig (.gon5 0 1 4 6 8 1)))
              (.node (some (.orig (.gon5 1 3 4 6 8 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 4 5 6 7 8 5))) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 5 2)))
              (.node (some (.orig (.gon5 2 4 5 6 7 2))) .leaf .leaf)
              (.node (some (.learnt [770, 1114, 589, 44, 413, 447, 25, 228, 390, 609, 22] [(224, some 84), (479, some 82), (120, some 208), (124, some 210), (243, some 427), (252, some 230), (364, some 934), (414, some 628), (159, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 4 5 7 7)))
          (.node (some (.orig (.sig 3 4 5 6 5)))
            (.node (some (.orig (.gon5 0 1 3 4 8 0)))
              (.node (some (.orig (.gon5 1 2 5 7 8 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 6 7 8 5))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 4 7 8 1)))
              (.node (some (.orig (.gon5 2 3 5 6 7 4))) .leaf .leaf)
              (.node (some (.learnt [572, 226, 213, 933, 386] [(332, some 447), (385, some 589), (36, some 210), (242, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 4 5 0)))
            (.node (some (.orig (.gon5 0 2 3 4 7 0)))
              (.node (some (.orig (.gon5 1 5 6 7 8 1))) .leaf .leaf)
              (.node (some (.learnt [208, 932, 407, 266, 205, 22] [(3, some 29), (18, some 389), (26, some 207), (120, some 83), (125, some 410), (169, some 952), (220, some 750), (313, some 390), (321, some 590), (413, some 610), (254, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 5 7 1)))
              (.node (some (.orig (.gon5 2 4 6 7 8 2))) .leaf .leaf)
              (.node (some (.learnt [588, 392, 205, 932, 751, 387] [(338, some 388), (232, some 244), (306, some 935), (415, some 629), (160, some 27), (190, some 42), (103, none)])) .leaf .leaf)))))
      (.node (some (.orig (.sig 1 2 5 6 2)))
        (.node (some (.orig (.sig 1 3 5 6 3)))
          (.node (some (.orig (.sig 2 4 5 6 4)))
            (.node (some (.orig (.gon5 0 1 3 4 5 7)))
              (.node (some (.orig (.gon5 1 2 4 6 7 6))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 5 7 8 4))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 4 5 6 0)))
              (.node (some (.orig (.gon5 2 3 4 6 8 0))) .leaf .leaf)
              (.node (some (.learnt [1114, 225, 770, 932, 386] [(416, some 750), (418, some 755), (279, some 569), (323, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 5 7)))
            (.node (some (.orig (.gon5 0 2 3 4 5 2)))
              (.node (some (.orig (.gon5 1 3 5 7 8 1))) .leaf .leaf)
              (.node (some (.learnt [952, 571, 770, 47, 1115, 428, 209, 388, 406, 266, 22] [(83, some 467), (134, some 212), (267, some 246), (348, some 590), (367, some 752), (49, some 227), (52, some 245), (108, some 24), (119, some 26), (143, some 225), (145, some 66), (219, some 609), (229, some 568), (388, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 6 6)))
              (.node (some (.orig (.gon5 2 4 5 6 8 4))) .leaf .leaf)
              (.node (some (.learnt [933, 227, 409, 43, 265] [(167, some 29), (296, some 589), (314, some 388), (107, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 2 3 4 5 2)))
          (.node (some (.orig (.sig 3 5 6 7 7)))
            (.node (some (.orig (.gon5 0 1 3 6 7 1)))
              (.node (some (.orig (.gon5 1 3 4 5 7 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 5 6 7 8 5))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 4 5 6 7 1)))
              (.node (some (.orig (.gon5 2 3 5 7 8 2))) .leaf .leaf)
              (.node (some (.learnt [570, 569, 609, 267, 386, 22] [(65, some 409), (87, some 770), (121, some 206), (176, some 42), (317, some 427), (333, some 772), (127, some 208), (476, some 224), (37, some 226), (285, some 753), (288, some 755), (419, some 1115), (420, some 952), (170, some 29), (301, some 591), (107, some 389), (137, some 63), (177, some 49), (204, some 446), (344, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 4 7 0)))
            (.node (some (.orig (.gon5 0 2 3 6 8 0)))
              (.node (some (.orig (.gon5 2 3 4 5 6 7))) .leaf .leaf)
              (.node (some (.learnt [608, 228, 227, 571, 390, 22] [(329, some 411), (440, some 207), (125, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 6 7 6)))
              (.node (some (.orig (.gon5 2 5 6 7 8 7))) .leaf .leaf)
              (.node (some (.learnt [208, 933, 391, 588, 207, 22] [(26, some 407), (109, some 65), (127, some 426), (216, some 934), (312, some 750), (358, some 410), (422, some 790), (271, none)])) .leaf .leaf)))))))

private def certRL : BTree ClauseEntry :=
  (.node (some (.orig (.sig 0 1 3 5 3)))
    (.node (some (.orig (.sig 0 2 3 4 3)))
      (.node (some (.orig (.sig 1 2 3 5 1)))
        (.node (some (.orig (.sig 1 2 5 7 1)))
          (.node (some (.orig (.sig 2 3 4 6 2)))
            (.node (some (.orig (.gon5 0 1 2 5 6 7)))
              (.node (some (.orig (.gon5 1 2 4 5 6 1)))
                (.node (some (.learnt [208, 1114, 22, 387, 572, 205] [(18, some 389), (127, some 426), (131, some 430), (378, some 446), (70, some 588), (71, some 592), (385, some 933), (397, some 790), (410, some 608), (226, some 102), (250, some 391), (128, some 210), (185, some 42), (268, some 248), (103, some 26), (166, none)])) .leaf .leaf)
                .leaf)
              (.node (some (.orig (.gon5 3 4 5 6 7 2))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 4 5 6 0)))
              (.node (some (.orig (.gon5 2 3 4 5 7 3))) .leaf .leaf)
              (.node (some (.learnt [224, 933, 390, 264, 266, 446, 209, 211, 205, 22] [(229, some 568), (234, some 570), (383, some 751), (257, some 244), (447, some 590), (49, some 227), (50, some 231), (93, some 608), (242, some 588), (298, some 229), (409, some 1115), (204, some 48), (215, some 65), (373, some 413), (126, some 206), (139, some 27), (236, some 409), (371, some 770), (123, some 246), (290, none)])) .leaf .leaf)))
          (.node (some (.orig (.sig 4 5 6 7 5)))
            (.node (some (.orig (.gon5 0 1 4 5 6 1)))
              (.node (some (.orig (.gon5 1 3 4 5 8 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 4 5 6 7 8 0))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 4 6 7 8 0)))
              (.node (some (.orig (.gon5 2 3 6 7 8 2))) .leaf .leaf)
              (.node (some (.learnt [932, 1114, 771, 44, 390, 22] [(95, some 750), (226, some 102), (313, some 407), (117, some 206), (193, some 408), (266, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 3 5 7 4)))
          (.node (some (.orig (.sig 2 4 6 7 4)))
            (.node (some (.orig (.gon5 0 1 3 4 6 3)))
              (.node (some (.orig (.gon5 1 2 5 6 7 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 5 7 8 7))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 4 5 8 0)))
              (.node (some (.orig (.gon5 2 3 4 7 8 2))) .leaf .leaf)
              (.node (some (.learnt [750, 953, 28, 409, 388, 589, 207] [(76, some 406), (118, some 45), (231, some 226), (300, some 935), (301, some 591), (321, some 411), (423, some 791), (199, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 6 4)))
            (.node (some (.orig (.gon5 0 2 3 4 6 0)))
              (.node (some (.orig (.gon5 1 4 5 6 7 4))) .leaf .leaf)
              (.node (some (.learnt [426, 589, 751, 388, 406, 284, 932, 266, 211, 386, 22] [(29, some 208), (34, some 429), (200, some 46), (376, some 1114), (10, some 44), (431, some 770), (55, some 247), (225, some 85), (282, some 227), (402, some 571), (84, some 569), (108, some 24), (146, some 229), (229, some 224), (150, some 575), (337, some 467), (404, some 609), (134, some 212), (251, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 8 1)))
              (.node (some (.orig (.gon5 2 4 5 7 8 2))) .leaf .leaf)
              (.node (some (.learnt [1114, 770, 22, 387] [(224, some 84), (401, some 570), (418, some 755), (233, some 205), (316, some 426), (115, some 394), (324, some 406), (495, some 750), (256, some 207), (311, some 569), (105, some 63), (208, none)])) .leaf .leaf)))))
      (.node (some (.orig (.sig 1 2 3 8 5)))
        (.node (some (.orig (.sig 1 3 4 6 3)))
          (.node (some (.orig (.sig 2 3 6 7 2)))
            (.node (some (.orig (.gon5 0 1 3 4 5 1)))
              (.node (some (.orig (.gon5 1 2 4 5 7 7)))
                (.node (some (.learnt [] [(424, some 23), (494, some 386), (506, some 770), (326, some 571), (511, some 204), (15, some 206), (228, some 569), (238, some 573), (240, some 575), (266, some 409), (519, some 1114), (225, some 85), (308, some 247), (404, some 609), (419, some 754), (237, some 391), (341, some 429), (72, some 393), (73, some 447), (129, some 208), (132, some 210), (188, some 42), (258, some 427), (103, some 26), (163, some 245), (257, some 750), (417, some 933), (501, some 588), (200, some 46), (282, some 227), (391, some 935), (108, some 24), (146, some 229), (251, some 213), (381, some 467), (134, none)])) .leaf .leaf)
                .leaf)
              (.node (some (.orig (.gon5 3 4 5 6 8 5))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 5 6 7 0)))
              (.node (some (.orig (.gon5 2 3 4 6 7 3))) .leaf .leaf)
              (.node (some (.learnt [265, 389, 1115, 588, 750, 386] [(309, some 933), (384, some 573), (181, some 42), (335, some 790), (423, some 934), (107, some 28), (168, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 4 4)))
            (.node (some (.orig (.gon5 0 1 5 6 8 1)))
              (.node (some (.orig (.gon5 1 3 5 6 7 1))) .leaf .leaf)
              (.node (some (.orig .wlog)) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 5 6)))
              (.node (some (.orig (.gon5 2 4 5 6 7 5))) .leaf .leaf)
              (.node (some (.learnt [226, 569, 571, 390, 609, 267, 205, 22] [(19, some 389), (37, some 225), (481, some 24), (157, some 229), (486, some 1114), (219, some 67), (402, some 771), (304, some 246), (145, some 27), (281, some 588), (409, some 933), (487, some 408), (179, some 45), (236, some 207), (264, some 410), (357, some 426), (479, some 82), (120, some 208), (243, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 5 6 7 2)))
          (.node (some (.orig (.sig 3 4 6 7 5)))
            (.node (some (.orig (.gon5 0 1 3 5 6 1)))
              (.node (some (.orig (.gon5 1 3 4 5 6 3))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 5 6 7 8 0))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 5 6 8 0)))
              (.node (some (.orig (.gon5 2 3 5 6 7 7))) .leaf .leaf)
              (.node (some (.learnt [1114, 568, 43, 751, 755, 388, 207, 609, 267, 386, 22] [(418, some 770), (266, some 409), (471, some 426), (317, some 570), (289, some 225), (135, some 24), (229, some 209), (131, some 430), (365, some 772), (378, some 446), (406, some 628), (159, some 231), (191, some 393), (252, some 211), (340, some 933), (128, some 103), (226, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 4 5 7)))
            (.node (some (.orig (.gon5 0 2 3 5 6 1)))
              (.node (some (.orig (.gon5 2 3 4 5 6 2))) .leaf .leaf)
              (.node (some (.learnt [228, 571, 227, 608, 207, 22] [(156, some 24), (236, some 409), (251, some 213), (134, some 466), (155, some 593), (375, some 772), (392, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 5 7 6)))
              (.node (some (.orig (.gon5 2 5 6 7 8 0))) .leaf .leaf)
              (.node (some (.learnt [393, 590, 1115, 406, 409, 772, 209, 22] [(319, some 752), (421, some 953), (217, some 64), (174, some 44), (122, some 30), (171, some 285), (253, some 205), (275, some 429), (349, some 395), (115, none)])) .leaf .leaf))))))
    (.node (some (.orig (.sig 0 3 5 6 2)))
      (.node (some (.orig (.sig 1 2 3 6 1)))
        (.node (some (.orig (.sig 1 2 6 7 2)))
          (.node (some (.orig (.sig 2 3 4 8 4)))
            (.node (some (.orig (.gon5 0 1 2 6 7 0)))
              (.node (some (.orig (.gon5 1 2 4 5 7 1)))
                (.node (some (.learnt [750, 406, 753, 447, 588, 209, 22, 387, 572, 574, 205] [(312, some 391), (515, some 388), (232, some 244), (245, some 591), (307, some 953), (412, some 611), (162, some 27), (189, some 42), (103, none)])) .leaf .leaf)
                .leaf)
              (.node (some (.orig (.gon5 3 4 5 6 7 6))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 4 6 7 0)))
              (.node (some (.orig (.gon5 2 3 4 5 8 2))) .leaf .leaf)
              (.node (some (.learnt [1114, 588, 608, 386, 205] [(351, some 390), (403, some 575), (408, some 932), (69, some 388), (182, some 42), (244, some 264), (107, some 28), (167, none)])) .leaf .leaf)))
          (.node (some (.orig (.sig 4 6 7 8 4)))
            (.node (some (.orig (.gon5 0 1 4 6 7 1)))
              (.node (some (.orig (.gon5 1 3 4 6 7 6))) .leaf .leaf)
              (.node (some (.orig (.gon5 4 5 6 7 8 4))) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 5 1)))
              (.node (some (.orig (.gon5 2 4 5 6 7 1))) .leaf .leaf)
              (.node (some (.learnt [406, 1114, 25, 226, 228, 569, 571, 267, 22] [(117, some 206), (236, some 409), (371, some 770), (483, some 750), (383, some 933), (226, some 102), (376, some 426), (128, some 210), (243, some 209), (131, some 430), (365, some 772), (378, some 446), (406, some 628), (159, some 231), (252, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 4 5 7 5)))
          (.node (some (.orig (.sig 3 4 5 6 1)))
            (.node (some (.orig (.gon5 0 1 3 4 7 1)))
              (.node (some (.orig (.gon5 1 2 5 6 8 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 6 7 8 3))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 4 7 8 0)))
              (.node (some (.orig (.gon5 2 3 5 6 7 3))) .leaf .leaf)
              (.node (some (.learnt [608, 267, 386, 205, 22] [(297, some 228), (451, some 206), (457, some 588), (46, some 264), (91, some 933), (241, some 389), (466, some 24), (5, some 30), (146, some 84), (152, some 227), (158, some 611), (231, some 407), (48, some 590), (413, some 953), (367, some 752), (388, some 569), (323, some 754), (467, some 1114), (171, some 285), (225, some 771), (269, some 411), (325, some 570), (143, some 225), (229, some 209), (287, some 572), (405, some 791), (131, some 430), (369, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 8 5)))
            (.node (some (.orig (.gon5 0 2 3 4 6 7)))
              (.node (some (.orig (.gon5 1 4 6 7 8 1))) .leaf .leaf)
              (.node (some (.learnt [406, 284, 932, 266, 446, 211, 386, 22] [(60, some 389), (117, some 206), (263, some 411), (338, some 588), (355, some 750), (432, some 426), (317, some 570), (434, some 568), (279, some 225), (435, some 752), (53, some 249), (388, some 608), (394, some 953), (42, some 231), (51, some 229), (169, some 28), (243, some 209), (3, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 5 6 6)))
              (.node (some (.orig (.gon5 2 4 6 7 8 1))) .leaf .leaf)
              (.node (some (.learnt [208, 1115, 406, 770, 207, 22, 387] [(109, some 65), (129, some 428), (359, some 408), (27, some 210), (79, some 752), (270, some 773), (278, some 447), (421, some 953), (217, some 590), (343, some 389), (386, some 570), (106, some 204), (233, none)])) .leaf .leaf)))))
      (.node (some (.orig (.sig 1 2 4 6 4)))
        (.node (some (.orig (.sig 1 3 5 6 2)))
          (.node (some (.orig (.sig 2 4 5 6 2)))
            (.node (some (.orig (.gon5 0 1 3 4 5 6)))
              (.node (some (.orig (.gon5 1 2 4 6 7 5))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 5 7 8 3))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 6 7 8 0)))
              (.node (some (.orig (.gon5 2 3 4 6 7 7))) .leaf .leaf)
              (.node (some (.learnt [224, 952, 24, 388, 608, 207] [(104, some 45), (135, some 568), (149, some 574), (388, some 753), (403, some 1114), (98, some 791), (199, some 410), (223, some 82), (269, some 284), (329, some 390), (171, some 31), (175, some 42), (111, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 5 4)))
            (.node (some (.orig (.gon5 0 2 3 4 5 0)))
              (.node (some (.orig (.gon5 1 3 5 6 8 1))) .leaf .leaf)
              (.node (some (.learnt [210, 266, 392, 205, 386, 22] [(20, some 229), (21, some 391), (124, some 85), (128, some 103), (132, some 446), (133, some 448), (332, some 572), (73, some 608), (286, some 225), (425, some 790), (213, some 63), (398, some 592), (249, some 389), (344, some 590), (49, some 227), (50, some 231), (426, some 1114), (353, some 394), (379, some 430), (23, some 214), (35, some 268), (59, some 952), (427, some 409), (80, some 770), (121, some 206), (231, some 407), (362, some 752), (394, some 569), (402, some 571), (205, some 750), (317, some 427), (417, some 933), (81, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 6 5)))
              (.node (some (.orig (.gon5 2 4 5 6 8 2))) .leaf .leaf)
              (.node (some (.learnt [408, 571, 227, 231, 609, 245, 207] [(491, some 1114), (94, some 628), (159, some 25), (302, some 229), (402, some 771), (40, some 225), (104, some 45), (196, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 2 3 4 5 0)))
          (.node (some (.orig (.sig 3 5 6 7 6)))
            (.node (some (.orig (.gon5 0 1 3 6 7 0)))
              (.node (some (.orig (.gon5 1 3 4 5 6 7))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 5 6 7 8 4))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 4 5 6 7 0)))
              (.node (some (.orig (.gon5 2 3 5 7 8 0))) .leaf .leaf)
              (.node (some (.learnt [224, 570, 209, 207, 773, 569, 267, 22] [(142, some 24), (234, some 211), (273, some 446), (133, some 448), (475, some 406), (231, some 226), (260, some 753), (420, some 952), (4, some 28), (170, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 4 6 7)))
            (.node (some (.orig (.gon5 0 2 3 6 7 0)))
              (.node (some (.orig (.gon5 2 3 4 5 6 6))) .leaf .leaf)
              (.node (some (.learnt [24, 228, 770, 588, 224, 446, 205] [(104, some 45), (112, some 49), (156, some 608), (196, some 408), (204, some 1114), (314, some 388), (411, some 592), (249, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 6 7 5)))
              (.node (some (.orig (.gon5 2 5 6 7 8 4))) .leaf .leaf)
              (.node (some (.learnt [932, 588, 393, 22, 771] [(214, some 64), (339, some 426), (408, some 1114), (109, some 208), (258, some 246), (308, none)])) .leaf .leaf)))))))

private def certRR : BTree ClauseEntry :=
  (.node (some (.orig (.sig 0 1 5 6 1)))
    (.node (some (.orig (.sig 0 2 4 5 2)))
      (.node (some (.orig (.sig 1 2 3 5 3)))
        (.node (some (.orig (.sig 1 2 5 7 5)))
          (.node (some (.orig (.sig 2 3 4 6 5)))
            (.node (some (.orig (.gon5 0 1 2 5 7 5)))
              (.node (some (.orig (.gon5 1 2 4 5 6 5)))
                (.node (some (.learnt [446, 406, 588, 933, 426, 1114, 568, 22, 771, 387, 205] [(132, some 210), (204, some 48), (242, some 226), (11, some 46), (513, some 750), (221, some 83), (303, some 245), (119, some 26), (140, some 25), (164, some 247), (232, some 389), (237, some 391), (345, some 934), (351, some 608), (422, some 790), (112, some 228), (166, some 249), (291, none)])) .leaf .leaf)
                .leaf)
              (.node (some (.orig (.gon5 3 4 5 6 7 4))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 4 5 7 0)))
              (.node (some (.orig (.gon5 2 3 4 5 7 7))) .leaf .leaf)
              (.node (some (.learnt [266, 386, 205, 22] [(248, some 393), (428, some 210), (274, some 447), (443, some 932), (57, some 265), (82, some 427), (127, some 208), (244, some 391), (448, some 224), (283, some 571), (286, some 573), (325, some 770), (335, some 790), (385, some 589), (242, some 226), (305, some 247), (449, some 1115), (204, some 48), (351, some 608), (123, some 26), (166, some 249), (291, some 229), (112, some 24), (136, some 569), (140, some 82), (221, some 751), (310, none)])) .leaf .leaf)))
          (.node (some (.orig (.sig 4 5 7 8 4)))
            (.node (some (.orig (.gon5 0 1 4 5 7 1)))
              (.node (some (.orig (.gon5 1 3 4 6 7 3))) .leaf .leaf)
              (.node (some (.orig (.gon5 4 5 6 7 8 2))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 5 6 7 8 0)))
              (.node (some (.orig (.gon5 2 3 6 7 8 7))) .leaf .leaf)
              (.node (some (.learnt [210, 209, 406, 25, 569, 267, 22] [(273, some 446), (475, some 449), (133, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 3 5 7 7)))
          (.node (some (.orig (.sig 2 5 6 7 5)))
            (.node (some (.orig (.gon5 0 1 3 4 6 6)))
              (.node (some (.orig (.gon5 1 2 5 6 7 5))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 6 7 8 1))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 4 6 8 0)))
              (.node (some (.orig (.gon5 2 3 5 6 7 0))) .leaf .leaf)
              (.node (some (.learnt [24, 932, 388, 589, 229, 608, 265, 207, 386, 267, 205, 22] [(465, some 770), (88, some 571), (317, some 427), (376, some 1114), (200, some 46), (308, some 247), (108, some 226), (282, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 7 0)))
            (.node (some (.orig (.gon5 0 2 3 4 6 4)))
              (.node (some (.orig (.gon5 1 4 5 6 8 1))) .leaf .leaf)
              (.node (some (.learnt [568, 571, 388, 406, 410, 207, 266, 446, 386, 22] [(318, some 752), (323, some 754), (53, some 249), (433, some 224), (41, some 246), (43, some 573), (54, some 771), (293, some 773), (322, some 429), (418, some 1114), (421, some 953), (129, some 208), (203, some 46), (429, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 5 6 2)))
              (.node (some (.orig (.gon5 2 4 5 7 8 7))) .leaf .leaf)
              (.node (some (.learnt [750, 770, 1115, 22, 387] [(497, some 932), (227, some 103), (309, some 265), (377, some 427), (316, some 571), (87, some 609), (209, some 62), (105, some 206), (259, some 409), (327, some 393), (74, some 447), (114, some 204), (132, some 210), (228, some 569), (244, some 391), (257, some 244), (188, some 42), (103, some 26), (161, some 247), (163, some 755), (267, some 213), (400, some 629), (75, some 467), (134, none)])) .leaf .leaf)))))
      (.node (some (.orig (.sig 1 2 4 5 3)))
        (.node (some (.orig (.sig 1 3 4 7 0)))
          (.node (some (.orig (.sig 2 3 6 7 6)))
            (.node (some (.orig (.gon5 0 1 3 4 5 4)))
              (.node (some (.orig (.gon5 1 2 4 6 7 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 5 7 8 1))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 5 6 8 0)))
              (.node (some (.orig (.gon5 2 3 4 6 7 5))) .leaf .leaf)
              (.node (some (.learnt [568, 1115, 428, 772, 571, 24, 388, 386] [(318, some 752), (421, some 953), (203, some 46), (348, some 590), (108, some 226), (173, some 62), (299, some 284), (144, some 30), (171, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 5 0)))
            (.node (some (.orig (.gon5 0 1 5 7 8 1)))
              (.node (some (.orig (.gon5 1 3 5 6 7 5))) .leaf .leaf)
              (.node (some (.learnt [1114, 224, 226, 230, 102, 447, 449, 791, 392, 22] [(100, some 770), (226, some 932), (328, some 409), (340, some 427), (121, some 206), (127, some 208), (229, some 568), (231, some 407), (247, some 429), (362, some 752), (380, some 952), (394, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 6 2)))
              (.node (some (.orig (.gon5 2 4 5 6 7 7))) .leaf .leaf)
              (.node (some (.learnt [206, 386, 571, 390, 227, 609, 267, 209, 205, 22] [(25, some 406), (121, some 408), (126, some 412), (313, some 751), (68, some 574), (489, some 389), (314, some 588), (45, some 228), (296, some 933), (302, some 1115), (416, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 5 6 7 6)))
          (.node (some (.orig (.sig 3 5 6 7 3)))
            (.node (some (.orig (.gon5 0 1 3 5 7 1)))
              (.node (some (.orig (.gon5 1 3 4 5 6 5))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 5 6 7 8 2))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 6 7 8 0)))
              (.node (some (.orig (.gon5 2 3 5 6 8 2))) .leaf .leaf)
              (.node (some (.learnt [568, 386, 609, 267, 22] [(61, some 389), (62, some 407), (117, some 206), (172, some 42), (310, some 750), (323, some 754), (472, some 1114), (302, some 229), (404, some 574), (417, some 933), (453, some 588), (45, some 227), (56, some 264), (236, some 409), (473, some 224), (40, some 571), (150, some 25), (317, some 427), (108, some 47), (200, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 4 6 3)))
            (.node (some (.orig (.gon5 0 2 3 5 7 0)))
              (.node (some (.orig (.gon5 2 3 4 5 6 4))) .leaf .leaf)
              (.node (some (.learnt [24, 932, 571, 227, 410, 750, 266, 386] [(441, some 790), (423, some 934), (300, some 589), (338, some 388), (384, some 573), (147, some 224), (181, some 42), (283, some 264), (107, some 28), (168, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 6 7 1)))
              (.node (some (.orig (.gon5 2 5 6 7 8 2))) .leaf .leaf)
              (.node (some (.learnt [770, 22, 387] [(496, some 1114), (498, some 750), (96, some 933), (311, some 569), (499, some 206), (256, some 407), (500, some 208), (503, some 408), (27, some 210), (270, some 773), (278, some 447), (505, some 570), (233, some 205), (17, some 388), (114, some 392), (343, some 591), (504, none)])) .leaf .leaf))))))
    (.node (some (.orig (.sig 1 2 3 4 1)))
      (.node (some (.orig (.sig 1 2 3 7 5)))
        (.node (some (.orig (.sig 1 3 4 5 7)))
          (.node (some (.orig (.sig 2 3 5 6 4)))
            (.node (some (.orig (.gon5 0 1 2 7 8 0)))
              (.node (some (.orig (.gon5 1 2 4 5 7 5)))
                (.node (some (.learnt [426, 1114, 209, 568, 22, 572, 574, 771, 387, 408, 205, 207] [(376, some 932), (385, some 589), (517, some 406), (260, some 753), (389, some 609), (218, some 66), (351, some 390), (178, some 44), (244, some 264), (118, some 28), (167, none)])) .leaf .leaf)
                .leaf)
              (.node (some (.orig (.gon5 3 4 5 6 8 1))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 2 4 6 8 2)))
              (.node (some (.orig (.gon5 2 3 4 6 7 1))) .leaf .leaf)
              (.node (some (.learnt [224, 24, 408, 229, 608] [(39, some 570), (88, some 771), (104, some 45), (196, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 4 0)))
            (.node (some (.orig (.gon5 0 1 4 7 8 1)))
              (.node (some (.orig (.gon5 1 3 4 7 8 0))) .leaf .leaf)
              (.node (some (.orig (.gon5 4 5 6 7 8 6))) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 5 3)))
              (.node (some (.orig (.gon5 2 4 5 6 7 3))) .leaf .leaf)
              (.node (some (.learnt [1114, 25, 226, 228, 388, 569, 571, 609, 267, 390, 205, 22] [(484, some 406), (231, some 207), (313, some 751), (2, some 45), (121, some 408), (126, some 412), (314, some 588), (373, some 446), (485, some 770), (328, some 392), (22, some 230), (159, some 629), (414, some 935), (222, some 82), (364, some 426), (120, some 208), (243, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 1 4 6 7 3)))
          (.node (some (.orig (.sig 3 4 5 7 1)))
            (.node (some (.orig (.gon5 0 1 3 4 8 1)))
              (.node (some (.orig (.gon5 1 2 6 7 8 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 6 7 8 6))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 5 6 7 0)))
              (.node (some (.orig (.gon5 2 3 5 6 7 5))) .leaf .leaf)
              (.node (some (.learnt [226, 213, 933, 225, 426, 751, 386] [(469, some 572), (148, some 25), (295, some 791), (422, some 935), (108, some 47), (202, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 4 5 3)))
            (.node (some (.orig (.gon5 0 2 3 4 8 0)))
              (.node (some (.orig (.gon5 2 3 4 5 6 0))) .leaf .leaf)
              (.node (some (.learnt [952, 932, 407, 428, 752, 284, 386, 205, 22] [(98, some 791), (335, some 572), (368, some 413), (384, some 588), (126, some 206), (231, some 226), (241, some 389), (299, some 591), (348, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 5 7 2)))
              (.node (some (.orig (.gon5 2 4 6 7 8 4))) .leaf .leaf)
              (.node (some (.learnt [213, 953, 27, 244, 770] [(261, some 752), (267, some 246), (421, some 772), (165, none)])) .leaf .leaf)))))
      (.node (some (.orig (.sig 1 2 5 6 3)))
        (.node (some (.orig (.sig 1 3 5 6 7)))
          (.node (some (.orig (.sig 2 4 5 6 7)))
            (.node (some (.orig (.gon5 0 1 3 4 6 0)))
              (.node (some (.orig (.gon5 1 2 4 6 8 1))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 4 5 7 8 5))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 3 4 5 6 7)))
              (.node (some (.orig (.gon5 2 3 4 6 8 2))) .leaf .leaf)
              (.node (some (.learnt [568, 225, 1115, 571, 772, 24, 388, 608, 386] [(172, some 42), (458, some 428), (322, some 572), (341, some 390), (111, some 30), (171, some 285), (292, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 3 6 0)))
            (.node (some (.orig (.gon5 0 2 3 4 5 4)))
              (.node (some (.orig (.gon5 1 3 6 7 8 1))) .leaf .leaf)
              (.node (some (.learnt [568, 571, 953, 47, 386] [(173, some 62), (211, some 773), (318, some 752), (421, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 4 7 1)))
              (.node (some (.orig (.gon5 2 4 5 6 8 7))) .leaf .leaf)
              (.node (some (.learnt [386, 22] [(102, some 204), (450, some 266), (468, some 608), (250, some 391), (474, some 568), (477, some 570), (488, some 226), (16, some 208), (38, some 244), (47, some 230), (490, some 206), (492, some 408), (236, some 228), (259, some 264), (266, some 771), (302, some 1115), (418, some 755), (157, some 25), (224, some 84), (180, some 42), (493, some 933), (416, some 750), (461, some 225), (104, some 45), (195, some 406), (256, none)])) .leaf .leaf))))
        (.node (some (.orig (.sig 2 3 4 5 4)))
          (.node (some (.orig (.sig 3 6 7 8 5)))
            (.node (some (.orig (.gon5 0 1 3 6 8 1)))
              (.node (some (.orig (.gon5 1 3 4 5 7 6))) .leaf .leaf)
              (.node (some (.orig (.gon5 3 5 6 7 8 6))) .leaf .leaf))
            (.node (some (.orig (.gon5 0 4 5 6 8 0)))
              (.node (some (.orig (.gon5 2 3 5 7 8 3))) .leaf .leaf)
              (.node (some (.learnt [406, 409, 770, 44, 609, 22] [(117, some 206), (195, some 754), (236, some 228), (302, some 1115), (418, none)])) .leaf .leaf)))
          (.node (some (.orig (.gon5 0 1 2 4 8 0)))
            (.node (some (.orig (.gon5 0 2 3 7 8 0)))
              (.node (some (.orig (.gon5 2 3 4 5 7 0))) .leaf .leaf)
              (.node (some (.learnt [228, 770, 227, 588, 571, 224, 390, 446, 205, 22] [(444, some 24), (155, some 593), (445, some 608), (411, some 1115), (371, some 408), (373, some 413), (126, some 206), (236, none)])) .leaf .leaf))
            (.node (some (.orig (.gon5 1 2 3 6 8 1)))
              (.node (some (.orig (.gon5 3 4 5 6 7 0))) .leaf .leaf)
              (.node (some (.learnt [751, 933, 935, 391, 588, 395, 207, 22] [(417, some 1115), (422, some 790), (271, some 411), (303, some 245), (330, some 609), (352, some 446), (218, some 66), (12, some 64), (113, some 210), (138, some 26), (166, some 249), (268, none)])) .leaf .leaf)))))))

private def certTree : BTree ClauseEntry :=
  .node (some (.orig (.sig 0 1 2 3 0)))
    (.node (some (.orig (.sig 0 1 2 3 2))) certLL certLR)
    (.node (some (.orig (.sig 0 1 2 4 4))) certRL certRR)

private def getClause (k : Nat) : Option (List Nat) :=
  match certTree.getAux 11 k with
  | none => none
  | some e => entryClause e

private def checkHints (bound : Nat) : List Nat → List (Nat × Option Nat) → Bool
  | _, [] => false
  | known, (hid, none) :: _ =>
    if hid < bound then
      match getClause hid with
      | none => false
      | some hc => hc.all (fun l => known.contains (negLit l))
    else false
  | known, (hid, some u) :: rest =>
    if hid < bound then
      match getClause hid with
      | none => false
      | some hc =>
        if hc.all (fun l => l == u || known.contains (negLit l)) then
          checkHints bound (u :: known) rest
        else false
    else false

private lemma checkHints_sound (col : Fin 9 → Fin 9 → Fin 9 → Bool)
    (bound : Nat)
    (hprev : ∀ j < bound, ∀ c, getClause j = some c → clauseSat col c)
    (known : List Nat) (hints : List (Nat × Option Nat))
    (hknown : ∀ l ∈ known, litSat col l)
    (hok : checkHints bound known hints = true) : False := by
  induction hints generalizing known with
  | nil => simp [checkHints] at hok
  | cons h rest ih =>
    rcases h with ⟨hid, opt⟩
    cases opt with
    | none =>
      simp only [checkHints] at hok
      split_ifs at hok with hlt
      cases hg : getClause hid with
      | none => rw [hg] at hok; exact Bool.noConfusion hok
      | some hc =>
        rw [hg] at hok
        dsimp only at hok
        obtain ⟨l, hl_mem, hl_sat⟩ := hprev hid hlt hc hg
        have hall := List.all_eq_true.mp hok l hl_mem
        have hmem : negLit l ∈ known := List.contains_iff_mem.mp hall
        exact not_litSat_of_negLit col hl_sat (hknown (negLit l) hmem)
    | some u =>
      simp only [checkHints] at hok
      split_ifs at hok with hlt
      cases hg : getClause hid with
      | none => rw [hg] at hok; exact Bool.noConfusion hok
      | some hc =>
        rw [hg] at hok
        dsimp only at hok
        split_ifs at hok with hall
        · have hu : litSat col u := by
            obtain ⟨l, hl_mem, hl_sat⟩ := hprev hid hlt hc hg
            have hl_ok := List.all_eq_true.mp hall l hl_mem
            simp only [Bool.or_eq_true, beq_iff_eq] at hl_ok
            rcases hl_ok with rfl | hcont
            · exact hl_sat
            · exact absurd (hknown (negLit l) (List.contains_iff_mem.mp hcont))
                (fun hn => not_litSat_of_negLit col hl_sat hn)
          refine ih (u :: known) ?_ hok
          intro l hl
          simp only [List.mem_cons] at hl
          rcases hl with rfl | hl'
          · exact hu
          · exact hknown l hl'

private def validIndex (idx : Nat) : Bool :=
  match certTree.getAux 11 idx with
  | none => false
  | some (.orig o) => (origClause o).isSome
  | some (.learnt cl hints) => checkHints idx (cl.map negLit) hints

private def checkRange : Nat → Nat → Bool
  | _, 0 => true
  | start, cnt + 1 => validIndex start && checkRange (start + 1) cnt

private lemma checkRange_sound (start cnt : Nat) (h : checkRange start cnt = true) :
    ∀ k, start ≤ k → k < start + cnt → validIndex k = true := by
  induction cnt generalizing start with
  | zero => intro k h1 h2; omega
  | succ cnt ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro k h1 h2
    by_cases heq : k = start
    · subst heq; exact h.1
    · exact ih (start + 1) h.2 k (by omega) (by omega)

private theorem valid_chunk_0 : checkRange 0 40 = true := by decide
private theorem valid_chunk_40 : checkRange 40 40 = true := by decide
private theorem valid_chunk_80 : checkRange 80 40 = true := by decide
private theorem valid_chunk_120 : checkRange 120 40 = true := by decide
private theorem valid_chunk_160 : checkRange 160 40 = true := by decide
private theorem valid_chunk_200 : checkRange 200 40 = true := by decide
private theorem valid_chunk_240 : checkRange 240 40 = true := by decide
private theorem valid_chunk_280 : checkRange 280 40 = true := by decide
private theorem valid_chunk_320 : checkRange 320 40 = true := by decide
private theorem valid_chunk_360 : checkRange 360 40 = true := by decide
private theorem valid_chunk_400 : checkRange 400 40 = true := by decide
private theorem valid_chunk_440 : checkRange 440 40 = true := by decide
private theorem valid_chunk_480 : checkRange 480 40 = true := by decide
private theorem valid_chunk_520 : checkRange 520 1 = true := by decide

private lemma valid_all (idx : Nat) (hidx : idx < 521) : validIndex idx = true :=
  if h0 : idx < 40 then
    checkRange_sound 0 40 valid_chunk_0 idx (by omega) (by omega)
  else
  if h40 : idx < 80 then
    checkRange_sound 40 40 valid_chunk_40 idx (by omega) (by omega)
  else
  if h80 : idx < 120 then
    checkRange_sound 80 40 valid_chunk_80 idx (by omega) (by omega)
  else
  if h120 : idx < 160 then
    checkRange_sound 120 40 valid_chunk_120 idx (by omega) (by omega)
  else
  if h160 : idx < 200 then
    checkRange_sound 160 40 valid_chunk_160 idx (by omega) (by omega)
  else
  if h200 : idx < 240 then
    checkRange_sound 200 40 valid_chunk_200 idx (by omega) (by omega)
  else
  if h240 : idx < 280 then
    checkRange_sound 240 40 valid_chunk_240 idx (by omega) (by omega)
  else
  if h280 : idx < 320 then
    checkRange_sound 280 40 valid_chunk_280 idx (by omega) (by omega)
  else
  if h320 : idx < 360 then
    checkRange_sound 320 40 valid_chunk_320 idx (by omega) (by omega)
  else
  if h360 : idx < 400 then
    checkRange_sound 360 40 valid_chunk_360 idx (by omega) (by omega)
  else
  if h400 : idx < 440 then
    checkRange_sound 400 40 valid_chunk_400 idx (by omega) (by omega)
  else
  if h440 : idx < 480 then
    checkRange_sound 440 40 valid_chunk_440 idx (by omega) (by omega)
  else
  if h480 : idx < 520 then
    checkRange_sound 480 40 valid_chunk_480 idx (by omega) (by omega)
  else
  if h520 : idx < 521 then
    checkRange_sound 520 1 valid_chunk_520 idx (by omega) (by omega)
  else
    by omega

private theorem last_clause_empty : getClause 520 = some [] := by decide

private lemma all_clauses_sat (col : Fin 9 → Fin 9 → Fin 9 → Bool)
    (hsig : ∀ a b c d, a < b → b < c → c < d →
      ((col a b c = col a b d ∧ col a b d = col a c d) ∨
       (col a b c = col a b d ∧ col a c d = col b c d) ∨
       (col a b d = col a c d ∧ col a c d = col b c d)))
    (hno5 : ∀ T : Finset (Fin 9), T.card = 5 →
      ¬ ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
        col a b c = col a b d ∧ col a c d = col b c d)
    (hwlog : col 0 1 2 = false) :
    ∀ idx < 521, ∀ c, getClause idx = some c → clauseSat col c := by
  intro idx
  refine Nat.strongRecOn idx ?_
  intro n ih hn c hc
  have hv := valid_all n hn
  unfold validIndex at hv
  unfold getClause at hc
  cases hg : certTree.getAux 11 n with
  | none => rw [hg] at hc; cases hc
  | some e =>
    rw [hg] at hv hc
    cases e with
    | orig o =>
      exact origClause_sound col hsig hno5 hwlog o c hc
    | learnt cl hints =>
      simp only [entryClause, Option.some.injEq] at hc
      subst hc
      by_contra hnc
      refine checkHints_sound col n (fun j hj => ih j hj (lt_trans hj hn))
        (cl.map negLit) hints ?_ hv
      intro l hl
      obtain ⟨l', hl'mem, rfl⟩ := List.mem_map.mp hl
      exact litSat_negLit_of_not col (fun hs => hnc ⟨l', hl'mem, hs⟩)

private theorem solve_wlog (col : Fin 9 → Fin 9 → Fin 9 → Bool)
    (hsig : ∀ a b c d, a < b → b < c → c < d →
      ((col a b c = col a b d ∧ col a b d = col a c d) ∨
       (col a b c = col a b d ∧ col a c d = col b c d) ∨
       (col a b d = col a c d ∧ col a c d = col b c d)))
    (hwlog : col 0 1 2 = false) :
    ∃ T : Finset (Fin 9), T.card = 5 ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
        col a b c = col a b d ∧ col a c d = col b c d := by
  by_contra hno5
  have hno5' : ∀ T : Finset (Fin 9), T.card = 5 →
      ¬ ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
        col a b c = col a b d ∧ col a c d = col b c d :=
    fun T hcard hpoly => hno5 ⟨T, hcard, hpoly⟩
  have hemp := all_clauses_sat col hsig hno5' hwlog 520 (by decide) [] last_clause_empty
  obtain ⟨_, hmem, _⟩ := hemp
  cases hmem

end MO396018H2Proof

theorem OMA.solution : OMA.R_mo_396018_R1.H2 := by
  intro col
  dsimp only
  intro hsig
  cases h0 : col 0 1 2
  · exact MO396018H2Proof.solve_wlog col hsig h0
  · let col' : Fin 9 → Fin 9 → Fin 9 → Bool := fun a b c => !(col a b c)
    have hsig' : ∀ a b c d, a < b → b < c → c < d →
        ((col' a b c = col' a b d ∧ col' a b d = col' a c d) ∨
         (col' a b c = col' a b d ∧ col' a c d = col' b c d) ∨
         (col' a b d = col' a c d ∧ col' a c d = col' b c d)) := by
      intro a b c d hab hbc hcd
      rcases hsig a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg (!·) h1, congrArg (!·) h2⟩
      · exact Or.inr (Or.inl ⟨congrArg (!·) h1, congrArg (!·) h2⟩)
      · exact Or.inr (Or.inr ⟨congrArg (!·) h1, congrArg (!·) h2⟩)
    have h0' : col' 0 1 2 = false := by simp [col', h0]
    obtain ⟨T, hcard, hpoly⟩ := MO396018H2Proof.solve_wlog col' hsig' h0'
    refine ⟨T, hcard, ?_⟩
    intro a ha b hb c hc d hd hab hbc hcd
    obtain ⟨h1, h2⟩ := hpoly a ha b hb c hc d hd hab hbc hcd
    exact ⟨Bool.not_inj h1, Bool.not_inj h2⟩
