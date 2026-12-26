import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

private def checkAll (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat))
    (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m (L ++ C)) with
  | none => false
  | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

theorem refute (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat)) (chunks : List Nat)
    (h : checkAll depth bits mask perChunkM1 steps fuel m L C chunks = true) (a : Nat → Bool)
    (hL : ∀ cl ∈ L, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    False := by
  have hAll : ∀ cl ∈ filterMask m (L ++ C), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h1 | h2
    · exact hL cl h1
    · exact hC cl h2
  unfold checkAll at h
  cases hload : loadTree depth (filterMask m (L ++ C)) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ fuel (loadTree_all hAll hload) h
set_option maxRecDepth 100000 in
private def cert0 : List Nat := [
  0xa4400a4292a4000a2ac1a4690002c1a428a00289a2a8900288b0689a2400b0688a2000a629b42108002c1a5e99421080029ba769b00299b069ca6c00b069ba6400a6299a6000a5ec1a6298002c1a5e97,
  0xa7800a469d7c9f2002c1af69d00288a294150400b06974d936000541493a14800b0699a713a4e800b069ea7000334ce6f14010a9b00288a294050000a4692a61bc6f000b06bba6000b06b3a4800b06bc,
  0xa6a398e400b069a4e138002c1a6a9a0013b6dd462f2bc00288a654651800a7ebb6ddb7002c1afebb002c1a7e9f002c1a653b4ec00a4a9d9826000292a625e97800a62b37c1f0002c1b02b300078215f2,
  0xa82a1a8000a7ec1a82a0002c09f27c0028aa229622c8e58ec0002c1a5a9600239af6bf29ca88b62d002c1a5e99572bf000a229619af400260a32956e29400a2a9c5b96e0029ca6ac1284a257ca2002c1,
  0x81204002bbacdff7fc008b60c1d260002bba4a9d7962d001f01ba5e9804c1360b832bc171383162d9f20b0027ca86c2a96a9b0ec49f000a2292aa2c400288a4aa7b0c00a82a3b0800a82a2a8400a7ec1,
  0xa4a986f5bd00292a61be6f8002087c20e604d14213c5184a6000297a229650942002c1a5e994d1340007ca788220e0b1304daf04f9806e7fe041d03c824667d9fb1de600029d7edfb002917d9f6002b3,
  0x9581c82c00aee5695800a4abb9364d0029faee4791c003c0ea6819e92c28095b0b1400a4a9892e4b00298a46be6799e00298afab3681a0002c1afabe0029daedf87e000a7e9d76ddb001bd500ba9f000,
  0x20e0b2207a0ee607c9b76f86e1984f139ff7b6091d20b00298a45ed7b400a7692a45e3980002207f1e9f322000a469d7cdf30007ca788220e0b981bc6f9411483b9f0bc76c511a134519f816ac591e4d,
  0x11c3f129b8b1c00a7eb36e1b80029d7e5f90003b0f1b76e84f122184dc5c86000b069aa71374dc00a78881e83b0f2607c9ba1984896888001db9683b0f0486eac60029f6e9ba0029face5a968001f29e,
  0x5c400a65735cc00af55eafd062b61b57800b06975795e002c98f50241a83b2800b063d8f400b0aa5b0ec4aa6c08a62a3fec9002c14f93e00051171ceb2000a46be739ce0029f6edbb0029fa75b36cc00,
  0x8f171002c2a96c3b12a9b02295acff5ac00a216b5ac00b053d4f400b053f4fc0030d3eb28c557971b0aa5326c3b12a9b0229a08913240057ac2a96c3b12a9b02292448f5c571001735c49b5c400a5971,
  0xa45d174400af9d55ac004fd3d018082e96b56d71b215c3fd6fa04af2bc00a2a9c5bd6f00299a5ec1264985715c0029956d5b002c76dc4f139b36e1bb130486eac83253f4f4065ad713fd06a0573002c1,
  0x2bc003f9393f800a7ebe6d53900138328c33f800b069a4e4ca0029faf9b6324005cec76cdb81304d121bb2bcc95ae76159d17545175cfe3fe192448fb24c532a412bc00a06809fcb375c00aedd775400,
  0xa62b3995c600291a4a98781b60004612d375cc3c3f9f3810591b9348b45f1de136d400a62be71973001f88b4665ac0082c7ca7883b188820a187cdf98106e8b4772bcaf000af1184f12d3732534164fe,
  0x1dc473fec83f934754563fc00a62673fc002087c2be0ba78836d612b18881de0f1d0687ec3c3f9f9811bb1586eb25c975d3d5c4ba570ff7e0880028a901f8000bb30d5275c00a295254800a61c972400,
  0x1a1b67187711c5983ec84d088001f21dcff7edd70f1d7002b39c5d70005918c62850ff0020b1f29e20ec65acaf209b53fdf2220777ec3c3fac76cc56171d52200082c7ca7883b196b2bc661a1b671888,
  0x9c86e7e000a4a6375c00220481244b6e03b0f0af9c86e1ee2d716601a0777edc600292a61e271400a7e5b2bc00220880020b2bc88148496d48800298a45c56d40082c7ca7883b196b2bc826d48875c66,
  0x3992591800b069aa712549400a466b90400a7e5d900001b8af7ec667da0f384e684a3c0029fafa468480080a0b0a0eb38d9583c00a7ebbacd9565400a4a919320b0029293e02002bb809fb001d10edd7,
  0x1426f04d82ce384a410c031655296b02e0c400a6688a5d294a400a7e4a90400a4a9197e3c001c6149426f04caf04f221f81586f1ba3c0ee04902411c2468060b3acec38d951c000aee018040039ce1,
  0x71c002108793087002c1a5e387180022052719bc5084c136bc13df81587075e0d8f03b92a40205da9307e1c000ace9faeddf93000aee9fa75da768000c6410741c38da792800a45a769c0084a4108e41,
  0x93000a62be9464c001356ccc492800b06974d5350029fa75b46d0001345916dc716c008e23c1a2017d8778e0007c1ed1e63c0006e1ed6b980778e000a86089e0a27188781c4d1645b71df800298acdc7,
  0x67400089aa6ac2495400aedab6ac00aeeb36a9aa001f88e05b4d1b44d84e9285d4dc62840683fc7b8064c3ba4f9463507651002c1a5e358d400a7655944003b8f06724f00292a76bb6719c00212930e2,
  0x6a400af9a969800495a038ce27b5b61b92b00291af9a64a80020470222517e0f09564f4a42c0ad9d4adaa6ac3b2f0347cd2a6b01e38e5b07800a629167e5b00288a652a4a800a22994ad2b00292aed9d,
  0x346801f49528000330d1ac0841f4a1270d000a228a49d270001f0859a4a1992e92800292a619966400a228a4a12800292a619a66800078811c0887e12a4ac280a5a66b43c38df36a47b4ac00a45f7,
  0x6912a69c2b4a800a469d691a400128394f2655960c1e20029facd9665800a7691aee92afa98acde51a12b781e70ede21e07c7b9ab00298a4a9119c6a7812b00070222510792b4a01e001280901d49528,
  0x6552509c880d4000f03b6e9b7180611c0330d528655ae220320c800a769f0ec3c65d930b0880029f924700001e07800220707e2510796b1ee017fc661a1ab7b5e24a8e33b1a407800655256583069000,
  0x12a690290a0888d528490308496b159b84e9c713d240016b6b452120636494330d6b00288a594350c00a4a916fd920029faf9945ac00b0697491240029fa75924a000a76bb6a0880003b1c0324a828,
  0x3c8640cc245ac700d05b4d1b31385f1767c64ec70cc00afa6d64c00b06365ac001a1244a0ec3c92a3c800ace98af9ee4a000afa98a45ec490006912a0a0296b5240b9ac1906018d2819000aeeb375928,
  0x65dd50e59700197661b70f99700292aedc266000aedd865c0056959011940029956559002995695a001346cc5d64c00a4a98a45981900007835690640cc245ac3416d346cc5d0d400a7ebe9616b001a4,
  0xe3491971a0cb000350781d0841f1919949ccb394e365c2100291af9f465c005ad9316c561105d746406ec522edf84fd3d32ccb000441100065c444edb72e844000440fc41505be6f4ba11000650b5,
  0x7f435002beacdfc084000781e0001e0d4210eda732d2a0741f1901e001a42bc7da79a700035078214a8cb6916b64c5b159a765c787e052745ad6d45008400a45d06b4002148681da7002b3a7ebe775a4,
  0x708666ac77740c23113b4f8601220d21800a62be7bdd0000661a1c570800b069c499260029face486fc0065c351a9ae000cb4a81d07c6432c0069da7001a71fc7aa79246906769c0008435215a7002be,
  0xaee0332c007c9f61ec8800033078661a12b6d8860b8e538d2a0d0000b995494f00b8000d12a0a0eb6b0880b82e000240d03400292aede721800079a732dae3c9bf655250c126218330cc001a12821924,
  0x1767a39400a7e9d77088000c93f8340001f16c2e0cc7c0b800a7e9d95c330001f07c000ce3807c5b0b9341f0821805f84c1f0005b945341802e00033078342206a32c2e07ce307c004a81d07c6407c00,
  0x2bea4692ace981a4e47d1e46883a6ac00a49e965400a625351800af9fe51000a6688a5d444a80082907195260029899907000f2518bc3f800a4abb704f2000343945d21e093940076ea12227b3f907,
  0x1f5ac000851a20721400505be9f1bc1464d6adab00021511bc149416f92a3f93a91c5a1641c958380d9ab81dac1f4711d9ab002bba469da49e578de61d8760029faf9de6b0001a0e238546655ab095ab,
  0x2927a8850029894835000751d1416fa7c6f0514e92a1643019da481dac2147a0f5970c0001d474505be9f1bc1453a4a859085ab3aa4b214350f5ac6ba0d384e7659250c0300007d1e1f36b80081ddb,
  0xb143591e4da848581d969e41d07197b0c7c2b15c6ca56b11db9edab3c438aa43d3a1a60c000a228a8f9ab002c1a663a65c00a7e5c65800a82a4a9885000676f052202c591e4d070e238435215950d835,
  0x69c7ca78851e8cb0c25e41c6e0c000aeeb3800cb002601b9ff7b430214006dd3b3f934131bc148358208581c840d400a7ebb96485001261a03032c670d400505be9f1bc1453a4a8593f85a148741d430,
  0x81ca221ebf0d5da894812b6240b8001ec731f9f00d4000b81fa841e20c7ca79da0ce5a0c052121bc50d92130f21860921074221f030cc5578300001f0cc1e0d056395d50c0470c0006dd3b3f93413035,
  0x299a5a88a5d685989c0b8007696b6901f1e0751d1f38243d175b707c00691241e01f0001e078000781fa842e69da45ae787e0a214abf7185b15a076b5b521c7e142252b0ad86c1e0001fa842e0c278,
  0xb022a0b9048887e00291af9f51e800a62be990500007e1cd280c000a85a407c7d1fa7881ca216dc607c005ac1e0cc5b1581f81c3021c1f002a107a782bdf8289030f452afe25745b50b89c1409488430,
  0x175371884e14068858679305f1e4711e87e21085aa6c4b0c878e4fb3d59c09db10bc62000884a42709c00a4a91a759b22000b0aa521c008aa2b29885001042610688e1f880a92100071ac2a96c3b12a9,
  0xa2299a8aab24c8babc67250982656824c00a7692aeeab8a8731d1e525000a2a88a5a98a4a91ac9637808d1a62624c003f4fb4a4850007a1f89321000a22995a87e002c1a669c5807a00134181366d24a,
  0xa8ea5a9ea8384f3aaaacb02adab893316b132d6319ce22362967d2c59069390b578da21cc25791a30e08d002a0a2a88a5a98a4a91a8aa3a96a7aa2aaab2adab8f438d63782b032c00abeb031400a8297,
  0x58d603e47300297a5a9ca66c14c12e3a2273e8f9580eb002bba7eb33b0e33addf3a000a729ab04fc3ed5f32c00afa9facce1398e7774c50029ca6ac13d8f557c93002a0a5a8aa229dace91a4a98072a2,
  0xa72975815f29ca83f57525da85d0e801c204c8970029da4697a59a54bcc13a000a5e8aa21695909725c00a2a88b0405011655895c26000a5e98a4692a768aa2296a7299b05304b8e8781e31cceb260a3,
  0x3f42208daa08800a5e99a22c1a5a8a234933142308825090cb288732609728ce80bd324c40858565588f800d2c4b42808c00aee9da5e96a22996a0e80a0203e9324c567020034cce800299a6ac1aee9d,
  0x1346d1360d24a174270013407c1e1804e17db44da4a174509306718821088230b02b3a5b00925b0a42400298acda1090008d4e22348809c206bc23001366d0be92934175c68e4a23ee1a8d50221085,
  0x6ec3c1b0004d01f0782409c52185426cc481243d0a6720e86c1ac656542b189c628873864a309000b069c8ec73000651b087b0ec4aa6c01407e8a8ab188001b06b19629140004d5b32f42b0029f6e429,
  0x1b03a25c7341106194668c47e2143d8545674452a1286b1ca9a045c4ecfe1b00016e850783a1cc651f903216832989f24cbf3013d25c00a5a975c0930004c16a0e21400a61f11f800a4a987847300144,
  0x21ec0b0ea9b10a6001041ea822b100868a3002bf1e8a31e800a1683400980004b1183425c0007c1e490691b0651cdc50e46c0006c4901f1a85b1f8858545d1193b3f86c001244a0797401f1a86916c1e,
  0xa161b400aa8c08b0006819d0422e2f140500015c1e8ac2ae848f450318923a0500028a8fce80010022c7a868ac22c002408b8788b0013d4f8c500ccb0028a544c50020d25c3d6e0486eec72610428e82,
  0x1d5953a2153a45c9d4eb0f0ab6e87a120623b0bd22c00b069c4f0ec002809fd013ac00a1687a0cb23a4001305a724e800292aede8318001ae0d25c6819c390f595b1dbb6e0480d0562984c32cbc18850,
  0xa161b40d002aa2f22c004195c1ea1f2acf30006819c873c6c3b12a9aaac08a0942b09987c940009123e7d3c400a61ca3ac00aee6e3a40016e723a045854c60005b834971b01f19c1e1ac8b6dc293183a,
  0xb00f541106a10c6002858c0a140c2ea10f50008922aa9194669f4f4000393ac3d6ecf3a161b40cb22aa2f318001b01f1a06716c1e8349722cc60e43db1dbb6e0480d0569cc75218e92985c130eb250f3,
  0x31a7c17217070753a82f8124b39cc6000f56802f0bc00a62b3688f5002479341d070e13d5b2834ef07000a5e994c0f5001b5148340783d0e5c707c651a06725c479cdbb1d4723a45c3acc621ec3b10f4,
  0x248990003939cbf2f0ea3d401294f624cac264aba1a314009d8716e248f800297a65723d800a21483d400a21493a800a49c339c004ecfe32c000c02422c1f1946c16c1e1305a3a1b50e43d1483432cbf,
  0x26097b1e736edb81c84829685a0d032ca7d86c90090004127da10b12940007c659c81e0f439854cb1745c9cdbb744e71c89826452260004103939cf84f53e30003294f624cac264aba1a314009d8716e,
  0xa0d022c487b02c3aa6c43180086a1b2c8b10001e22db32605b0ea7722c00ace06260000783d861c922c000786c7fc481d6040f43c6e86c002b39bc6c0003007c1e0905b1b0671a08b194c6854569c83d,
  0x142308661b2a85000068140a313050002288a62a2acf6001003da1a864ac1e8cc0005b1946b079b76e8e8170c641106a0a843d87a86a3d288ab2c8cc31800a5ec157680330cc00087b02c3aa6c43d800,
  0x1f47f085281b01f1ac1e1185014848745b54e83d1385c0a48b0e850002b39c08b000241f47f0841e1403d0f1ba14000118241f47f085281b01f1ac3022c7519468079b3b1c5b6ecc6330f6aa6c4b0c87,
  0x3245b4d24a5084f145416fa7c188000907d1fc214a03007c50114490d0ca3245b2f83c4d24a13e4c088627fe041d450000241f47f085280c01f1b0504dc480d0ca3245b2f9349286213c229305000024,
  0x1ff8107522c000f43c6e86c0007f1f41e509bc16c4c1599250e0caf0c01945d7fc637443d83ce10c8703b4ef1b03200296a5d2e1b000a466a18c00140241fc304dc6214863509bc8544c188000d0ca,
  0xc8000901f0786b194309822d0e43a1ddb70a45f16e130c000a4a9d798300001f078300907d1fd2808450188321486c22c6b1949864c390e85b0a424000a32605c1d4be26000a4abb984be00292988a3,
  0x2961b21cf1b0ec43d2c0a0e822307d320c74f45000288a29641f4004146ba086b001052ce841ac00acdd9188006e9b74da149284a128001284f6f84a000768b43a1d144140000c01f0792819c8b0846c,
  0x26c7f26000a6a8aa596c1fc000d0271593d5c4bc3c645a05021ac00a067f40862000320c01e0f4504907e1e0500001e0f5b71b0320c02407c671a0501c44a16ce80d0291745c1583a39e749c86211c6b,
  0x65e3d2b46b000873c6c3b10f4b007da088c1ac000d0271583913c5c6ee741886bb1c992109123e7e400a98bc620021b864aa40d008bc840003409c562946b30d3e2f0f186e198f498400841ac00268a8,
  0x40cb28bc910004c188620029d7e88f0019309d373fc84000500c8300901f079248f0788407e0e4761986b16c4e4d06b00210741241a86909c34214561893b32cbfb1c9756d596ec06008a54fc011ae1b,
  0x140320c024078691e48416c3415a720e48f7e4753a45d171bb189bdb1ca5244873c6c3a06c43d2c00b8a39f62f280620002e40c8c9f8982809e26ca30029ca2a9a5b49b00296a228a58c980021b864aa,
  0x7ce601d4727ec840e45b0d05618ce91445d6eca3b1dbd130e7264912a9002427e188008748922a7e8b2328bc9c2862e2a8002949121ec3b10f4b00a940ca3a18a30027da122f0b8a02a4001ac1f1a067,
  0x1048761b2548a0008e22a2f01ca02262e0b8890022f8ce2c270a72a22ea04a101cc74f53e9080301c003d6439100701c004108a8748a0008e240998b08e002c0228990006b07c6819c500c02407862,
  0x7807b1ca51e89186e193a0b4a08890008e2407a0003a0d0566f44c01c070008901c8a241041e8ac8b21a27c070021b2c4b324000290b08b8b14108a000892280701c0001c9001c008bca024a2e0b890,
  0x18ce91445d6ec07b1ca51e88921cf1b0ec43d0a9230981f48a130e887d030b89e878a026c07002839fc8a22800320c74f48a000620c8506b878092601c86b07c682105b0d0560c0753a45d6ec6314467,
  0x16800980501945618c5000291afa69140001305a6d432000524d0305086118069121b34dc3d170290c83a0c000a766c0c800a469d9a0300002407c1e0c0321406b19c68188786ba601d4722105b0d056,
  0x140210e43d1d8317444b184cb01c0014849159bc32c3113c3100031904e10c40001c2407c1e0c052140690c85b168290e876194621e1287fc2122c770f08f0840016c7e9c9fb15874854620006a19d24,
  0x8d48838c1f000071bc1e0f46e812466b85b07c520d0569cc46174cb3a64d13085b141f0005b0783d0c81f0d0566d5d11184f32c1f0003201c6f1b81e0f5a90c5d112c6132c1f0001e07c2401c520c032,
  0xe47601c7c1ec3d4d1936cc4f184228f21008c0008534144764ac07930ee8d423090223919508800a765409000a6a8aa594b084000783d0e4071bc6e811a96ba461e4697e41f4d1936cc4f18610930ee,
  0x76c8107c00a84071f0359e2072885b718230001e0f43901c1f4ac761ec7c0d42316e0d25ec76e1bb1203415a732048685ccc17024130a61a06d1cc1f0012b41ceb250f386d718a89630e3d0900007c1e,
  0xc8001e0770cc8f0f050002b38143300052186110c80007c290783a6dc341b05c9d031001f07b47e1e0240001f6dc07078232bdda0cc8316ce50a4610ea091d8741b9f07b47808c0001c1e0f41f08dda,
  0x78800b0769803a1dc2916c6017e130b00008c1f6dc070786e090320c1b44d8279284e1764c398f0675290b02c000071b81f0907408c67201b70785b3a0290e9f90c4520c8771408f9c83c1243383e46,
  0xa49eb0b00001c2a2046f8b42a0002307c070782c8b46e091ff7ec6791871209ae1e03016ce80a4310e85223c630f04982c328082a0a800a4a4e0c8008b4071b9ff1c4231981f07830128300001f6dc07,
  0x7a4b9342607800a4a500780001c1f08c2a1ec7c092727ec1e08828848704942d15a3501c00388e16819e668280a00039a4f088000a8071f07b07e720903508db7079d70b0491143a0d05b1382207800,
  0xc524d8ca15c4d130074f8b70a42232cbc144f508c00a49c408800004036f1401485514536504074e8b71641ea2c1d078004e9361648d0763d65cad2b2192882e07cf7380088d01d002c1a5d5d07c00,
  0x4e9346dc593442c0a03b0b400a45d20b000004031493632952118d01785101d3a6dcb7164d16ec280ec2a002beacd8c0a000a7e92a38240001e07800078230780008d42135922dc07160574dc2300001,
  0x298afab360832002890280102e90a6c1ea3c240aa950b4300a8000c0310c000a368b0c400a329319127080300029fa62940b400004030a821115b52dc2d5482e1202a0028aa71500b800340461705e,
  0x28a4506000298acd84178000a8030d6890281e334010f0400244233c4a3d450134b62dc2216800a62916045000288a5d45128006f1401083c00003078d04dcca1201e000320cc100d400a2a9a44433,
  0x385a18800168610346100288a290918400a4a98a4576168000a85a1801405000a4a91a757918000a22974305a00292a76bb5ec2a0000100c0902a890a835078cd0f05a5084d648b71405e034101801e,
  0x19cbc1a400af98e1a400078620041400c231a023001bc50052154514d8ca4f9be4e8d93602819cbc1a000a6a9c468670001e188012dc631940d2d86619800a210e19800a497f19400a4a915e8630000b,
  0x400078620041400c1108cd34d13613cd4148696cc6a1acbd08c00a22994346b00292aed7d1a800a5a97550690006608c69085b5114230001e1880105003149363295215cd8144074f93a6dcb736469,
  0xa25bc500514e9341641ea2eb6234235c597ae55c2ac7dae8de37e5e09800a229fadc230001e92e4d0981e002888dc1e00003ad40300292b06b400c0000403078141841108c663383c0f9b571c4212152,
  0x29a46c6e000524d8ca548d015c5101d3a344670a0b61b40042001098661494250c4d0980042001198021b13409c4e198001344c3a86c00108005363284d130574f4ea01cb6018f24fc4f1980042003,
  0x1c4690029daed8a1c400a691c1b40042026a3c24a26900c02da540b004521b4021c1346d02717cb80b80714c2e00108a3c24a26900c02da546f1653a0b85f1c0004200c02d3825d3f340571b93d0206f,
  0xa3c240c02da542e084456d4692d8021cc2600108340460300b0a06d040d11c0726e0c11cc004e8ec174720029a47470002be6346d00108a3c24a26900c02da5421340460300b1c06d1b9931a411048c1,
  0x4e05905400420020300b15d4101dbe010b52e27c1b82e36cd80c069054150029d62c6900296a5d150c000a65210b8006f0523293615d416fa7c1453a074590781d00108a268b0741d00108a269000426,
  0x54260300b32936340571cc074f8b60106e1b80014849120216d53a2d45c1a47500298acdc81a40042001054661494250c4d0540042026030016f052074154d1b42e24a01c5d14d37054004200105537,
  0x19020664262d4090306e120d24e937350d01a4702e46e002bb63c6900015098751b85f4d1b42e24a01c5d4dc6914c5f00296a2a9a1184f52c6900108054261d46e008011bc5b164b54e86917c5f00108,
  0x4200b0806b048240028843c2000108a400c02c010268900c260568fae02408c31ad85fa542da4c64081992d46e0086f4d0d41a42e2e4150004d1bc6f0010817e950b415a3c24a2431a429300eb808eb6,
  0x6f8bc2d67c1a82d048d70982d001080540b004140445f0800217c001a0d34d1421285117c003293615c31001080042402cb60b86a0482e0010800426034b60b4650d82e002925f82d00288a590b09800,
  0x7c00268a81fc24001080040b054240082e01c311482d17c4912c487453a4dc722f4d41a8150014250c4d17c00420150b80700424008311482d6d4490b40042015004240080b6f05217cca4d85750407,
  0x7dbc1480a074032d4b86f4c915451159414e8041641ea2eb6234235c6b9571abae8de978be1d8e21d146070250bc03001bc14940154515053a1641ea2c8d5c597570ab2b2205bca22b89d24c240201f,
  0x4e0230001e148d20841d3401f000c9340320741007800a62be60c1d00035070d012137070000d4ca3401c00108028016f01d148034d1b42e24a01c5d14d3700c004200100c0716c574e00300108a2401,
  0x45f1985200c004201500c611680d07cb5008216f1b511402001080545a0341f184b5004234d062148d54d86b0080200292a617707c00420150040900c1c07cb8178233453492937174030000716c57,
  0x6cda9281d00800420620806b06cda0cc25001084d05a1882b0186a078da0583209000a228a4281e000030541c078d212c486e1371c8d03101d00c00420030541c00801078b808d3409c4e0780042002,
  0x3340a0243c6f04233dbd2d4032e439054306f81914c1b080da3612a00c00a728aa694d08000aed9006c00a5a9a45c150029162003001080041500803188611680d07cb508d341384f4e13f090201ac25,
  0x1400f0904d1b0252d82d39c220e803002be7502d0004d1b057360250b40609400a5a974582d00288528250010800c023340117ccf024ce14042128232d42400292a75c008c00a6291af98006c0042002,
  0x110183682a00400a5a9a5542e00296a5d530b400a4a985e0250010806c0f008cf085bc6d445090004200f034030b86107cb506c0042003004600985a0440f0010800801024cd00c41100ce17c4233c1b,
  0x1080040a024d63640f060bf06c00a469d61818002964640f0028aa714f00c006f0524dc3414c59505be4d27c14402001080040200c0f33c0d06c24104ce17c6107c3e6b4392e4250b42e0585717832,
  0xa2a9c448350028aa59100c4006f052069344d9b41764a0c0004200102dbc02457159416f80306c24094130682f018c20c0312e81a002b3644310029c48c300029c4882f000670a0bc09400a669c47824,
  0x310d51100600291624440028aa694e100004200102c09340450f0033445309067314130182f01800a2a965303c001080040a025bc008300c435358164e8720e4d50203a0c000a651f0e800a29130e400,
  0x800420016f06215c56505be00e7c04825360db050132e81300292a757c04c00358d91801200108004090c0060d4d14dc03114060010800430024064dc213444814c24100343240704813164380bd34,
  0xd0c901c590dc384d06a194dc0080000402018461143c00c5211c5331414049366d24a0a0004205314862048d80941200007094286e837094000042a180143559405000019bc0085204d344d9b49285d,
  0x40906c310d4d606c00420010084f0bc060280934cd40903a1c41b0f53d6ecc006c000080601c520a5ba0e02f000561345900c280005214d3a4dc4e15c2701800008020010801862008284dc2112053,
  0x15d9201c380d8300dc310d40d05c4408800a61851100034cd40dc37001080040a0243a1c4c00dc004edb73f83000002148224d02713822000010080601c281302f32c4f1701b6e03b39c220d82200108,
  0x380e00291af987088000050800806148170253a4ecd10d42502c0b0000142009008224dc494e0344e4525084c1603001c370e0360c4350341711017000021644e4d04900001420090082217d420a04c,
  0x24d33503a1c4c10dc0000435090d4090000053a4ec470201b0940006c2e06c000b41b1581b002965581b0029655c0e00017340021480b0384e09c0b00001420173400b1180a0a02f06db80f43b0886d,
  0x38374d193090103503a020c1070220580b002994801c00001420374d009008240419302c1711446038d00701d31010001080040b05c451180e340090085709424040d16e0370701d31037001080040a,
  0x7c5a0340d00002148174d0271381700001420020180702c620a04c0bc3013c101680d3541f1a8360edbb05c0002c0234cd40a8100000b02c0005c0b4dc481243402c004200105c0a02402118d01140b,
  0x58da0c80600002148064d0271380600108004020180705c4602c620a02f048101680d354361a9bb0ec0600002018171140b4e93b11c12050120000102c0205d420a04c15d920c0070d8100341700108,
  0x4e45212142130580c00704036034020000205c460193413827048d4368dd074339280600108018171180b1886a1ac2b048000050801817118450380b1882815c07094101845a034360a42c2e83b0786a,
  0x1282303c042e422060da0641c0180042002004cd024571580601c5d02c310d4cf0583c038391040806c0600002420cd3381a02c0001d983f80700288a654701c000084c10dbc018000080b0193712434,
  0x1695a078160c8d83682a01400009080143f15857018cf0505a044d80306301c22054c001c00a5a9a460070000601405000014200204c4133861168cf17c1b0140500002420010240a334064a942170cf,
  0x1080501c3e3380314dc902c3802c006f80b1144800c0b0029872c0b0000802cc0020004a93402c3f02c00a5e995600b0029daedd302000128232ec07000024200101857158050fc4601c3c0381b33808,
  0x118060b407038c100c00a469d7340700291a75cc0180042002004050184233c6016811030ce18c2601c3e0fc0314cc50200b040da0881530003001081886a1acbc0400000908004cf018601681109863,
  0x9080040333c6016811338630982015173100c3010004200200ccd004215085f1044d7382e010c000400a46be73c04000010090800ccd0280933c0f0c69b338040814114c01000020040500d420f83f,
  0x1c01014022e40100002010037380200002010030b80500005008410080001908004610040001801034070000542002338060000400c2101400]

private def cert : List Nat := cert0

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1.refute 10 10 1023 63 838 48 0x40000000100000000400000001000000004000000010000000040000d895f92d93794000000010000000340000000100000003400000001000006254000019d5ffb0000000020f091eb11053ce5f7f0000100c04aeb5e0000000000000000b30000001801af00000000000801110000000000000014ea2000e92006008821c0600e0088ce81c0e04e00ff7f7e5ffff06f4da1fffa7d7fb608040180000e0005812eb712f5668c75aa9f6ff00000000000000000c40122354ff2cf1c016effffefff080706421a610c7df03eda6d6001dfe0000000000000000000861851850000104a29871d700000000000100000000000000000300000a286387187ac6c00000000000ffff00000000000e6bf7fd78ff3ff20eb73d78e9fff04dd6fcfcfff3fff000000000000806a63d7041f1f000820c78e143fff000000000000 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1.cert (by decide +kernel) a hF hC
