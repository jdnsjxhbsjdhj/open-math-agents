import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1

/-! Step H1: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1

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
  0xb3f2aa1359002e6b33580034ed3f50d5355d5b570034bc9b560034dc975500350d4752d4f540034bb2f530034bd36d6a0f520034bb5ad60034db2b510034db2750002e6c934f002e6b234e0034cb9ae6,
  0xba800ba34dbaaf5ba800b9b4cbd2ea002e7d2eeaba400ba34db9ee9b9c00d36e7ba2e8002e6d32e7b9c00b9ad6d374bb4b2bb532db572ea175c00358d675ad6c00d36cdd6800b9ad6d374bb3327b3b29,
  0xb5ea8002e6b5b4dd2ec2c86c3b1322b1723a0a8a002d6ba6ead32e8b9b4dd2cbfac6f7c6336acb19acef8cdf1aad2b5be738adaface6b7bef3abf2a8bf6febfeaac4aabab313ab714a28bf002ead2ef6,
  0x9609824841016b8a25e296eb40fc5b25abb6b847b6dedad400d36b9aeab40034bb5b4db9b5ca15bb6f45d2609279db8286c9626c8acc00baae9aa2daaa000baae9aa2d9aa000b5b4baa2d8aa000b5b4b,
  0x6705018d5365eb1c62c90dab2c66c86a31a5885419e8e1cab5219e76a000d2f4db5ae654ec8c92c9c9683c9953002d6d2c5d17ab579de626eb6002e6d36d6d2ea80cac5b12c20a8432648c215b56d9d1,
  0xd7063140721d19754eb3b26c8ad400b980301163acc00d36e6b5b4bd675c5059a6a0430c995a099618f232308d0fd97c8940b2436c8407b2247588671c9e6a3800d36e6b5b4bd73595042a10eb3ad99a,
  0x7f6b742a207f0f488800ba6d6d2e0d774f4adc00d36abab2b6002d6b9b4dd2e8ed675c5059aa19bcad59c1102265a89b0c301e09b262c2501e801c0119c4f55960c6013c6577c689d73ab50034bd36e6,
  0xd2eeaba6d688a0d83ddfadc4c779fd42a207f0f4834008360d002d6ba6ead2e21839deb5cf38820d42e0d002eab5b4b7f1dd42ed7002eaba6d6d2d12262217f60d774f388400b5ae9bab4b889fe131de,
  0xd374b848f133283888001d8925ca210034db36ce8800083ee6d32f12f8be0020fd36e8bc20f0020fd32e6bbe0f0020fb5aeabba0f0020fd2ee9bb60f002eab5a0fbb20f002e9d2ee7bae0f0020d83400,
  0xadaaa131de7f4b02c8b3449fcb3c55882cc88622a64a93aea789e952a0ab2b4ae29a24442141fd2045e19879198d69d470b42d6748d8c02c69429800b5aeaba6122a616891102a4003d22288800ba6d6,
  0x83ee6d2ee8ba6ea2faadadaaabc8e10769cbcceaa9cae002d6d35bd7002f2b400b9ae9b5b4db0ec22a1721e213335bd6ec210d03a698ab0007b261722a000d374bba2eaba6d6b9b4c2fa0da0ac3b0aad,
  0xb5b4d1404712ecf882ccb0ec2ab6b6aa8a82ad0b21097a64ff2b970016b85ceb4246bba0df50b4cc27e116f8cf2ac0083ee6d2f4d2fae9b5847ab6b6aaaf2410782b4ae66418bcea73aa1585caa2b800,
  0xb3ecdb38aa002e6baae9b5b4bd360da0ac3b0aadadaaa299dfb5ecf882cc2a1de11cab3ccae26d11854aa336266f4e12c19929800baae93322336cb0002e9b5b4dd2e173c8cfa1cae002e8baae6d2ee9,
  0x2c126048160216a2c00083ee6d2cbebaae9ab6b6aaaf2076f349ea7338df3ae252c00083ee6d2ee9b58beab6b6aaaf23301884af33aea72b800d2f4d6719f0bcab002d6b9b4bd3682b0ec2260a8776cc,
  0xd36cf882ccbc83a07444bcd26a9c032bd0394a3907ce63f5982bc00b9b4bb5b4d1a04c124abb3e20b32c3b0aadadaaa885721e903614ae6e83a2c0ae0034bb9868130492aecf882cc12aadadaaa07444,
  0xd36eab5b4ba0aadadaaa834a67f84c779fd2a8a97f1dd428a60034bb9ad6d36e8ba6ea13049b0ec2ab6b6aaacf1a220b3221888ab2b90a1fe992a5003ae382bdba330db39a982a40083cbeb9ae8bab4b,
  0x75cae0034db9ad6bab4bb3e20b31dea0ac3b0a212a9df1a0ab155ba0b4d5b24180d1bf49ec8284a3034a957c62785e0801ff4340d000140598a2a400b5b4dd2ee6a0ac3b0809035886295a0540d002e6,
  0x3400b5aead2f4d77a82774924287f808d66699c084340e9cc2ac00d36d6d2ee6778aa77e82b0ec2b3c551a2202aecc8840d0e81d1112600c069d15a0501549c371142e2b97f1fc80209db0340028485,
  0xd2e83b26c8ace01550ae2b800b5b4dd2ee6a0ec9b22b3544062ee7882607225057d4ae002d6bab4b781ff438ab002e6b5aead2f4d29a82ab6b6aa9de2a9df1240d774ab2487f80cd66699c084340e9cc,
  0x9e167ae4d82745682e8f7d4b02f5051b49fafec0581beb04d90bea9500c32f23c8e8b84063d04800b5b4bb9b4da0ac3b0abe9d2bcae2b9ae8b00034bd34af0d1992bc000e8260e5d52bc00baae6b5b4d,
  0x2ead36d6d2e83a08d5805df2ac561c8aa2b8507748425cad2bc18048b10034bd32e6ba6d6d36e8baa83b26c8a08d58042d0b1df2aac3b09dd42f2a21097ca5e1c9d5e49c090581261981018c0ae24c,
  0xb49bdb4cb1002d6d36ead2ee61ca83b26c8ace823542d9bc50774b2210970bcd6b4dbe7fed21597a7d4992c800b5b4bb9b4da0ec9b22820b2c3b09dd66b2a21056ca674c9c06ae24c9e2b90789d72cb2,
  0x7d2b8aeeb42ac00bab4bb9ad6d3683a08d5805df2aec9b202d0b0aab0ec21c8562c4782189b5c1f501ab826678ae5be2741f739d42b8180d050048120034bb9ad6d3472a0ec9b22b377caa2c4b25e834,
  0xb099bb3e20b31272c4444980602014604845ca601e4b1002d6d2f4db999bb3e20b3286a0ac3b09bd2b42f0a0972799d981d419c0721e762c400b5b4d0741a6f4ae002d6d36e6d2e82b0ec21e08626570,
  0x2cc00d36d6d2ee6a0ac3b08782197001573245dd5cacfb32202c800d2ed6d36e677caaa0a830b02db26c804a86678ab2c6cd0d026b31bd2b6d325c9eb49d4630890218904800b5b4dd2ee62a8aea0ac3,
  0x551864f0152c400d2ed6d36e677caaa0ac3b0a86678942b8b366cb1b3c30882cc49d260180805181211726ec79b4d8cb48b10034db5b4bb9a82b0ec2b343a0e6cc6f4ad676d325c9eb49dd6306701e76,
  0x5cacfb32202c400b5b4bd36e6c99dfa0ac3b08b11e086cb8ab5c2860182d0b832c972dc932b4f0ab0034bb5b4db9b2677caaa0ac3b08b10b42e0c999c95bd65f240e845b55bb929afb509101009146d2,
  0x35687830d92bc00d2019068186c0b5002e6b5b4bd3682b0ec2774b39d8672d02fd219805c18750b3002d6d2f4d6f5bb0e834664b4002d6d3494280ad2bdbb6f02e2cc00d36d6d2ee6a0ac3b0973245dd,
  0x839de3a8b0002e9bab4cba2e6b5b4dd2ddf2c8aaa0ac3b0805018c0ae31bceeb9ad31ccf6bbc7b3f2c1f4c7f41aff20d0aa9d0f44d1746d1cb11e4b3ca897244ad2be76ca7272d5410c0d81128f6646d,
  0x21089774b4b3ed3882d2b3172634790218c0340083ee6bab4bd34beba6d60344712c4c29aadadaaa049df2c8ab1c8aaa0ac3b0af22be745c056a14d67fd02355992baf3a9cb03a8cd854af002e9b5b4b,
  0x29997b26c85884d17da754eb2ac4a60034bd345b170636cd9e110a6002d6d2f4daa2e6d675c506b523282036c30c2dbb09409a40104800b5b4bd36e6ab6b6aaa82b0ec22980d1304b11ddf2a8122c8af,
  0x231b56dc9b261e829800b9b4dd2f5cd65410c2c5b12c20499a1a59c0884365ec905ec849162aa84d186ac682ad29800b5b4bb9b4dd73595059aa168e048a60fd9e1845c58997b22c904800d2f4db9b5c,
  0x500120034db5b4b2308d6f1bf7a0982a800d2f4db9812668696735cd6541088a6500072a997b26c85886e135a729800d705b189a75ac4d2a800d36d6d2c12668696735cd6541110431a2850c0a617286,
  0x77aab2bddf26ca2720af002a8b9ad6d374ba0ac3b080db6e6900806154687b15aa1c860549a620af000631415329800b5b4bd36a8b999ad6685d7141048691a19c10c44298aaa080db0edbb0a690c001,
  0xd35b922808018035e5831f0827218406c154fcb2002a8d2f4db9adbd6596b101d102c22c1c9008454e0b1002a8b6e9f2c000aa2e6d36d6d2c120235cd654066a85a080db0c300b031b6ec265e6918eaa,
  0x235cd6540668b10b0b365c632cc00b9b4db5b4b2be852348c04808d73595000600d9ab0c300b031b09976fa876e6cb1884513c8ab2956b20094d0296d0b221a8979c1d165c85687c0517e2cc00b9ad6,
  0x4901b05c1c659974e0691546818809908aa91c2907000b5b4bd36e62bec7b1a85234120235cd65400199a2cc6915468a1c400c4aab1045b09385255a028b3002e6b5aa8d2f4db6cafb1ec6a148d23012,
  0x2bc9a23585601c520cb3002d6d2de17a095249c72bc00b9ad6d374b2be85234120235cd654000d9a2cc1c0b03165e871184f5541c002d6d2f4db98b3ab6b6aa8afb1ec604808d73595000666a85b12c2,
  0x61ec2b0ec4048002589c63c85252592e000b5b4bd36e6d643705c2ca1927b10992308500ac2600b5002d6b9b4dd2c1200d9ad70a66701cb1408d654001a8565d530dc170d42c13ac4b092400b12c4f14,
  0x670a614d5e2cc00d2ee6d3412d7034085974b2cbb22ca07000b5b4bb9b4da175cd659a0480301808500a66701cb14b316c5cb2c625556a1344e050152d6cab212c088246d03ea1d9d26c8d0a534024b8,
  0x26c8d789e76d89533400d2ed6d355e180bb785e62548c6d8cd0009b2688d620bb002e6d346611c6416d4e68aaaaacb8002a8b6c9b289f12d400aa2e6d2f4db6c12b36ccd7197b2c5bb2a69b20024b021,
  0x24c00b9ad6d374bd7012b36cc59a8533809578bb1828733800b9ad6d374b04acdb3285d724e1b458a1ea126c8d215872589c63cce002e6d2ed6d359c04acdb30b8a175c3340a0254e9393a1306d0e687,
  0xd2ed6d340604a85a09b6180b56dc2624cb8000934cc930034db9ad6d2ea8054140200304acdb3285d719c299662e19754ec914ec8334ce0e4204e92e024175796556cbb1804a161e1b6e8c244932518f,
  0x950b833400b5b4b1ec76788b8002e6aa34bb5b4db6c080180304a85d70b30cc34670a6144532e02c0b4cd4b9446d020050151b6876749b2ecce1600a09a686fc852cc00b980800f5c0b01e4b8cd002e6,
  0xb6defa88a67b82d244966e4ce002e6d36d6d2c030719cd70a602012b36cc59806a14532cead13047036b665c60aaac90cec83352e5102005015a1d6526c09a25e261c26250ce79cb3002d6d342c05db6,
  0x791e60086f579e714c98901c0080ce002d6d374bb98030719cd70a602012b36cc59806a14b354cce1906655a86024cf2cc002648c2158033c00b9b4baa2d6d340800c12d724054d55080211904616d9c,
  0x48332ce852348c29808b36cc598065795b18287785e60e420228584b9b40b01724c2a6fc78219c260c7c209f16104c0556524c00b9b4bb5b4d2ce852348c00c1c6735c2980804acdb316616c6611d4b,
  0x616b8ad2bb7a47e1fdc033800d2ed6d35e77909b261c02cc00b9ad6d374b04acdb3285d70030201c670a6598b3234ce65c3324c099392f1b420a1c93002e6d2ed6d34ce65ec9b2003d71530719c14c51,
  0x4b093002d6d34340ddbc07000048120034dd2cbfa281c0499c04800d2ea8b9ad6d349304acdb3285d701c299671cc721464054c2011edb2ccce00a679a87e1fdc004800aa2e6d2ed6d348523099b6ccf,
  0x409030028a52502002d6d2c8d231e640400d2f4db5a8940000a285e19d5f3f400a2a213cc002fd6f3c800b98093a800b98023980008424089db37c00b980636c00d2f4db5a8436000d36d66ecd5000bf,
  0x43800d2ed679d0d0034bd36d6a1d0b0028a4e10a000dbd6476248953ce555d41d0510015c6c41101175050028a56904000db084923635909076254df98480288e63a8f23ce550501d3f5004044915c5d,
  0x7190d28903000bf5451c0034dd2d994140036c22084762490320905288867191245d1940c00b9b2f46400d373045c002fd6d4480040c9a36c21d6424255053990a07d0b1b06b1790d4385641400a2959,
  0x893c48021d654036c24048d5360631a4504151c07440159491ac5e928e62ae5522c78434ab0034dd2d9852400b980848000d5812d70952487607355d3c9308422354d84f0db40c631a4504151c07456,
  0x670005458f65c1d661001a47315db251c53668002fd4751c00b9aaa66000d36ab65c002c0e656988434691cda363c001a85d1590e62000a28cf568001204c11db06bc401c9494345e2300d54400d7093,
  0x159b06cd01398ea6d1c70028a5cdb40028a601b3002d6d2c8626de62648c60180003591ac5e698e63a94b69c676c000a294c69c00a294b52c00d664d92863698009a1ed3986b1790e68c00124571b1ed,
  0x6fac3b0ad3b4abdaf2b4ae159010095f57c20ca0021bcb36cc63489a24ae0a12304d6019c6d7e8040019a1e08626d9c71dcb11eb64159807440449707207c71c00a29705c000d2ead72c0026c861e1a3,
  0x22ad3b4906420d67fe00158047549725a890a2a1014065f5ccac5ceac804002d6d36e66f2cdb318c01c08731ce07ab2086b17517d094a0945f61b5d50034db98300b3259272473000b9ad6d374b0bc2e,
  0x9ccdc141fc01000b5b4db9aead2dfea1872c99cc7381eacaa5ac57c01d7d245bc085d409426ae65166689ae0584450f9b9d51420c7f0da36800b98030217c35800baad6d2ee6d348b0bc2e6f87da1b26,
  0x67908002d6d374bb9ac9b20842258900c085e87d2b43406284b3e20b318c9547936800b9ad6d36ead2c2f0bad3b488a22f26a19be1c87d011fe359cc369ce07ab2a96b12257ca24072b97d4a48304dbc,
  0xd374bb4ed20b80478a837802cb26c83690843d892407ca197a1cab301000b5ae6d2f4da0ec9b200602275968560a19e43c00b5ae6d2f4da0de2b4ed236ac9b21e00b8792388f624ad018189d65315828,
  0xc733daef1dc7b3faf31fd06bec8342aff43aa74436800b9ae8d374bb5ae9bab4cb4ed2c8c04c8996c84ae0a34848b47302b8c6f3bd16b4c733daef1dc7b3faf31fd06bec8342aff43aa74401000b9ad6,
  0xc071caf302c7abec0f1faff04c82a9c170643c00d36e6b5b4b2e2d3b4aa194c1a6659ea26c91c856262c8acd5378c5042000b9ae8d374bb5ae9bab4cb4ed2c8996c841a0a34848b47302b8c6f3bd16b4,
  0xb5b4d2e1080a2b96659ea26b8b247228ac8acd6d2087d7e5be22d08002e6d2ed6d36d3b490801406ae2b4aed0fc230906819a2690288a3649be28108002e6ba34dd2ed6ba6ead32a1302b8c031bc1eb4,
  0xc9004002d6d2f4db98982892925683b26c8624034857a0787d721cc002d6d36e66f9bc2787db34d6b31744a400d2ed6d36e62e19ea2472260a2445be6f09e1f6cd35acc5d1110009528df944400d2ee6,
  0xa5a373a4f68aa073e4d30034db99450cf259272442000d2ed6d36e6c8ed3b480436ac30b82fb08b84231d4441a0a31cc6d23731e22288b24b26a19be6f07db34d670acc0798c01c134a1600cc58c9643,
  0x58bc0034cd36e6d2eeaba2e93040801c260e472c984712c0dc95acc906d58d6034dfe820e9370bc2f696a6e3a3d8f83fcfe8d0bc002ead2dfe7f0dc3a400b9b4cbab4b2f8c111c4b419078060b2f0d3,
  0xd36e611cb812c0dab6b6aa804a16d5b52d2c8e897888a22c92c99e76ec7215acd0e826b318c5d4070218d201080fdcd07b226ab21908c0ae31bad31caf31dc7abea3f1faff20aa4c32f2c90cec84e563,
  0x212c64424055af5505100c00d2f4d0d03a664bd002d6d2f4db984712c0dab6b6aa804a16d5b52d22e0bc260a26eecdb317400c086308aa0ec90cc34b217a209f99e45102554518152f000d334bb5ae9,
  0x2f1bd2d32a2f729c9c03b24180dec849c0e5044408996678301c940acd6301e56059931f0919e003002e60200e501240b00e002d6d2f4db99bd2f4b4cab29c9e85b56d4b4a836648ac9844c9541c9003,
  0x28a604e9000bf9ccdc000bc2c01d30d00414972106634d7022cc30034bb59e634c001a47315db251c5330c00aa2db2f0001304700d0517840524b4002d6d2f4db984712c0dab6b6aa804a16d5b52d2,
  0x3e400d2f153e000d2eae3d800d371337000b9b1230c00aa2dd2d000d70930893c48021d654036c2440c122ac9171cb46c0c3399984d10a621a665c1f14da56910b0a47325c7e7710d37088240153a4ab,
  0x7cdc3d8f83e4fe3fd07b8ae41906b4464db95ea19c64003591ac4f93511000bc480db421a5524970a50d7728c24088190623a569050640034bb59e842000ba71741c00ba6b03fc00b5b163f800b5aaf,
  0x549230034bb59de41c002fd7c3f8002fd7d3e000d7093084d5244bc2ac224f12036c2440c12190b00750025c8468d701588a22d919b41419000354bc2d2dfd713c36f5924c123999830d344298865eb6,
  0xa28bb5f0002f12036d97075984fe6807c855266d16c14575520034db59b74fc002af5c24c224f12036c21d642440c1235491190571b1081f8f83f8ea23d0a41c1f5245b575230544d4fda407464000bf,
  0xd654036c2440c122f064548b2398b007500219709a08a22c566126d05064000dbd655a4298807d0d2189b6ccb2179072c800480db08759090571b1082349b41c5d548b03990a5f01f055495745b54800,
  0x90d81350e135da5418b20034bba9fe35c006650635da5828d435000d2eea805a50034bba9fd66400d374b651810005e480db43478218b2610ea054145f6801b4b20028a5817d000abd70930893c48021,
  0x100ea23c754d1885c10d35c880a5dc38400d374b674d700049120db090b20345d1790826c9a436a6214943a8e9350152c800a29873500036c22090212288d22d08178b215988410ea0557d194671b505,
  0x8b594f0db481402ac6472c48126b6660b2354913845e41c8a22d91358150507e1f134770ea0f97d61c671b4296ca801646590c640034db59be61c00a29614d0002475c4f12036c12420971f9003e0fe,
  0x22c1c2ac91648e6621994d19d3f40b64800b980567400a295e664000d35906037d70b249c2c03940504e111022401ce1f1925d87864800b980738400a29242c800d2f4db5a862ac0040c12d709308424,
  0xd7192421a541c5d35cab251a66b0492f0b06c9400b03571503002e6005b20034dd2d9e6b000d675c1104050540481a600359d708a2347d694d608941694002fe56694000d3590dd030486c1ac5e41c8a,
  0xcbb2dcac8c060376f286ca872ca6b3c9d270394158c4408809a24789487c9e176245cd002a8a280db6e69730001a98858cdb71c00d64491a4b0648e61a85d665a50034dd2d9b648000d3590603740c12,
  0x6e5d70034db59b840c00d5864d3b4fd435519000048640d03706103695cd2ad926b1a622c9435c5e19c0d75464001ef2f1d5000180dc34049a51a85d1c86671ce62c1cc00dcd73400b9ad6d374bb26c8,
  0x4b13c0841f01b594901d6e878260a2219db5b48211400b5b4d6e5be0ddea002d6d35b87a0347a400b9ad6d34bfd71b8b26c86ed7a1fde8000be83ef277800b9b4ba2ad6d3759a0ecbb2ac84e25e07c9a,
  0x260406fd24002d6d368ad708d7a8457b834063596f12449c7f2601f039d05044411400d2ee62fe8ab5b4dd7283b2ecab212c0841fd65bc49098075ba7b800d2ee6a2ad6d34bfd704311437a0ecbb2ac8,
  0xb9a8ad36d6d2c457a412d7283b2ecab212c08424d65d7008a8731ba1741d79cb012524002d6d2f4db98bfa29e9d708d230457a80100924a0ecbb2ac84b0210901fd653811400b5b4dd70340df596f140,
  0x4b024089d803800b9a8ab5b4dd2d24284a3115e904b5cb24340dc18b2359740022a1272c00e12541a244403800a2ae633d8a019d0002d6d374bb984504b5c490340df59a185d732820042c50124000bf,
  0x7dd02c4b10034bb19d0002d6b1db00034db59b966800d36d66e92400064d534ed70930893c48021d654036c2440dd739b520499a11c78219b05c10111400b5b4bd36e62ff5c490a32840ea0ecbb2ac8,
  0xa9de9002a8b71d0000452c41212464d534ed70930850323101235ea179a607d526c000d374b6595200064d534ed70930893c48021d654036c2440dd73980e048bc2c152075242189b5c108669b02305e,
  0x410490557d0740019354d3b5c24c240850375ce6778224f0db3ab5203812114b1125b041c5e4209b4910d07485bce595c0e974015b78d47a49c3a1ee294a432e1f07400b5ae9849ee002e07a5e9000be,
  0x6037d708c235ea421a61b045548780b01f501c2385201f0a462c4204ca55f44f1b5b1294002fe41294002fd2f29000d36d66fc4500064d534e04b5c40f5224c210902275d3c3a8db0745d19856194b1,
  0x41c6c241ac62444699207214032c2c370b230d030034bc50cb0001d0d3590603719354d380e04b5c1745673507294b11f18936d88410e605127294002fd7a2c4000485d1900e07754d39cd41c6a0d359,
  0xb59e169400d7064d534e2c41d0d0d51f8a50dd920600e0490318da51400341d546b0bc2c00b111a66c9917209d40c002fd5455000d2ed6789070035c19354d38b1074343547e294372af590600e04908,
  0x74340dc18d64a52ac0e231b06b0446994135cdb1795a730e6038002144915cbc2c28b39864569036c000b9ab840c00d36b9190002941d0d03764864d534e03812d70d52c47e40c5e421a518c0e0034b,
  0x660c36feb637103735cb32eb475dde7aa8b7bc00d2f1d7a800d2ebb77800d371c75c00b9b1b73400a29326fc002ac8c265b06b03d35c6b179cc698e66c000a2a7769800b9ad229400d36d307400d7012,
  0x74a5c20190b8277f4571b10f404864fdfd001005488626c5e404d3744997f4002f078125007e400c2f0c1270e400787d800074a5c25b00b8270edefc21f440dcdad1d7779ea43db00028a489f4000e6,
  0x80ab440d88408e67f400d2ebc80800b5abd804002f1ed7b08d7f4000b8270edaa7d800074a56c197069987db0ac21f97f4ab6b08c214575c10f7fe016c000d373c80400b9b3b7fc006c01a7db0a65d98,
  0x6247d36da368c006c1b0001b01a85d159f67f607821f94015226c2f61c8c035ec6c000074a506828c250fc219830eb6371cb32e8b8200021885402030f48d61e070034bb59df80c001585d1246c7f601,
  0x2789707129414a2119f74a4000381d2948b24354d38b16247d36d9a4103406014d652781c001580e8205d5482f4006a7d9b0074a52f1ec68d871f49e25cfe070e16c90569c6568c002f08b24354d38b1,
  0x369040bc1681d871f4f8824960860a4a400d36d66f20a000bf95e090034bc8da3000561746a039f66c208401520bda372c03036b66620761d29278971ec1c7dd0511929001cbad99803a084001d29587,
  0x7900040dcd191d743dea834000b82f35e0b0000e074a515929124bcc2e0940dcd191d77a90fa2d97c2998c21290005617588408e6824001585d1a80e7d9b0074a54a60180ab440d88398ea7310268c03,
  0x764002c01803819068bc4a5b0074a52acd30b8437653f2120e83e19879d9002e6c9e1e0034dca2190028a5ca0f0034db59b5838002f07d23cd63e26c53c9628089791d918b5692755d3dd90034bb59e4,
  0x7346475dc37a94a0034bd36d6a09020012903a0bc2cbc6c01d294b006819c2b088350251e685284d764ea384116fc272ac887c61f4fe0f210110007d23cfe87c002f00e6c01d295d921c886d0f87c47d,
  0x8893f6819c1348988d4a002a8b6df188c004a40e82db0074a510c4435d3f0f09e764fe206220028a971d9001026c9c31b84d48dc30019865ce62f28d6903d0f13f4ec892880b3a5c30028a4ed3b00103,
  0x66197670d76842704400661970f43c6b1ef09d9c000bc4a40e6c01d2946c82c116c8e652a1f670d342e012203d0f2027c53bad0731b80b40d5d528001b01166197399b24a40e82cbc4094a70c4311022,
  0x34d0828df100081280f870c000381a0eb592c9a1000d76b03d67000045cbad998124484a40e6c1f600c0d2adac81c3d528004a40e528111ac5e7d9ac06828820b07a8e675d0e734110014a4a40e82c11,
  0xa2a587c40021089361db18dc334d0828d4a00129039b0074a5045cb12049ad9985285e82d9c09c3b0ddabd4c47d474e685007c5bfa852a3a884224df70cd3420a3044002fd2a4a800675cd75deaa41c3,
  0x3c4ee870c67a4fc3ed1b820ac2b00084e142b0f041a228911f2b000baae9ba29789000ba6e88c622002eaba6e8a6214002e9ba23084c00ba6e88ca080020181cd181c00b5ae985207002d6ba61380400,
  0x1781177ab440c570382e09c3b549bf684e63b800045dead10315d29039b0074a582d9c09c3b10c376fce63a9a17d10054905d4c5bd474e4a821529f19648b228d325dc31f4d874d127c8bc742de81cec,
  0x44574a5ac0e992150440381a2b05e1adb0074a546f590f4282addead103685cc2c11f49d2622c03090144819a3f42c3a93647c002fd2147c00d64fb7312687d2046c006c8e687c0d699d5280fb000ac,
  0xb95294d8002fe704a400ba73549800b5b3447c00d2f32ccd1b0034dcc4ee0019865c2e09c3b7bcac0000e074a56c129044572b06b178ee2adac068280f43a111921511b47cc3370cb721c422011000ee,
  0x399b20440e074a54da1342c3d0bc3c85152871ef4ec5309c0b4216a1ba23240a21146e0028a9221c0028aa8a140004f149e3665e9d6208882130034bb4208002d6b45e90034bb59e378c000440e074a5,
  0x1c452b95568899d0842456b594282e0bdc9890002fea0888002fd5655800662b672d973990b0f42f0f214871ef404271d0702a9a20e1a200119661973b91bad9cb47d2630cdc32cb4b7cf63e4ffb8ae4,
  0x72ce62349b268456983a1c20a7549668800038ac30d9865cdc32ce61b9a289225871c91b8000bc3c8721c0008c265a6894004659865cee46eb672d1f498c3370cb2d2df3d8f93fee2b90e60440e074a5,
  0x370cbad9cb398110381d2948d26d7c2155a80dec36c0c1685559c0c0006e038ac662b672ce66c81d294ab68a1f871d51c0586990e70d9d68800258a0829c98661e87000a298572400038ac2ac6e662b6,
  0x4659865cee46eb672d1f498c3370cb2d2df3d8f93fee2b90e66c811074a54da1f84cd7439a61d070795d5254a127087d5183d38db624ee0034bb59e57940070ca0675d51c0584390e001a21b8c366197,
  0x5492409e07154763d0ec3b90e5d51b734b9345d7875ea74e18318b9002d6ba61646c00074a5c25f4c220d43800a2a423b8002fca629800d2ecf1b8000381d295b21b80c87cee4082f030006886e038ac,
  0x31cc0440e074a52347d23e1f4a4d6385c33e09678c6e2984f881e5d618d240a2070b95275318b515b34e2c4765d4163b20a1143a2e4000383b10d3d3b0001ba20d601d294d6634a2730900f42f0f045,
  0x381d294f40b837684da4911b249e52984c52d8187a1946c002e40e3d02e031a10dd24d5b55d3dcc68cda09c11074a578c6e2986815620420d37d8eed60761c19d36d755b0ec0591b0004561c3d3d000,
  0xbd5247de51ec98289e382855d6b586357536c144106e0000c731a30440e074a50b8273691f79498289e31b855880eed60db6346e0000e031cc68cda0441d294a61314b6061e8651f000b9031cc68c11,
  0x381d294a636c0c731a3684da15504050154c531000bf4c5310001178de949a08d6220498001b80c7308bd534e2400e074a5625200451b52d66119260034bb59e046c002e40c0440e074a546c6e61c3d,
  0xd39260028a91cdf0000c730110381d2946e22c90498a637de50ec430dca37606e0006e031cc22f54d38900381d29589480b10451b2e4a6794a31fcdf4c42f42d9a13c184d8b0118df000bf5553600011,
  0x598e148167169f63b9cd75dea4f48e1f1f7889ca248527910b1c03837c700013d229f7248765d13d003549774e4f4000b9cc68cda09c681550b405f63b870674db735a737dd71283e7aa8f2288ed525d,
  0x47c3d2ab5ad6021548f4218783b8684c5085d0984c40054b59498aa1a0aa0028a919260008e1f0a24490840c6fad1f7778ee0006e031cc230b968c110381d2942e09c430dcda47d266075a0875852c4a,
  0x1c000030110381d2959d36d565ac4d1b8000440e074a5031cc2e46e2307061cf40f42f1e0865491f3b8aad6838d613152d3d1296603000385204e97704d3d0028a4e93a000701b80c7308c2e5870382f,
  0x6250e5541906071748d3265550000e43819061ad6683e5540009c25649530034bc4531000bf54d1f0034cb98c13040017c6012a232e4000440e074a51c27a7947e248aa2c4002c754d38aa0008d26d3f,
  0xb8d18000c7038c5395187a4e5002e9ba2337a400b82e4b89e0000bf8fdd30034cb98c230800491891e1ca002e6c3da20034dc41830000e074a504566481670304d38556185a14f5765d08324754d3953,
  0x74de03ace8314c7318e5461ec374ba8bce229e2e458b78b4a70022c8bce2388004540e391133751d478e7374002fa3e39c00039e97d0e7375f6374002fa9e7d800baae9ba29a7d000b5ae985dec002e1,
  0x60da2728751d9e5421f71e0771c4853d1fa10c91998770028a494b7000bc742de0440e074a547d31030b9685534381906183689ca1d476795087dc781dc717a8853d13f7ea91a99d77c83e309cdb9535,
  0x294b94204e1813648167168ba2189d7dc5a0000e4fd24230373d0ba0000e288a1490f40dcb9000110381d2967a794921fcaa29c006840c0440e074a52e56638520305671844d1691f55931554a72dc18,
  0xa29862e4002fd2d1dc006840c0440e074a52c47729c5a2e53f2308a1f0ba40508184921d9679a9201296616800030110381d2944e1811f7c85c2e8001e0863b97083d9d245b42e40029cb1030110381d,
  0xd574f318000381d2950b525a40d0443607025e1f4fcc20000c0440e074a56845a130732f0b09a94d06418481661805b47f5214f56248916bf5508b4f1de4a054ea2e5933048d1f223168002fd6e30400,
  0x441d29549d483d0f10a0e0a71c1e587c957161c2c40088d08288953d0a70000c0440e074a5169b2399982b16665c5f1804a16d6747cdb3083d0f10a0d352d58c614cb129d082d55a3d05a0010a0d24a,
  0x168551a0110381d294a60305f1285b2bda12c018d4b56d574f588db4824309ca71c1e587cf329c002f0110381d295b2399982b1972c434428af0f1a4110707961f46c92838af0019865c0e2b0e66c8bc,
  0x5596c134165acdb480151dd3a088c209e44a843e42c7070e1f529d60880035e4f0f8c2000110381d2951f0304d527520f356d574f588db482435a827050154ec773a8214e9430f8b500034060b22c400,
  0x684b12d7531885cd474e088211dc6e4a8272acdd480155a8220006e030110381d294c63a8e1569367944d2867f37400030110381d295565ac4d318002c5a12d753d474e0305c0440e074a52c819428ea,
  0xd6c22400110381d2947027a7d29c00188110381d294a60305c16cab670dd139204d85a0000c0440e074a5168a61a05529c226c8e6660ac4d96aad84d02dcb2bc5c35c3d0f13b088000440e074a52980c,
  0xd4d920d03a087516b1a9d38220c0770bc134f83a0000c1700e1b82e82c5a1a05a0035b1886e0440e074a52980c1705b0885a09c3b10c372b1bf684ea558c613d2029d082bcd31b800254a128dd82bc00,
  0xd6c3a0df53d474e1680e074a50440c16d66480ec0b8226c9a14004359c4d3845c4f8131dc6e08416360972619a244b964c8b228787c9761f06e000bf5606e0035b1680e074a50440c16d66481671345c,
  0x481671349d2eae51f1f140eb47790f7df0811f0a2f0b4b7f0d7830e314c72d4ba002d6ba6152d40062e66244a70035b1b83a0df53d474e0382e1681d294110305b599b26843b384774e8210f9b11dc00,
  0x381d294110305b59920384c61c47704c6e0e837d4f51d382e089b26850010c3b09cd86c4972103e29cba240dd7449f2e800a2a5b37400d6c5a3603a0382e0881d294110305b599b268500260842c827,
  0x1dc00998dd1f11d002e8d15180034cd1116002ead0d15002e9d0913002e9c810f002e9afcf4002d6d03413b800b5b1f3b000b5abe39c00d2f3ecfce50034bc78e40034dcf4e20034cb98c030000d6c5a,
  0x6c9a1400430ec2748167134e13185c1c47704cba084388892a2dee530103735ffad1d7389de809ea390e5a40e73b0ee204823d10faa5134551646347d251d27de429c9d7dc472f0b4b7f4a780c531cb5,
  0x1dc3a0382e0885a074a50440c16d666c9a14005c2746e0df53d474e10c3b09d2059c4d384210e2224a91d735d77a89f251d20840034de425c9d0035b1b83a0df53d474e0382e0885a074a50440c16d66,
  0x47c0c138342f5490882f0d000d6c0c0440e074a516c5c16966481b259c4d0e82e0ec430dc22685001dc9d2bc212c8d825c84420472f0b4b7c6e7b6e5779e0ad0c531d032d57040421000bf99c6e0035b,
  0x42cdb5694246c2425477795910a04c27900274002fd2b1dc00d6c210440e074a547c0c1384d0e8e66610a65eb60f1a472c3a0035b0382f0f03a428e616800d6c22085a12c5050e800d6c210440e074a5,
  0x129072548b250b927400d5c110840e074a547c0c135624804c1296a12800d5f5b044210381d2951f0304d589202789b25d8c29c00d5f5b0e80e0bc210441d2951f0304e5242c0b84d5892050c14061a4,
  0x304d5892036c4e274431105a42d4935ca7061000883050c14128bc2c0e65691b87c95250e97948814df056c5808800d5f5b044210381d2951f0304d589201383a0b82f42d490602c691430509d3a8a7,
  0x6000d374b67c11000a5d701d03800d5f5b0381d294110302147c4d1396236d200d05a0890b5241c29c3706096114281103a6902c50c77050241294241cea248b964c8d03000d6f57044210381d2951f,
  0x26c9a7e0240000c25d0724821048221748d269f808400d36d66f422003570309741c92400961f81d068282942158d6536d200553708400d6ce63a9273e016234b9084001f418070000388f234f83f8e1,
  0x440418c47198d882d9225f5c048320b500504db4814006d8f0882101000b5b4d6edb8248210000cd5d0b045490b42c35c721d02136024074a5299b071c5d3980401000011cc01000d6f5c04a5f1748d]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x1000398ea304340000cd5c04044693610b2587e1cf5c0482435dfd199c73e0ea090000335b0480415f5c044693610b2587e130bc1cc320b5416914936d2065d9852d473045b14cea570240035b0310b,
  0xab2265994c843f19d4001e475804104daa5c6bbae2b40dc00d5c661c9c70900003357d6d0b044041cc4c1a4bc3607e258240ba0b198745242c0d163934db4801956d43690580501e7c1c228490220e9,
  0x6d8440028a1fc821f58510c000335b0110a045cb11c4cad949660b206417d701250024480d76a0370e800b5b4bd36e6d644b132adadaaa03403c8c8c2372e79de6cb47821837cac370034dd2ee650432,
  0x36d5b161f0a303550c14274281153f240900028a4cc9d0000cd6cbc0110a42c11d7012090d71045a65d983046e3845014d405a18105c5b5245a000bc2c1c56ca1f4045a0035b0307d10c4412800d36d6,
  0x838d82346335549064177683a0000cd6c0442c110e8bc1281d27096280d8638506c86e07400d6c044290b1681d06490294b02789b25db26301d00357d6c0c2f004428110ec1935cb0198721d1b252563,
  0x48ac2168002fd7b0e800d2ec507400d6c0c42c110101d398ea2c83a168971f8342f047130b8400442b88d010008388d1f4d53e05a2405a002e6cac900034dcb05a0000cd6c1d398042c90b0449c258a0,
  0x44e63a9b4374bc0cc47524900000cd5c0e0110b044971f818111024fc92074260e8aa268903743352447198bc35c34105d9060000335b3a99d2755a02c151681a048244347313069534900034db9ac4,
  0x6307583d9865eb672c255242d0ccd770472079a4094000306319a0b79022254250000c03b5b0600442c1111090129c92687a3e20f6759865dc50cc25524d7198180028a0942500025105320940003004,
  0x58d5b36c90003570387239834730bc1744c588b8054b9240000335bd5c0e42c1c06011094f826c9a351c939834730bc11c4c524b80b4b935c151c85d588250000c03b5b42c1c06004044ea385c9268aa,
  0x45490b4330b0d71c874240ea674e10916356c121609e359fb2a875248a505414594a713088a317045d19160002fd7f29c00031373a42822045294000317c56815115370989e003571d072352a416090,
  0x299629e81526cd406000d5f5b0380c42c1c060110945811c662f20b35c340c82d4f1201d59865da4145eb240aa0889209400a28ce24000d6c472f0637306e16c535a0750000c03b570950b25c1c06004,
  0x175621600003b5b0301842ca02589c0458e630e62349b83cbc11c4c524252e107112652502d05a6409400a28cd094000335703b5b42c1107018094811f9c9398ea7320f2f047131492e02d2e4d71c85d,
  0x3149010331610b2347d2a8182509609520635b23849c044bc1d84c00c221d60b35d0d2dc2722417750810035703872175621d400d6c0cd5c0e095b24801842c96045cc83cbc11c4c524b81102d35c72,
  0x10000335b1610b1f4256c81825811204049a86e140040035b0380c204256c85842c8d1f4aa060943c9490103325920634e1280111304b00c7535d0d0b4a2224b708816066a601000a293922400d6c0e,
  0x3fde0b94536656816c180035b11cbc2d2df198633626a790200e1b23999865eb63d8f93fde0046e514d995a05b04400d6e227045327e7c04400010040000e0301142c18258582347d2a89401063199e4,
  0x3b57030040446611c631f87f34c185394b16c2514473160441f08c22d89088db0519c274270600003b570bc3107c936a42d16000d6cbc5362336c7c2217009400d6c472f0b4b7c636c8e6662b63d8f9,
  0xd719f1ac5e5799513ea01fc82201856407d0212e6382c229b906000d6c0418c472f01106025144531614b5345b36d205a1120d08304400d6db2399686645b16000d6cbc8886e0802307ce6428250035b,
  0xd000b5b4bd36e62fe8a0485e176c5d712f01d2e015e628ccf254a1959b87847fb241716d8db218221ddc0d22313557680140a9330a800d2f4db9aad126b667aaa0a85a0d000d2e8ab98bfb5b4da2012,
  0xc883002d6b9b4bd3434d6418a235c1fc8220043985901080850031101950a881002d6d34bfd71bb9587f14c00b9b4b2fe8ab5b4da2012d72cdb30180e4384bc0501d2e0c5951745e0a8439588d601b7,
  0x268bb614962403e10940a98080041312150278002fee6d675c4bdcf01c4050090002e6a2ad6d2f4d0d28814f5906012d700501ccf501e60c45d654880028ab9ad6d3759d703e109404e261020a3505bc,
  0x24000b58bfb9b4bd3483a209820434d641804b5c4bc9001c96500880c45e65488002d62fee6d2f4d206a00d35906288d728413c834bc07221402783165483000bfa2ae60485ed675c10ea09584d2349b,
  0x504322409e2349603573b6c01002e62fed6d2e8aa81110040801c907849f1894c1200d12561a988c04c7a73977238900034bd368ad659b5786a27c00b5b4b2fc5e175e6284a3d66a6984481fe23a804d,
  0x3c00a2b4bb5b4db98bfd6401a2012d71380781f5059f0186c1ac5e44559a98561e88228deb79ead262b66eeaa2196d06000b5b4dd2ee6a2aa8a2012d7034d641814c8120c922203e109404e00702001,
  0x639442282c6e4210034bb9a8ab5b4d0068804b5cd641808d9f1b06b179615799513c670794101808055595015f1582c0840f1fc8210e77639b9228180028ab5b4b2fccf9c9e703c78219eb5e5780348a,
  0xd701502d748856f2888e041f36393c2802d6f8100034d2fee6a2961b36cc04b5c0d2c90cc2cb21445e8155140503d5915843002d6d368a6e5b82349a614340028ab9ad6d375c1fc82200439dd9002015,
  0xd700501c08514330d13cc9b24c9405002d6d2f4da2ae6060010819f0485e6546b1b161b36cca20210795e19c4fd7043c98951d8105115f0b005c9559c90564f00f7acd60348a01400a28bfb5b4d1d895,
  0x4bd465ec200559f5145e0799501400a2b4bb9ad6d34bfa2012d7001062cd082cc67c6c1ac5e5855e6544f19c2101492261df7cc966e6c90b6c86f97a230010034bb9b4d060010819f0485e6541eb36cc,
  0x9d48c21e6301800b98bfd36d6d2c12d71b8a0ecbb2ac84b02067db91b05e2349b77c070034db5b4ba201224898015b86e83967db91b05e235df01400b5ae62ff4bd36882607f2480102412d72c90cec8,
  0x1da215d48a059460e03367f2517b246555f4b01e19c6d4f27b02005000bfb9a8ad2ed6d3405b36cc0040904b5c01ec90cec84bd460801667c6c179950782d5140602015580671b5dd9ed6923c56195be,
  0x6f0a123174036db01c00a2ae62fed6d2f4d017590040900a8804b5cc989524876885bc6ee845d48d059460db25c912c3f6877981f1759501800b5b4bd368a2fee60040900a8804b5cb36cc01406c9895,
  0xa0dbab2c5b102ca502c8021410adaeaec57ad1e7ae08596410002e6d34bfa2ad6d2c06017590040900a8804b5c6541f0c453500085043201c7f261cc2348ca1a570595f195e17886c03c00b5b4daa359,
  0x1354066e86020132856462c6225a8106000b5b4db9901d675c07c236dc40500085042b060a3215d106000d36d6d2e8aa19e60d89696c180028ad36d6d2ee601805a21e803c121785d4040100b592a35c,
  0x5028612049b7842022937894116c2b6babbad2b848434382054410c10ee0a9cfc46a3b02000ba6d63a0c884843002ead2e04819100d0002fed6d374bb987f0485e175e8d675cb26c85ec184bea00f836,
  0xd36d6a2002002e6d2ed6d3412a200100805019e80219f179957308d231b96f82d00400a2aa8d36d6b98bfd2cbeba2ea01805a21e8d64010240204b5c03c5d179012a010061b55c81f0c42db6edc1e92f,
  0x35b030ea0042f5a416940890f80f0000c044010102f0145c008e62b0062ac0802400d5ca3254a1628080000c03811004040bc3d0f13b0145c16cdb480156fd6a5742715d9c01800d374b654050034b,
  0x20114cf115c00b5ae9840530028a2a0480000c03920044010102f0145c16c3d670495b014054c24e8430000ed6d4f5ac494007b288985d0340000c03b5b0043d0080f48167534494007b288985d010,
  0x1882f0145b0743c0f4272745a0553a0e03e0d9db6b877748879f881344ef3c21b324833e91421481000be8ac8500083214882d883000be8a888000be8a085000be8a483000e83145320400b5ae98447a,
  0x4040bc051705b0f40210c27274154e83ea8dae15500121012047910c000335b004270bcdb274150f53a0f80516dae155000089805175204810035b0300e4818c83c8a15c0134a1f1e8f1008a3238db,
  0x24834790620400003b5b128702aa1f3cc550000c044010102f0145c16c3c0f4023a8101883436c432f26b1e59c2ac5521e6804000030bc36c27274140566d4e8a3254870d9d21e4000335b480db18811,
  0xd5c09044010102f0f40212805171010404d16c95284063a98936d2048c0f1504302006000bf520080000c044020180801800d6d3f1204a0000c03811004040bc051703d008100180834c4a1c0552a8e1,
  0x40408694d322c080000ed6f570180423c7d0721f358a0258e1634a2400081356404d3a0e03e768080000e0180447c25124080000c01011004020f42f0145b170090404d1280634c8f1f5f2018000300e,
  0x1235241c181a4d80200003b5b0200403c48129000bc3107c73130690414d48011000bf4b8100000ed6d010248f1f41c358aa258947918d1a4a24000f00006694d322c090000c018040043d0bc3c0144a,
  0x35b0300e04808004243a86a158060109222c765d4165183810a0a0d8296ac250000e019a52347d2a811000040443d0e408404180200003b5b7a25f248180000ed6c11010400e43d500e102006730f3,
  0x491b0f42f1c0080000e0335b02006010112488b1d88a095750f42f124db480146309d09c45828860e04d224823a98e094002fd7913400d6c0cd5c0e5d0a240043014611756212400d6c721306953443,
  0xf4391014015000020e6010250bc490f4490035b0219865cc3370cb399b20103c2b10a7bc20191036204924895708827258e22849000066951b1c0490000c04801090250035b0180402025730f3175a5,
  0x1240f0bc3c2b0ab28c957641102000d5c0c03b5b021b2010541259865cc3370cb3980103c230803824c102902c675024fdc50a9b32609c6300f0000e0335b150185003e0c50a4087008c2a08c00d6c0e,
  0x713a1f47c0da2392c4c070002fd7e07000030090102f0204468c020187510cda03c000300ed5c040bc08110112288b68c0201901024ab1f41c87cac3589679069140da551f204c5f5900900004020e6,
  0x22c3d01814056645943e3a93a08c000335b03c1c0102f020440448b0f445480db024021c88a130692f26a25c8488c4d1f0230000cd5d2036c09020021c8040bc440448a22c3c0f40609dbf274ea05015,
  0x2002018040f42f0f0440448b228091c87403db2398ac4ed631140b36d9161086024000300e0102f020440448a22c3d03cdb4801c11423645842180f0000cd5c2303c1c48009020021d0040bc440448a,
  0x20220480201804111011c85d7f564548130e5544985008c000300902022048041501c11101175fd5481c0000e024040c41f0401c0000c038090202204802011b239824404440c41f0400f0000cd5c0e,
  0xd5c230101f0241c384a40e120504930b43103c0808812008060448b2290173a0a1c85d7f47c245645d8137e55414027418d90a8110034bbaa000a800bab4b7f9fc378e04260c09c0003357d6c1c48009,
  0xaeb9a26b8210785b5761f009002d6d2f4db99e2211d49d6b9ae0080008e22a78018000300ed5c0401808008090480f070e1480230c41f24ca40b438045cc175921a450551a904c5f590040000cd6c0e,
  0x3854b69c6702000d5f5b0380c480e10bc3107c12004932902d0e042504060881801800d5c0c0105e6c9cc1ac6c480e1230ab828661c856019ce1fc7c02091a04091b5ad018002fc0902400b5b4dd2ee6,
  0x4a40f0034db59c007000d6c0403809249e36344f20129044000135b0380c6c9201b05e02003004020b80924895634a21d9752ae0a400560981ac2708835889141603c0003b572a989200090035b011b2,
  0xe81e1fee54a20f068bc74100b79e03ace87b82a00004d6c0e6c9201784e048a647c2e59c47198732c1ac068270008c2358708c0003b570b4320b93c07c000335b038064800f04402070a659e7a1447e,
  0x8db27304e1791f170ab09c0228ce15587119c600c8a1648f3976660cc270009c259fa0c8000300e01357d6d2007c0f018236c9cc1385e47c5c2ac27008a13855619d92120f3048606698b0b03304da9,
  0x558674816747c5c019b22ad9203dac1cc020444a2301d0000417812074066c8260690e169de40eb403c000100e6c9200180f07c237305e1386047c5c09c30079a901800d6c0c03804d5c2a4801f03c06,
  0xe0135b0304e178e1558674816747c066c80f0440211c732f26a4006e25c7c0713d0e01f0000e013571385e3855619d1f170064801123070790981fc920e9f204c8e62c110035b038040304e178e1,
  0x10407000bf9bc11000041800f03c000100cd6c066c85e048111104a0680f2c80f0000e0135b0301d178120ec4e3855619d2059c7147c5c019b207cb23624d6c41a0440211c7353900058972241c0f811,
  0x31b2731a3020060144c3681200c8d2304b480e14986737c07070426a8562ac3701c000100cd6f5701926014500204c11d5404c67384df6c9cc68cda048032348c12d202e177200a20450d2485601daa,
  0x1da3130da505454f033018000300e0135b019b2384057300868c4c12c0311cda5488c234120ac070e423070b80454637c67664165d4f21fc070035b2e1b248033107526ac9215974434a204400d6c04,
  0x399980919965c5072080285eb044000100e03006d5f5b2f001730b052c1b1406319d44a8d541b9a7238151fc823a99003c0001c080000403806d6d365984f01c000335b03b57385206c80603c0573008,
  0x14032c013000040380c01b5b1b0540041172c0303447ad88c2e19804c1b512a32388a41c985d5740501100006d6cb8711c8218802390704c921427b04c002fe7104c00018040335b0046b1b0542f00f,
  0x26c1d0000809811050000106c1ac1104c8d26e03044000180ed6c0487dcc398fb6646704c000100cd5c061b054045b00681361ca3254a1669c82f0030142c941ae2a45693c11000040306c0b9b0068ac,
  0x1ad993994b0986c00c472188c9d5e4158270034bb59dd098000100ed6c060206c400982884f029b00b98d6b0db1592307c0001357038060306713c0118d055502d0b1ac510251c80a054ea0d00a00013,
  0xa82f6c02e7219a2a9ac61c190b08215a92941230557d195f50b432340cc86a013dced3d4ca20ce34508505000010531e8f50c800314c414c2d00004030081b0010bc2e669ac0b0566b82a0035b01357,
  0x80c2a00004030081b01409db00801c26c8d80c140000e018390815204031080000100c1ac6c04c22070ad0f55209c00d6c0e03006010081ac6c051524007b288980741f9ed99098e63a88a5d0db09c01,
  0x848c0b01c05d004341b09466398b841e55248170007805c170000c070a2261c83601b05c6341417000400c5520b0000100cd6c6c0a9b01adcc40a03034e60c478825994d15a0704f085eb0840026c8d,
  0x5182c0d41c08d052e0291041b94d51218170028a57c14000041b46f4d17d3a811000040206c0501709c115490007c98360080001702027050180442804400010060380cd6c140206c6c0015054036c2a,
  0x398ea52d745f446055050503300d466c0180000403b5bd5c6f13c0a6c02e635ac36c568251c1180a000d87180a0642e76e0a28c18000040180e0306b02011054db1b46f398ea731a70504600db00a944,
  0x20110546f0620341d0d22c1900004038060306b0206f074181501c2e0a27201a06d44060000100c01b5b0386b074081bd5206027071b00c4205001800004d6c0c038081bd521ac6d1eca22601802999,
  0x3a99d6210d288985d01b0035b1186352c58064000100c1ac01008056c02f0b813025872540900004d6c0c1ac081bcdb05d9962019118632f001008056c02f0b8136b187068a1720170000405cdb6206b,
  0x13c170206f7306e1f47c5d07f09c1c6c0205041b00004d5f5b038170246b0206f664e63a94b00db04f1455043307400013570300ed6c170246b020191bdcb03403ad9b00a88c6613c504200cc1c514b8,
  0xf552060000180c03b5b01009048081bdcc68cda0bc2e08e1f071872551b2a99a118bc2d2df52cb013c2db95e005c00010081bc6b044170241906ce602c240620341d0d22c09000040335b0381b2f01d,
  0x34717549c2598c02400011b00a8071bc090000802000038040206f0241205ce6660c32b197ad8dc72cf632cb4b7cf93fde0060190aa13b9529020000301c06419001c861ca10640001009048081bc2f,
  0x60000300402427070ad01c3d1bd5205c000135b0380c0246b1480747d291bc46b94bc2d2df780ff3e4f6ad998730b052da3068c5298da400020bc2e2618715c8b04c00024090035b0180e0100987c13,
  0x7c0a02800d6c040380cd5d8d36caa2f0b4b7c130240801de346c6d0444f2985705556b9402015043a9e02082f0b81e3158261da021c597c00200004021cc408263981e13da688882064000387f248aa,
  0x3a8149e86c00dac41056028000106819c03050140035bd5d999e41f1181a000bf4c00a0000ed6c040300668c130218c2388a634db0086c82427028e62b1346b0150ac3f4dc0200004d6c6c2c14b3681a,
  0x4009b001c6f025cb036b668c8c660da0bc2e61c0a00002008000301305c18065a3009cbad998028053684c0080001b5703b5b010170618c04c19228aa2088e634db008080b8300780a1dca90a01a,
  0xe01802020300781001400008020000c01009009b001c6f0142f0b80a070232620300800d6c020242f0b82361dcc264e67240a000040300e01b5b028026c0071bc0901614548a62305452d872b005,
  0x1b1520203f51054850010a88c07009028b34344f18c782895402c155d0090000e030060135b014020486c548540a81c8508c024080fd4400425198e6058b85d40a0000c010121b001260924350719809,
  0x80101c010000101060004000040417802000040180c03b5b02002048011b06b016145483f510099882200c8e0618d05534044e603c010000e0180c01357d6c0500812]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1.refute 10 10 1023 63 933 81 0x70000000005d8a4b6a0000064880000196a0000001a80000006a00000018800000062000006588000000620000065880000000000000000000000062000000003dc8a4922006292488000000000000000000000000000000000000000000000000000000000620000000000d8a496b000000000000000000000000000000000000000000001df79250000000000000006a000000da80000006a000000da80000db6a0000065a80000196a000e0f1e00000000000400000400000000000000000000000005f000000002000a001410000060133ff00a7598c1ef7f0000e3598c3a40f0000e2658f3c5000000000000008000000000400003a400000002200000000040000009382480001011900000000000080c9700004052485dff00604a01000f7f44286ac067ffff54b8ebdbddefff74a07a78cd4fffff7f6f7f7ff000efff6f7f7fb000efff7f7f7f9000000004044181b00000004084900000e200ec0d201188000040e0800001800000000000a000020844e08418da802000000020008000000200000c0000e200288df0100000000600e7109b8000000000080000000000000000004f04080000100000008000000080000000000000040000001000000200c040100008008400428012a005a000fffffffffffe00fffffffffffe00fffffffffffe00e427100900c1ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1.cert (by decide +kernel) a hF hC
