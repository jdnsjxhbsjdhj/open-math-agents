import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2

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
  0x70a001c2bd8722f0dc2800782f61e1385000f05c8b8470ae10003c1722e11c2000722f61c9393724001c8bd8724e48003d866af700032b668f6c0032b004f680032b002f64003917b0f0595b2b000f61e0bc1000f61c8b91,
  0x782d45ee8007b0e45e0aff7a0001c8b5079c001c8b4f798001ec34e796001ec34d788001c9307728f0c00384724e59cc3c270ce6583bd160e001c2b9378af39e83c2000f05ec393798e4c003c17b0f2dc980070ae45e0bc4,
  0x36f90003df03e071f13e3000d6cc7be2000d6d95b586b6001ec3596b6d6c00391782f61ad3e16b6d75ae35b000f05ec3916b2d6980b5b7c2001efbe07be00195b4c7c0001e23df7be001e5bde7be001e63ce7a0f75ef000,
  0x7b0d4df53ea000f61aa3e97d4001c8bd8782d55ab3006aefa400392722f05ec39472ae5c0a01e07e0f906b9960c848420444167f01620d000f61e0a0d7d0001ec391782c19f3800724e51f30007b6f71e1bda7c8f94003e3,
  0x7e0fc4433f2000e45e0a337e2001c8bc146cfc0003eb0c4199f78006b6198349bb0cc001958087dc001958067da001f53eb326fb0003eb656d79f58007b0d7db0b607d6001c8bd8782d85b13026c6d84003ea656d49f5000,
  0x540b8f5b550aed51a91930107017e810380001e0b914662343f2450a0155fb1bc6b4001e0b917b0cacde3586b2d6980b5c6ba6f00032b00c758ea811012775fb00008a11023bf47ea001f59c07e8001f7bf27e600022047,
  0x44403811027330770003917b0cadb0b606bc7ada98296a46dc3604c3fa6a19db3a44a001c2385782e4595bd80e01bde2b8608a11023a3360ad8c388720280600cb6244a701af35f6c0700003c1722f6195b4d6988b5ad212,
  0x1c8d42c1eb6a60a5a91b70106717201001c001e0bd8656829a6b4c6c2d81af21011a1f9fb22268208813b40330754eb00e012774070007b0cade0b91414d35a63616c0d7982a1045cc19980070108942c23511a1f8ee1dd,
  0x7bef99ee019028061edbe77d011506bec7dafb9f9bf501c044ee1c632c1f1129dd5c80019580944a001f519632c001ad9c83b8001c2385782e45ec32b3801c037bc570cc191701603205db0a106c0c15050716bc108ee05a,
  0x3e4fe00032b724e45e0bd87280501f03f03ccd59a3063e47b5fb0600a21042ba333d48b442886058844fe02b7ee001ad875122268e53f6000fac280520aa6f1b1800656ce9b100065600dae800708e21ae000708e19ad000,
  0x668e55cbb067f2fd9828423da04dfd0513e40a41320a3d48882c8881068c1fd000722fad95bd86c67b5a9b5236e6a1fc33a04ccedcf39b73afe80035b0fe1f4411e47f2001f583f07cfddfc0500a46f1fb800722f602a055,
  0x6a4265a79df69c1f842b4c5b602c003d86a6d51fd800782f6047084414880003c1722f61f5b5b656145b1bf97ec8811121010e2203988539a84d1a0350b27a0cb84f00e03c059b501600195b927d6f61e0b917eed8dca335,
  0x7b01b4331a23e2cd0173353eefe80008e13226cf01e0000fadfcbf644488c4bbf7000e49ca39572efddfd027076e780581a736e741d800724f05c8beb7b0cada1b42680e500b335668145b180b46a88118b55084fed829e9,
  0x7b01b8360583707ada93537fe001e0b917b0cac2104745c8d42c06c3d66dda9b527fc001c23867fa109fe800708f05c8b8601c11d18bfd000cadadbc17b08410534d6980040119c32e0281aa1312824cef3fc000d6dc8b2b,
  0x782f61ada1060a1783020a69ad30d100d09884c0d8353fa660173fe000cade0b91128ff4499c811e1e0e480900a01cea99c32e1f8113fe5d20342b0575a4b311a85201a001e0b917fe8d576a390da034271b801a001c8b2b,
  0x420021ff19c0360440821312824cef0093ba25447be16b0798cb880044889f08007b0cadb0b606bc00c041867fc001e0b917b0cadaaa0a7f80b014354326d49fe000656f05ec38470c829a6b4c7f8ba5ff0567f800195b91,
  0xf05adb917b0c15050607f48b98305637a6ec150593e2fe8003847b0cade0b916b68418285e0c0e190534d698ff0030087c20b016817426cb04a09300476cea8780fc8d51c86d09c7dcde86937a001e0bd8656829a6b4c,
  0x3e20b9ab0007b0cac1502905cd50c9b5205c001e0b914628b8423ff000d6d95b91782f61aabfb6a4660c982f060674049e060a84d0805e128ff0213fc000d6d95b91782f61aabfb6a464ccc02f33a01c182137f4840433fc,
  0x7f2fd82cb05414108f6bfc4688c110400000f05ec08612e841ab8237f800009814444d5c003566ac001ec3916ac7c817356000fac170297d20b80032b6b6f05c8bd87d6cd59a01702c6601a8227ee8d5fe2317fed5c2cb56,
  0x668145b1b4307602c0c81460c7c9f49ed7f2fd8173fb084104f535269e164c9b4e46c08da6097684d016e2db1081dd2003b000e49f5b5b728145b1b5680005c0b00b33008805800656e49f5bd8782e45ca335668c18f91ea,
  0x5cc150503b716b9d1cb3a44022442b3b3be841a90236a686a008006b6130259a2076001c90516c6e51cab97076e65cd39c73cb6c0581a04f00005800722f61f5b5b03c0640e9f233008d6d800724fade0b917b0cadca335,
  0xa2d8dc5ae7472010eabf63c0239a92316a6d51aa9d5000e45c23c17b0cac05b8666acd1c438a716b9c02051472d8e008166868403f085124829a6b5669809ceab4268075400384722fade0b2b7b0e19c438a60c7c9fcbf6,
  0x7f20f8173fb3d4d49a7993328d3811804698d09a01c6386e2c3b0485d864c003847b0f05c8b2b7d6cd59a00b70c145b19d5076c15fb23511c26518aec6aa121fda2e6a4214ef9d5000e1195bc17b0e459ab34016e19c438a,
  0x1021f8401d142e8e04403109e8b9fd1ec0b266c00099136b99730007d6d6c4a09712078df4800782f6109a18132d580035b03c0741019b3aa001c23c1722fadec32b016e19c438a0a2d8da1b356687540c814030c18f93e9,
  0xb27e01b800656e11ec3eb782e45c332c002fa58381f676ce9081d106e220fc22e0b20dc003846b6cade0beb722f6005b86710e29c585147264d83b3b674cb0011d5002d8da199b038d59f4b065e008805342680635732de,
  0x6e069101e03a082842837000e1195bc17b0e4405b86710e29c585147264d83b2c00475400b6333607dab3e906e78047352462d4daa35506e00195b847b0f05c8b86658005f4b0703ee21c538b472008ea83710a8291702e,
  0x3788f025037000e11c932b7d4f05c8bd80a202dc319372ce619600260e7541bb9a738e79cfba1336c14f030305ce8cf480b000d6c2704c0966fccd800708cadf5bea782f60c980b60eced9d386658008eab88714145c5a39,
  0x37ec19fb0026687559abc306e001f5b5b06c0fccc1bf000fac2604b37864c003c1722f61c93856c60ddfb30602ce51e2b2c06e00195b85724f05c8bd87d602db1801668cd5ca3c572ce6183b9a738e781202360cfe1f489a,
  0x5bc8d4f008e0040111884270ce2173b8a716b98003eb7d402c2a06036eb780032b6b6e49f5bea722f601b80b7ec2444d075004cd0f39e066a1edca3c34727542a1b761415c3001a3d26fc003c1722cadec00b6c60dcc99f0,
  0x6b6cadb19bf60cb981b81906c0fde19813aa0081b800724e1595bea7d6e45e0bd837ed8d830370167c00b039728f15e33c3658f1d9dbca004f219d3c93c06a1772410ae7a51702e10c8441b8007d4cade0b917086fc1bb63,
  0x16d8dfc1f238214cff0007d6e45ec32b7d4d6cc080b6c6755e18140307b4ca03e7f07c8de0530ae128e09ea3fc0140382c318664109bc000cadec0026687559abc337e001adb2b0320d81fbc330275401181000f05c8bd8,
  0x6586f0003eb782e45ec32b7d4605b1b0606e02d1989446c6f0049fe05c7a82480435613da7b4e6981c8dfbf9686050f6857482b6c0eb42602d00e31c35b81d8451cc378001f5bd87d4cacc2023684609a0241000e45ec3eb,
  0x7467f8003917b0d8dfc1ea05c7f8003eb6b6058138223306f00039b73a100003917b0fa995b84016d8cc09bf37864d6f1f207c0cc201ed32810802386710b9dc538b066001ec3c1722e48df9816c6c181b80b4661c8de394,
  0x7b0fadf532b0660dd82ade01664db1b88802cb1c501602ee2d082e7472ce842b3b4146f4fe34d36ed302d2e95b6001e0b927d6fa995b917b00cc1bb055bc02cc9b63728e542139736e6a19d33b080e79cfba13787c8ff02e,
  0x67a8dc003d86787f80038470ce21c538b71a8ddc7b9006e001ec33b066001ec3c1722fadf532b708d8c05837066c14c9ade3fce19c42db7140059a38b66a8e5e1b3b674bb8d41aa10a1590522e036fa50980b000e45c23c1,
  0x60a7c0f0363610fe5830393e61282484d3d26cda6b4c610001c8bc17b0f0c1202360c245f4a0f432071b1800016d540032b00ed50003e65cccb18380070af15730006b8e2973b8b5bc001aeb620160cc1b9fe46eb6c00391,
  0x947a4d9b4d6980040035b722cadec01b03e070f498f69ed31a718f000e11adb91656f61c332c37e00800bc36aa0dcc9b083e0fbcf982b03e070f498f69ed31a7001000e11f53eb782e45adbd8656e19961bf004005aa993,
  0x3667a57f8146a2d41a734c33e6800284a3427b02e9b3000d6d95b917b00059ab346aa0dc1db4d05cd30cf9a000ad00251a16827ccf885f0d40500c202366001c23916b6f6195b5506ee19e1b2c0046fc0099b31e7cc2c865,
  0xe1195bea7d6f05ec001030050c0b35668e19aa80900a6517403e7f2205091bf000d6dc8bd8656fa800b35668d541b83b366124241f33440500c1ec0ae174f89a407c024ca1b3000f05adb2b722f6000b35668d541b83b,
  0x67607c0e18f674048e21901300e9149a2000f6195bea67886d9d01730abfc0035b708f05c8beb7d4cadec35506e12000b35668e19761a269e6cd9e81437e6902eb0059e6dc0f03e0b0cf181b3a112234c21c9056d31a71bf,
  0x31eba19e345674d10c224102c848d1000708fa9c8beb6b6f05ec32b37e0059ab346aa0dc1db05090e19760990f4124d29a269e6cd9e9a40bac01679b7116160e5b034680b81334e596d31a01c8684218443443c6d1407aff,
  0x31e02409190344001ec32b7d6cd59a33c6748a4c39c402c254c8ada01ebfc0032b7d60140398330c08d148007d6fa82b85836e69000384656e45f5bea782f60df80166acd1aa837076c14243865d8265fb1b367a68804805,
  0x6b6680d00007b0e44f61ec000b6c059a236667cdfbe07bcf2d760000360acc21bf000fa9f5984308001c23c1722f61959b3002cd59a35506e0ed9eb8669e124242ec34a6fd8287a132688099a45dac0d1a02e064d39a62ff,
  0x7b0e44f59eb000f61c8bc1600c000001602e0d4cbb63000d6df599732e001f784d3da6c0dd34f016045aa8000320580bb0869e001f599c610001f51ba374001f51b0360001ec3913da7b4003c437ef80f604a0926817f800,
  0x106211cd9cf73a8483f80c000f61e0a12424001adbeb3c6e74000760ee8f1cd800116229f8078120875ca0003406bc28388000fa8c618c000b797fb003087ac0f81c5a0f88323e0018f2d76bcc108f40060007d4b4168000,
  0x728001efadb6b4b797419f0ae158241b109c6c8083885da17440880476ba00035b346e20002de5fef79e5be001802cd119f0180016f2ff7bcf2df03076aa7b1b19ed6000300a98c5a06581184e022f881a01c710121ca1dc,
  0x6b4b782b856092121ca388710001c42347d28d42905078ce20003917828d51a800722f051a234000d69838814768f02ebe9710f180805269ef9dc40007d6d6cddbc6000d68408804768ec003df5b6d696f048092718e1b9b,
  0x790714418105caf24003d8782829e40006b6ba97500009412cf9aec000f7d83b5a5b6bb16f00c5d0e20d005e0a0129e40196c67cc060007b0e44f99f3000f1df39bf7d2c11e40007b0e45e0b04608001ec3913d4f1c002db,
  0x5d8ba8d00497947cd8204e0f0bdce8093794001f5bea3a0740003ea5eebdc001b36a88940630702804d6db5a5bce50248483e6c102704b7d26c175078116f24149f10a68ece2a12020d3de50007b0e44f89f1000b6dad220,
  0x10e2211e23c000b6dad2de0901243ebc97f68c04439b10c745e48007d6744e8800722f0518230000f61e0a0b7f60016db5a5bc120249a2116f21e4b9b7920001581b7bcfe8003eb30cf78003df6a889406307028b6dad2de,
  0x288f16d1a00bcbb0f4bfa4780011e35444a689c42e85b4001efb5444a03183814026b6dad2de794fe91e1e934012d1e0007b0e44f49e9000f7de535444a031838135b6fe9b18146b4b79ca049090f24ee2ea73612cc7ada,
  0x5bc12024b943448f18384b792bfc061bf0ba159c43045d68ecd908f3960491d800026051fd2ec792001ad9cb396001efada5b6d696f0480928f0e21c9736ba0003df478684cf9a009eb68003df5b6d696f30744ad5006013,
  0xb0b38e10160a684965823806001f52cb596001f59c2384001f53eb59cb38003e6659008003df026050c730832008c17bca802001ec3c141ef28002e85b4e504035a0f872cd10105d4b6d6f04b0ace20d9388000b696db5a,
  0x7828b5168007bed691dae97da6891e0004768ec002da3448edf723b000f7d742da728201ad07c396688082ea3b88f16db07476e2200b008068ec002de804210419a2092121f6bee73674ce21c33a20404507f10cba91e84b,
  0x7de2200db045d00000c8147d0e50002db10820d743074760640a3ed424fb01f388000f7decbda7b6fbdee3c3040075f101b6081dc431d15d0001efa3c7b2f69edbef7b8f0c1001e03af880d9f70aa1b41ba2d090b6800391,
  0xec094e981040ebfa0305b3a6001efafe35e19c2a1f680c000370600d881d038007b0f0508c050001dc431d1808001062df10ce20003ea7d6b7d6f8007b0f050620c000f7d722db6b4b69c4394786cb01001d7b2f69743e2,
  0x302f0d963ed7dc081ed1977c40a01e18c3a68ba039ec6087dc2b8560907e11a9ac716094082ef3ac25440a171020002485b0b301a038007d66aa03000722f051722e000fb5ad32c7b4631f72db71021041a35808c110c405,
  0x6c001ec391782c05740003d8c102ba2e1110117200011c26d70ae1000fa970ae1000f7d6d8953080800f01d7c4fb1ed3ed47674c003df6b4050183c3658081ed3e212a00040881000f7d7235a6b8b6dc52e87ce0641b03f,
  0x3ee154d71af0c80280803f3a824c430783021900035b3b6604003d8722f058103f000611f601a078001efadb6b4205f381906c0fcc0bc365865df68207b40f1f1028318b851aae480e8b9c408b794ba01284a0c20dcfb054,
  0x7de74d6db5a1021911e9db05c0f814bed3086fd1d81d7b6f70fb8550da1a0d900a0207503d07842c0d8003d8722f05819db000190320000c80a0181970c8001ef8367deb6cc21bf0780800f3043d8fb503857476f69edbdc,
  0x108235f880e3921f8029c60c80019580500a0001b0360002041b3e67b80640a3947b6f9c3808b11c114e5a0d7d8fb8083f506c0016d9d306cfb80083c0280d8001d31020d84709b132e51e182003c075139970500d800036,
  0x8001f5194328001efbe7088f99ee3db102e5df69d3022750cb22542c8484208d01c7257080005408d03a16000f7dcf3a0594e89d1a07000e65cd39c3a8001f735d351018209d3000fa9f59a8350001c9395102001ef88e,
  0x8e808f681802e88a0480048ae54228193db020003d8722f0582b95000f05a2b03000e45a2302000f61a1301000cada02ef000f9c238447ccf71ed8644240a9fdbf55c2651f98040241c0e2ae100072ce287938a00195804,
  0xe45e0a32464001f7b540c4fc5ca80b45a21842c0a8160a81f20032813435804357028003eb3566ac003df3b70142f82b59a7a01a40b000f7c119db80a17c15acd3d0086050007b0e44f41e8000b2d77b01604c0e04046,
  0xe2c142286f70ee240ab5f6bc0a81183e416d444208646c15599311006020269aa0aa001e0b917b0cac2aa4568ad11a1340818d416534e698154000490b8e2d2040c000fadfcbf900002d703e812c20922c0b000fa9702e0,
  0x2cfed0f87241671977a1f000f61a0a0b000f61c89ef3de0001502343e6a8003df72ac1c0a01646476c1f40b114154e01c90aa000ed80b10622922a407f21d82a9cc0aa001c23857b0f05c8b2b78a0598338608e1c022233,
  0xbe9010f8006b6728e500001611c220457ccf71edbf2812154ca80072ac1c0a3f102a059f78626a90282b8490aa2143f0923547bc0e9fd43e0ac1619532803c021850aa001f518530a001f519532a001ef8920fc21583815,
  0xe61ce603411483cc3000782cfd99000722cf59f311000f6c5cbdc622ce5f32e6664cd85c800782ce19b000722cdd990007b0cd9888006562e45c8007d4b3d67800174d1d1b0006562e85d000782d1919800046859659d4,
  0x3288450f3d07f6f31fcbcb38cf810880001620c4223e43cfe50f0007880b1f018661872446211000f05ec32b10820d0e33f7a21d83ba11056f099ab34622cf19d18641e6180039379ef3507800656f05ec3fe6c2d81af186,
  0x600cd8003d0798f2df030c5b0d69731111a6c016c0007a0f31e5be0618770e4ad80f834ce33007da444d12d8000540ee1c9114c300035d008d88058337867f869a376220dd991116007e4a820b378bbcf6845088b380a823,
  0x7bace42b9a2092121f7234736218e8b39000f39e5be03406842eb39000b61eea1166d00869b00222ce16f3e066ef2de7337000cd9089115bccdcd01a10bace00005766ecdc00049090e6ce808510c8d19b8006b4b98888d3,
  0x24c4b8b825c4e645c970007a0f75e73cb7c0f71ed8375d467c258057da7a4d081807c4b8ca27400856ce23420005e8bd97652ccfc0033c67ccf80036e17ecf44e8ba4c6cf80032b180cf40032b17e2fc0032b184cf0002de,
  0x688001b20a954e5acb6274566000740a91520007cb646caab1b311021a331b3aa055ca89598cf2d82cc54aa8152000ad95667ed90450770967a4b516f1f43ed3392e4dc5b07e91a22ca9886aaa28a5189f28e68400027b42,
  0x30fb5779ed416c05003020d4c0cedaed4680f83b8867d8651679c43a23503408a2b6915879ca0746459f36467ed09599792fa43887a962fc440802a123e45d4ba8b28cd10972a925c001b23656cc3e4742aa6d0499b4b6a,
  0x5c665d840860440d4f63390b222cf49e6020049fbb4546a1b01a8007d46e1a28006b6798f30007b0f0509b39000fad71ae3000cdca84021a6b6042156106f75088a2142b799cc0379cf2df01a034212c2504f3d27b0cf819,
  0x36ed38001561167283d1c42b6cfda38000166f0f684508811d67023424fe5fb24568c00040b9710820c1aace350059cc9ed08a11df7bf45f67b0433f0116798080123aa63c1a8007d6bed7d80010820c220433da0640b017,
  0x4222885081602a350f6a0008a11023a4561e6a1a71e97ec22dcc84d424728e59d53d81e80903a3886d0c895b0d48d150ab32d45bc7d0f14ced40b8351000971399176a0000bc9042fa43887a8b52c45cbf2a1542001f53eb,
  0x2f25f54b2972fc53c5b2b75543e0858006c8d815314827651d5396a2de99d341702724905627356c36c8610b204a38560002d65b13a360000bbd05b017dc02d813035b0f75e73cb7c04b99b950804205cb9111a6210ab083,
  0x22410cf49ed40005c6c01f7eec3d1120346a19c45acd3940f43d3ca80a710ad8ac2424c098b672163e1339652d0a9cbc97d52cadcbf0ac000d91b2b666ce5ac7c2a72f25f54b29729e2d95b0f8000d91b2b666ce5b0b82a7,
  0x25c4459b95080434d6c084106845f700b68cb2c560f8088164219ed3d88080b01f3082b0001a869c1207c0005b0f75e73cb7c0fb805b646cad989711166e542010d310855841a11144bbd05b01604c0da8bec3087ac0f044,
  0x7ec44604b46144001088a2142b619b950106212010d325c20488b9706afb805b46596bbd80b0260702445bf668e7285607a67c42c860450888f87c3993d2754508003da8d40c8163d27ac2c10c00011823b4546a1b085800,
  0x10c174251a147a15c860005bc711758770ba17cd0234092430000a27da285e23e066cc019c1dc3927183e0ac000285e23e0144cda010d36004459c2e9344288000a105c02de23e0422541860831090086983c02c0ad091b3,
  0x6a288000a27dc285e23e042234c561506184309708b1147103b9bf672c100cbef3da284000847dcfb4e581025cd3cf684508811dfa12e00100d7519f34213c97000142f11f030c10820ca80a27dc84488ade218229ceaea,
  0x56770e303a1008903e99f000c0006307102e5c5135d6c402c19acb3607f9cc9bc086c44fdace664fbc228233d887815bd0144000063071446fcf63ef6aa7b45610c69e02c088a2000fa8d490c000fa8d30ac000c0183bd0,
  0x3e284003071a6285128056a803088b002a0288cf9a93d81242c9a8018001efb0060e6fdb18353b8719fd87d352001ef8a26000318388172ed75b100b066b2cd81fe7326f021b113f6b39a73327de1141185c3d8878fe9db,
  0x344014d09a00c2d691d2e910cb6c3b9d01082202eade0766cc063075fe7a40c8181ae7b50106a3b60f9f62cf1a81a1229112ec5ed3aa782b44393d99f000dfdb73134ec5b08690e49c34c888006c83e47d2ac1a60010da21,
  0x5bc0ecf4b0703004c2ea020d4218e80843b60f9f60e83287446ab3e6c8d95b33671a80e80b99101e694f686848a35c479ca018438d497e220a648ba8915ed105780021c43d501a9000f7dbf8b9476bbd05b017da02d81303,
  0x3d2c1c0c0130ba808350863a0210ed83e3287446ab3e7d80e80b99101e694f686848a3e8579eb1a6440578006c8a9d5716c3d6001ef8b9476bbd05b017da02d81303344014d09a00c2d691d2e90eeb6ce20981106cc5082d,
  0x2ba30d32a3d0005a87da722d85c110a6a2505608fa694c6311120004d49688ba21000440869fb422001b22a65565b0fd8007be2e51daef416c05f680b604c0cd100534268030b5a474ba43badb388260441b31420b56f03b,
  0x1106cc5082d5bc0ecf4b0703004c2ea020d4218e80843b60f8ca1d11aacf9b23ec1a80e80b99101e694f686848a67c5d09d1ae23ce59ca0182bd08a2447a5e4be90e21e6a5533242005acb28e956a2bc0036454eacd5616c,
  0x3283519f0af2ec5ed3aa7b3529887d0d3152330aea9414200110a6a25047d36a62188988003642e05a15227b0005e8bd9762d65b0b2ac04ea001ef8b9476bbd05b017da02d81303344014d09a00c2d691d2e90eeb6ce2098,
  0x3d8bb00a0af000f7c5c80c60ed696dade476015f6aef016688d983b416685749a06021842eb026068e83b88810c710e81d111e260421ca396284168170263541d1e93da67cc88181ae2745d00f404694350683b69141f3ec,
  0x142205cb8057dabbc05bf639482d093e70f4c04170f908a11023b026068f987b9973404c6a833738d89d01c4744e8dd22003d2e94268d73aa075d30123d02bc1a9c21f40e8d486a5586451a10d1982a53c15d13ea501a800,
  0x33e3d16eb2e0264ac9704178c179fa035000ac9b699f000f7c5cb0702a05850a127ce0a81184508811cc500444a048c59c27e8051f718201607565ae80ba608003ea304608003df1161c05c9dc106238e5b6460e3500a816,
  0x824ba03050732e682539c608e79cf82b742f1dd19a5000fadadaf825c001c8bc145e4ac003df6c8d95b30b960e3a1b3b686d22844588e0e05ecee1cb2ec20c1a9827ecd75f701073a1fcb31c35481ecb09d96d4dad12b6c,
  0x64894c898d000fa8f118d00002df73ed6ba2e583815142205cb8f42c4e78ec9ce0260503c98d306638091cb45ee25c5b9a7385880038470e8bc003ea39c738003ea5b87640000b7dcd745cb0702c28440b973a04ac3c877,
  0x7daf1e00943600588003ea3ae2c00000b7dcd75b23656cc2e5838e86ceda1b481502c284429662c4ac8cf87438a041fabe72daa9458180568a9053b6a6d6db0538007dc1d03aa287ce635fa8110e8001ef8740ea848c682a,
  0x7125b4003ea7d677cb30007d4780b1000172c1c0b0a1016fb83a0a77ce114283c60e8001ef87512277053800016fb9f6b5d06a2e58381502c284d288610a29c3a1c5020fd5f38910fe7383d8b044a5881582a80a1d0003ee,
  0x60e05840b977d004c0a20541608d77a12112214b335d7dc69df7bf57327cc0801c31a6680035b334634003df172c1c0b0a114efedf3be80560a822847026051092053e626505bef5defb8b11660081f9789c639c12517b8b,
  0x90214eba4b046201971d9000f61c89f23ae001ef96d172c1c0a816142205cb845334fd83ab5d7dafb8d3bef7eaf19f4b994600400885d6087141581c10a649129d73222001d32e31a08ccd0007d6bf0eb80014211c228b9,
  0xb612833a2578eba01582a05f015988802da0001a8b960e058508742da669f3bf67da764209df3c01fc3a0007d4bc8f00007d4fad7a9df000c1c0b3e77ecfb9f4bed6ba2683a9a778c12825a30608fd02e82b020f1ce2857,
  0x563d88410a3af015592b42605d07736a56292c0035b5a28a0003df7dc10df69b144ad74d38447cefa4211b2020044efb04056f1cc885707475d660233c4001ef8590946d4df05f3be001ad9be37c000209ed4602b0f01b0,
  0x122269aebed7dcfa5258513ae0a811bc773c165183044681044d9d43581000801c3168a81f035000fb850844172c1c0b3e77d2fb5ae843102e5cb69a7732788f024b4960000b3e77d23a0f6a30026164252cc78e8a0118f4,
  0x2cf9c05bee7d2db83a0bc7da27474015142030289d7054f1cc512c0b2cf1822344d6070422e84605109693a286ad0608006563045e0006562f03a0007be2e5838e802a0585088172ed91b2b666ceda1b48350e8111f3bf6,
  0x46059fc39f74202df735d7ce75c4889a14efa42892c3da4b415bc980a9204292c000f1dd192d000f9df48410aef19e384a056c10960000160d45cb0702c28440b973a611028be73ae24453823182e78200c1000f7c5cb07,
  0x3341c0458b93b820c471cb08edb84e30702c205cbb993a84e9f73f64246081502367ce80eaba23d2e8ca180008e11022bef7eabec0801210c7558218f2740005080b7dc30496045088141e30c10002845cb07102e5cea39e,
  0x732059f3be90827b4c50844605b42698e000c1c0a0137dcfb4e581031c08de5405038628000ac34e104a20007be2e5838161421142219a116238381cb3b820ca19d37ec729091820f408d77a3e602c0d81143000f7c50844,
  0x20238e2835000f7c608352862e5838167ce29c488757ec639f73ed6ba284a208172ee65f4b6e0e82f04e8e80187b4098fe314211181d90b212826bc735c8a07b10867842935ab41ee69c003ee7dad7450944172c1c40b97,
  0xf7c5cb0702cf9c5389a7dcfb5ae815258694289d73580a8118103160501f227258001838167cefb9f4bed396040d93f40a275d1a02a0b2f1c60800172c1c0b0a106a304a1be77ec1d4488a76bafb8c71a7084789fa1d9,
  0x6ba28440b9773260ce98ac046144ff983000fb8508b908a111fabc6020140cd08b11c1c0e5850000fb8508b90824b0223f578c0402819a116238381cb258000508420822e5838167ce1d4488a71822104289b258788ec92c,
  0x48ebdc1501a210fe0eba2a2886383610a364349b70bc0e89a87b8e71eaad069000172031b21675463b87ba214b4930639521b4275522951a4348000b90183d4b38ed4988852d09c18e54d391670002e5838163da04df73ed,
  0x61e8f809b993a80cdd0362744711d1ba44ea7a5003a54980f80e91409ae985d2cf3d02bd3103a3220d400035172c1c6a01502c2840635d7dafb8960507ce7b43a89113429df48fe306628420851368c095b9d3a016421bc7,
  0x4e4884b80f10006a4691eb1f43ed2da7213c5b0b826a1e4001b20f21e2ab8690007be2e5838d402a0585088172e0301a8d2016fd9f384508811ca199a1162383817b396848ee1ca3040a8119761061e93d8055dec0581303,
  0x3a8e81d102a7460550004d748e958781374c11cf4b9903a7a0578d71a80d40611128635479100220754090053681a91a0ba0746441f2cf2280cdb11c42743c51216c2ca5ad1ea722f25f474ab51e2001b232221ca9c7d8f1,
  0x602c0981b0f47c04c6ab993a8e81d13a37487a5003a51ae07426ba63d02bc888f22fc440828f11a64394ca8913c1e8003df172fd9838167ce2842200b3342384587039660977a12046c058130308a770419ca0f48f840b97,
  0x282520a9a8915e001b23656ccd9d5614129053558a765125843a1525329846809f544354001782e8ac8578007be0d45cb071a80540b0a1102e5c0600b7ecf9c2284408e50ccd08b11c1c0e5a123b8728c102a04620c3d2ef,
  0x2623d8980f415edb85e33c1382743a26b1ee9c46f0da4c098cac96e17029052a652c235d8f3292822900014729ca646b8004be5846aa9c6542e0a7299170000ba98057ea20a08d5000215ae8843a0d91b2b666ce2bd560d5,
  0x282a6c8a0006dcdfd3bb142903c4003df0f414096183172c1c0b1ed7cefb9f48910ea628538844602149585978e0a85084313626923bf87da7804001a02a8a80998e5980857ba2566275c361af6ba510e839d06a350060e8,
  0x4b84fca091e536668000856ba210e816118e32910a5b1ea2ad302732b24798f3292823280013726a9ccc10001dc49d379780009713a1532ce00094936442d407b91e1e21d1379431b45380026f1bc45144a8820e50c0013f,
  0xe82704002144acc45c8a710a245f739d13a550aa8de2f096d2f96e13a0003a09d1382e4538856ba210e80917dce7406307194354cd1601dc49d3526f1ce2bd9e2634c05b8559594e62e08f0a54ca2740025a4b65b855abe,
  0x3a027c6f17813a4d92e2732a631d3a09d00027c3a080042895989821bc554aa0b901835c4e8f32c8c8d37b2a1782d9b22ac13a0004f9540e82e4060d710008512b3114e215ae8843a0274a9918652520a6a995443404e800,
  0x26639660215ee895989d70d86bdae9443a0e741a8d40184d89494e18e59c8f0f11381d04e8d7146274000c726e2f0b391d14a28ca9a5b4be2b4518006c89c856aad2ea600be29314a0003a080042895988b914e215ae884,
  0x3a04748f0f122827051a6c1ee9bca18da14a0006392726eca58f14829a54d912bd4e42ac518007be2903d05025860c5cb0702c7b5f3bee7d22443a98a14e21118085256165e382a14210c4d89a48efe1f69e01000680aa2a,
  0x6442ac4e0004d83dd379431b42b4003df0f414096183172c1c0b1ed7cefb9f48910ea628538844602149585978e0a8eb8a108626c4d24706a350060d713a291fc3ed3c02000d01545404cc72cc042bdd12b310d86bdae944,
  0x3062e5838163daf9df73e91221d4c50a71088c04292b0b2f1c150a108626c4d2477f0fb4f00800340551501331cb3010af744acc4eb8d43040d4060d713a1b0d7b5d288740789141382b46392717828cb3b6455857ca4272,
  0x3c02000d01545404cc72cc042bdd12b316ba510eb8351a80306b8a53042708c0a34d43dc73a6f1bc2ac8113f56cb0c7f835000a25441071560005c80c60e49c5e25a6c8d95560e76cc50558b67146001ef8a51481e82812c,
  0x3142104289b4604ac2c84378e91c153f83ae1b0d78a413a0d43a0be6dcdfd8a24c49c3fca39481ce5c95c0350002745207a0a04b0c18b960e058f6be77dcfa44887531429c4223010a4ac2cbc70542842189b13491dfc3ed,
  0x46f1d0205b13a0001a8b960e05850bee7def9df487a3da0519c82b78e164249d3138001f73ef082140f10590a2f1ceb82a0f4001f71d378c128280007be2e5838d402c2840607a7dafb8960507ce7b4c187512226853be9,
  0x27005835172c1c0a816142d384e9ed60011c3139511a8b442083812d1846800600d38058f8092170023623aab40ca1fe3f21ac1f3113b67bd9908d042c344680013802c1a8b960e0540b0a1026051ca8470d8118eb82a,
  0x80a2340009c0160d45cb0702a0585088d082109cabf1028155f3bf91281c92289613a28c41ae04180f8159db78e15c2a8007bef9dfc80b48a258e539560e051211c60ae014eb9cc07c22a058a30002144924235415ceb89d,
  0xaa284218b960e0582205902a8181502b7ce234eb89c80a1dc443e9120d51e509d0841b0f6b450260bc0221c1460684c2d562019c4e8007d6748518000aa284220b960e059f389c7f202c1ab9548a050209ed13a0004a085,
  0x172c1c0b0a17e0c10210470567b5e4014138001ef835172c1c0a8161422700585508810c2cbe740cfe41589d484bc4212ef3da82c098147ee1540005514210c5cb0702c1102c81540c0a815be71382344e8841125984e800,
  0x1422704ebe77f611c1582a72a8b4f88140ae7b04e00006a285f48977dc02dfc89d08a11d2289d00002c1a8b960e0585089d72a9140a0413da274003df0160d45cb0702c284211ed6ae82c11aef3aebc4d206c13a0002a835,
  0x4c63d079a724e03689525b16c000500de4e03dd36a6b2e22d800115226350741222489c8568007d46e4528007d6d6cf20a40002702a835142fc85cb0702cf9df8395110fa40a3ee3da02dfc84148a2740005506a2e583816,
  0x931268f7184001c2385170f15c33646caea5b33aa17ceadd60c0000d9c5f3ad17c001d73af17c001c8bd8170ea05c000722f61d38b8000cadb70c21802f45b0b6000e11c2bc1722f60383c5028c15c30d422a540a88b6,
  0x13e2a8000aa5202b92609e4d45a0b8b1f6423cc5bb201540007b96549ac804f0b74dec84b88ae000cadb20aa2d63dcb2a6e49ac815a8c517a27c5aa664e8ab0570aa000d912609e13e9a8b41716429a15917f1545bd560aa,
  0x20cc814f0ee162ec958807000424bb1774eca644f0ae000cac0d06c0100bc03ad51b43084f0aa2125d8bba99154001b23656ccd9c6d09e15441c832a953ca74770b1292ec95eab126a2a8003646cad99b38aa29e53148296,
  0x3836909b056b01082384622ac19040722a2241a981305e78da90070107904122268208da01f20d86e0db8580a27a8d301a096b55160773a4261881130ce2b45b1b96c8d9460366760d9dd88aa2603d87a0ae624ac84f107,
  0x1540004e05506a285f90b960e059f38907d2fb8430a4112fe44e8423da051fe1db0d8691e38886ae82d7780b3c01dc09a1c066d88e1bca1b201c37800708e1595bd8782e459db3a0e01bca83c51a80580ab866bed780eb59,
  0x847b40a3fc3b61b0d23c7212221ab9070ee04d0e0336c4d505189808c05588113416bbce180b3c02b1e534516c2b4a89151a8030ac0071543d85700700059476a5a15c001b23656ccd9d593121e62815a2902144085ba8a,
  0x6c8d95b30ad6ce294079a436a545e38d401841c848071503d87a2b200e001b23656ccd9c572b21e6ad085102510a286f0b749a9bd372a413e5c4541324bc2a00009c0aa0d450bf2172c1c0b3e7120fa5f7086148225fc89d,
  0x5643d0541581542a0000f615c2b800176202a245a8007be1bc4e05506a285f90b960e059f38907d2fb8430a4112fe44e8423da051fe07711004d0e0336c4d505189808c055881136ae82d779c3016780563ca3b61b1a28b6,
  0x2a0303b88810cfa4483547dc29005bf9112ff1ab9db7948710586c066bbcd20a568ad88e19e078e03c518ac2a26d44c3102262b45b3646cad99b3b686d21bc038b515c2a0832a31e63b8cfb6a6d6db0038006c8d95b3367,
  0xe07141a8007be2845cb0702c0541a855138fc84e8423da04c0a0076088c015884106f1d1a06c348fb8c1ae50380400886f31a8941919100e001ad9990de001ef89d1421084e05506afc85cb0702c7b40a01308c455f38d4,
  0x2e0d4059bc1382744e0000821090289d0000cdb109c1f01642c234138001ef8b960e6f0058170320cdb10071427a56504600a8000fb397ef0143810b07a71409055138001f599e0aa0005cb0702e06403bee6c6c219c810,
  0x1501042105746816456850028079f60a8000f61c89f015a001f38336c401c5cb073da04c543ee15a3e0eb85815000019007172c1daa3ee154fd9fc8266ae2b4003eb33a2a80033032e16c0e30415000019b621422e583819,
  0x1749b532b602ba2dc003d87828405b0007d6d6d710ae000fad978a8000f7c038a1172c1c4e0a808a110238ad0280600f01d59cf89f60ae44afb82805d660c105b03a138001f5ad316c001ec3913dc2b8000071422e583bc7,
  0x16698c6226d2ca9d4b5a692b4350bc97d56a32800364524ab0660d4000d91b2b666ceda1b48f01f8da958ab029e2ccbe9eb1660013916c2e09a86da5b1e098d368c4194000911242429c8638002604e4640c34e493863133,
  0x3781604e9e95948008a90b5de35809301320c0817b03466fb0f630f22619d9f1b56c8d95b30b746c31db38ca18c4cc59a6d2ca9d4b5a692b4350bc97d56a030003646cad99b38861060cdb10773a2d505188f7dc29065131,
  0xb82dc00007172c1daebfe30804c5980060e015f6aef01682d80b02606c2c3b3d141e728e608a138001ef88310801c508b9018c1c19b621381dc431d1150d51f704422410c5180b11e2b80e81c16c1c1fb1c57ce8d40b8d8]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x78e114220471aa7f056b620267f9f631107ccc90f071000fad640d50002e5839bc142205cbb9900e2dc652256a8e746a0d50e21d8e50710009002285b61c8d04a0d5000d6cf28d4000318ed8b719400013025154318001a4,
  0x46816c060000182cc3888a1422e58388172ee644e0d66c47f988b3208081cde08400e328633c743c1146500016602c508b960e205cbb9965a5103b3d16a8731078d6000030508b960e205cbb991381010388310801cde071,
  0x1422e5838ca0327a4210471ac35c003917828c46b00000e2845cb077cefa0228440261c4650007d6b48388001422e58388172e2104180c7321004e20716602cde0711162286b3623fcc45990ca6a8fcd873c77f22405ba3e,
  0x4c1c40000c1422e5838d77d2361e38196c6d3c781e96720100904208cfd83a89a38a0444d90c48e1306b8007d22845cb07032d8da79e9672108238467ec6e8088f000001c508b9088fd5f983f7ec1d44888502072c6c000,
  0x28802ce98100221102c1ad1e000050be91e03c42c85b0e2141fc87100001c508b96088c0210577e08d1fb0851662b80e0f1000fa4508910fa1c5f82300843c0000071422e58385909216c1f9d30e2214058b7026cb8edbec,
  0x1ac3e0220d700035c783ed016e8d77a0b744e80508b960e205cb9d40803c419b6216e030650d87ec3f08900072b000211a81f8000038b960e0500f3ec1e2000060071422e58388172e1c46501769e65c112073a810019b62,
  0x16030038a1172c1c0c817378274780d67ecfe5ca8b64441184307212c7348900f0986e886004226001f52f62240002284740a3c00000c1422e58388172e35dd18f07dabbc05a0b744e80ea040066d887891202ed8c4ebf7,
  0x6a8fb80591322a0500c0f17d0611802df7ecfe402041084218c924501e2589500c000fa8f092a00001c5091508811c5691500002c038a1172c1c40b9778ef9c968b77ec75e0039518c64dd10fc740d882003322a0006bbee,
  0x732cb4c307622435c000071422e456b95088fd9f3913000f7c0602e01601c508b960e205cb8141e2611f6399008d88161fe30cc45f43005becc9fb3f90821084321a3f8fc1058430b2bbcd70d7000f7c038a1172c1c060d7,
  0x7da2e583a0c0260a4cbb0811b014eb82f0228ac289b6100894f02d60be17c0004208e119f39ed7d20a59cc053ae2684709b0d891c8980001801c508b960e205cb82e1ae44c2104708cf9cf69d77ec04c360b668a2340201b,
  0x254001ec3c141c454003df1ae2cc0601b7dcfb5ae8071422e4898ad72a7cc220597ce1d44885f10820ce2b9d0201fcd79c30a21ed190d409e894da05f000f7c6b8b301806df70a122601c568447cee544d3e93e61642181a,
  0x6a000508b91aed75f70b30be329f3884106fcc9d07038a17c0005f1ae2cc0e8b960e0600a00c03406df73ed6ba285f48d8608830f688410610421050254bf8082fd3cc1443ea450be000038b90ea2444d1154541fc3d9c3,
  0x10a238542260e210c179b6456894401b565c1843385337c0d4003ee00e17c5cb0702e65c1134f020d8c0c80c1420d444083608831f78291ac1044e8505a81441a8007dcd742f8b960e05c038a15c6cc0430850821141a8d6,
  0xd75b102e066848c30171ae0001a80b0be2e58381902e6f05089d0180b803bf67f2e545b22210a258419db2241b0388007be17c5cb0702e06406007142d75f6bee166d8da79970340400882206afa46c3396081d44d1c5,
  0x3b8228e480538c89445807142e545b0422161f82f80000e2845cb07032051f3bec08a8341a80000e2845cb0701817c0c81706a02c171bc1e0274388d610820cc30d70360681e4051b00bc430aa5c6d50060006b6faccc0d8,
  0x3ae1101a8007be0d5fc80c17229c05807142f21ca8b605c10823072128770e333900abbc169c94162291124312c248891db0d817c0000b1422e5838350be1c5f38d602e6f04e83500001c5084408e2b4388007be030070b9,
  0x6a2cc0e8b960e0500cbee7da030038a11502b82207d3da718208735e6248003df06afb4060b90e41fce305f000f7c060071422e58388172e02c1abf90be0640a0f1308fb1ccb6207c7f988b3261682d779c65e21c85b8a8,
  0xe0d43ebee6c68b8508580b28d4f988e084358490007d6f843e80001801c5c8a70be1f45b05f000f7c2f807150284220357dcfa4060b914e2cdf6b5d60e0640a01d15c2483e8513da758208420208b5f81ac0921f4003df,
  0x6e4e09a4b73706c59a534b018001ef8b960e284060357dafb82f8070320500c3e7194fd4070113b8718cb07c44a774038007be17c1a80c00e2845cb070e2f9c0b87d1242b4213fd1ac770458070001c42fbe7172c1c0b80c,
  0x636574490007be4441d02a6a8064c8aef046c05f700b604c0d19a361e45f88810512443869a2447a24800289532278490006c8d95b30ff200d9c740eb5561c40033c67a2fd3185f000cac5d83500001db737f6e0e01c0b48,
  0x2f49ec5090e20843d498cc19aa3d3d09e4d69b0941341f4af45400000ed91b2b6652833069a871fed9d558eb142001ef8076c8d95b303a054d500c9915de08d80bee016c0981a3346c2493a9762f69ecd4a621d03e854b67,
  0x12438c720a8152a48508cc200a1c540006c8f9840b9773207445ae82f25f48710421e2a48810051a4594f946166a98b296b54aad4928a900001c740f96342cc000076c8d95b31fb5263a07c8cc6cec68548006c89d4bb17b,
  0x506a45431192ec5e8ad282172000038cc19a9f89f13f28041141a9c50e464bb17a2b4a085c8007be01d77823602fb805b0260620c22b0f0740a9aa3e60326443b23e102e5cea3a0744e8c0c2007328cd1b01208e110e105f,
  0xe23a0748eb4229c9438e4176001efaef046c05f700b604c0d19a360180d42fbe60e220c22b0f0740a9aa0193221d91f08172e751d03a27460610039903a22d7401208e110e10a81ba5785c8b900001c5ca7c27c4fca0104,
  0x14c298000075de08d80bee016c0981a3346c0301a85f7cc1c5b23656cc11445bdc7b67283b08347c205cbb9961e011aa1c4172571a38a9176da1b48ca1a43708ba861425f85c80000e9f13f0cc1a400082b6a1a432800007,
  0x388398718922b6559a3aa15665a8b7a544ce3ac490007be01d77823602fb805b026068cd1b00c06a17c4184561e0e8153547cc064c888b7b8f6ce507647c205cbb990087105c8e61c62a0ad95668ea855996a2de9a12a267,
  0x6068cd1b08b7b8f6ce50b96d0da4650d21b8a185097e14200045be67b8f6ce507638848c5db474ea5d8bda6b4f62e40000727c4fd418a8000f7c03aef046c05f700b604c0d19a360180d41d02a6a8064c888b7b8f6ce5076,
  0x46c0301a845116f99ee3db3941d841a3e102e5cea3a07440a9d1818400e640eae861e011aa1c40be1c45311f234248540d21ba284bc90f152d1d3a97b4f6a4d358cc2463218d09200001df30716c8d95b32ef046c0405b02,
  0x7dc0f9f301832801005b5410608c15047088115ee3db102e5c459c53940483b1c243ebbd80b026068cd1f2363a8e65d001d744ba1d184a0ba80101acf0d48d0060921422480032b17a284000075de08d80bee016c0981a33,
  0x3a074a5b17200003aef416c05f680b604c0d19a361a4298548c34b293c748a900001d2825d1d22a40014027e4f89412724cb105300006cf99ee019030e51edbe708811c3221205408c1f3fb106b85f71950e024849000,
  0x13c001ef8070e20e81580503264577a0b602fb405b026068cd1b00c06a34c5d8bd1f68f58db3f2ba2ec003645de82d80bed016c0981a3346c9c9318fd188ab45e8001d23ad390bb00001d8a8b91720005336a172da1b48a6,
  0x948ea020350ee014e230f3660acd08fa6848905c80000e5f4871a92f65f942a992b6298003df00ed91b2b660e20e81580503264577a0b602fb405b026068cd1b00c06a560af09e15238c5327c1983345c92817643887a8b,
  0x2e09a85e8005de82d80bed016c0981a3346c0301a8bb5662ec002ef416c05f680b604c0d19a362b6575492991985f8699fb176001ef8687b8f6d6db5a5bc8edf683b0168f041aef416c058130348a22ce523346c030d11a0,
  0x7da72977a0b60202d813034668d8061a2340b6d6f04a4748f041c0406a1dc029c43662981d02b0326440c2003421a8422ed176d1d3a9762f69ec5ea6c2b42ec000bd17a0005e97b2fca645e8006c8a814810f19834d5596c,
  0x7602d1e0835de82d80b02606914459ca4668d80604a4750101a8183282842f877388c3cd982b4001a8422ed13c1c5b203a032644730e314c2e45d90d47aab13a8fd17a3280036454eab8bd8bd000f7c3888b6b4f71eda3b,
  0x168f041aef416c058130348a22ce523346c0302523a8080d40c19414217c3b9c461e6cc15a000d42117689e0e20e80c9911722ec86a8747a568ae9762f4a085c8007bef71eda3b7da688d00053421741f2cf0d0b6dad2de,
  0xed9177a0b602fb405b026068cd1b2a72d45bc7d2114c4a109c14658234c000072965154d2915082c4690004ea5d8bd97a4f69a9358e82504d1580bb000f7c038ca7b8f6d1dbed344680029a10ba0f9678685b6d696f03b,
  0x948e91e0838080d41f0183282842f87100a6842eacf0d0c3cd982b4001a8422ed1524581da451167283b9c413c2a01d0193222e4ae0bb1a434c5c80000e34cbba8550c5746980000ed90699652d8a90bf28550c57469800,
  0x8080d41f0183282842f87100a6842eacf0d0c3cd982b4001a8422ed1524581da451167283b9c413c2a05c90e14c5705da992fc7ec598d1198a44530007be329ee3db476bbd05b017da02d813034668d80635a3446816dade,
  0x28ca945d80000ebbd05b017da02d813034668d93da934ae9546696a2de4bd608bb00001d77a0b602fb405b026068cd1b2875003305c8007be329ee3db476bbd05b017da02d813034668d80635a3446816dade0948e91e083,
  0x21e2ec5995c4ea5ed3da6b4d84a07d0fb5781a8000070e2d90bc90e1a25f888283166519531652d6a9563138166000039fb4f63a07d2571a2000541792fa438878bb1d03a55e12824c9c05d80000ed905d97e632a0c9c168,
  0x6cf700c818728f6df3a3b478b7802bed5de2104183b016688d9a0b602848d01a1056c081f04a0ba80181a33328b3c3523a46c1a17687780803122b0f3880d45088b07417ce51910e2278650a922c2a0530e41725e4be90e,
  0x3406dad32c7b2fbcf99f70da0d80039272c0c0000200400001b0140400000a0307ccb99e1b2c12a081ecbda0501bc0a0007be0d84935a0d4f0d96001040075ed3ed7c463015024424f9df408e108b681b0007be2496db5a,
  0x6b8e296d82040e62cea00a716bc0388006b4cb1ecbc35b60800d81a0520d83505c3eec2a03a2e11221d0cc040de001ef8017dad69963da0b8150361ae06e7cc2685c000d69963d95b60811a9f86ad01d170888081a8003c3,
  0x7b2f0d6dbe70e2088138247c465c1889503ec110c4070640c4003df0401bcf4b5a612005f6b2c7b4f656d88910e8d60206e80a6b8190533ea0c80035a658f656d8924288544789500022202092000f7c00bed6b4cb018398,
  0xdcf1829063000005f6b5a658f69ec830730f0d6d8200de0c5f7be33e6c1019063124f41fd8270dc81c291d478c6a02b031000e481bbc372ce61cd39c740e88fa3a30dc001ad32c7b2fbcf99f70da0c8003df0ded69963da,
  0xe20881206e80ec24f4388124184424053ea094370000e2f9c1135a658f69e1be30c60c5ecadb5c8c103509504a1b8000317860800d0637ce1c413863000f0c0d35a658f69f1bd95b6fbcf61f3608180318923e2f4013056,
  0x414d35a602c05a84c4a3060da198fbb35668ba4e405611e1e0dd9c95ce1480484e36200c003e7048088370315b66fc31b5a658f641040745ce20490846730151a88b04a171741f60c2184003e7062d69963da7b2f0d6dbe3,
  0x4409030ae43d87cd822350d4178490255d00084789942e00c003eb00400800391782f61adb2b420c142f060414d35a6008006ff8ce01b022041099a312824c011de004001c23c1722f61adb2b010018019bd420c142f386,
  0x31800a03a2e124d5a02a3507a170fb0670a61acd880200000c18b5a658f6800bed3181b96d9bf0c6f65ae38a040b90f61f36087dd1a86a1241301503d004e2c4c88e39c85c400020001b818adb37ef9c31b5a658f6400820,
  0x1ac27007a2e14a168018007be081ad2db004f71eda3b478b79f6aef07602cd11b3416c05009a060406c1684a6068e83b8884360080035a040f0d963da0c60081b0327c600800063062005f6b5a658f69ecadb0401b8df803,
  0x424274de00300022443a1c012001ef82d05606dff00b004f9840b97732f71ed9dc00c7183e1c96a8d8ccba1d068020003df3b8015779c94161f185806000ff8058027cc205cbb997b8f6c100d57bc111f39bc3f42756390c,
  0x160b801808664c44ff3621aa1102cbe745c6f0c309d1ac00c0002d05606dff02e016009f308172ee641000830c024b30854246f07809d47e0200002d05606dff02e016009f3020006d88ff311664020c30092cc21842a30,
  0x80f71edbfb00c6f103806000f7c013e67b8f6c100093b8f203c8090001d9993113fcd88013e6102e5dccbdc7b6080059ca0f2e54210471583584e009000009f33ee3a6d8c223e7010000013e6102e5c1001b05a0adccbfe,
  0x15a0480882331a6441d00900000c013e6102e5c103990800200580965a0100302c7ce11023b9515a7a4b13a342408dd03a200c000058027cc205cbb99080f71ed82002e6f07820713a2706b02c000024058027cc205cbb99,
  0x8c0c80000b004f981003102e6f07809d350358218844008d45b831000009f30207ce110239a8356e54569e90ae175741ef11608df40f00260c4003df00c00df1a25038009f308172e081f6bee010d8cea3e740e11023bf5,
  0xf7c013e67b8f6c1000300c0cc0f81c7c6d89128090160c5fd9dc79005cde08b1e02746b003000009f308172e080058313a80c8de3e708811c569e90462dc240f83de0d02e831000face0834000008103a0744e8cf4a00,
  0x102e5c058060360b415b997a2e35c7b906166f1f38450887f00300001600c013e6040019f3bfb08811dca8ad0e0fa0098f0046848448852cc0180000b006009f302002e6f07809d1ac8803800e46ae54160b708c07d00006,
  0x68b9ff89280a0b0003ed6ba74c041ad0a20240035d7dc51004000006008100477de7cc03000004f9840b9704000c033ed7dc021b1b993a8f9c0d81c7c611023bf572a2b40907042c635f40130060000180245ee25f320f,
  0x7ccf71ed88172e081aebed7dc019f381602ed3ccb810022088049d440ee784eb2e1acb2c1482c80e7c5820581240fc0707d0fc714030007dc019f38027ccd3c08810012205cb9d402e058cb82273c0804ebed59681c14b5d,
  0x351a80616e8b9f38027cc6f0100170162746b08302c00dee3db69eb8c4333980a1c04582e3967a40910b01c001efbe7004f98031bc04005c0589d1ac05801bdc7b6238423956722d80680d000d6df580d01a00001802,
  0x2e02c4e8d60e042c0200e6a8f71ed95c68e0d0003eb5b20c80013c27a4edb382c06200091124242b14160007be034030027cef98de02002e02c4e90b0081180735446a2dc6b0037b8f6d9cc050e00b8e2a000240f4c8022,
  0x6a2842fb646cad98418460ee28c4c2440ce6d5013ec3940c93a9762f65e93d83407a36cac0e52bca40660cd51ea60818340000d9358ea07a00003a572d45bd5ab6706c0001100d46a0185ba2e10cf9c013e602c0805b1bc,
  0x64e40c1900000e4849831a09c0000382c3f64c49825807a001ef82201a8d4030b745c219f38027cc058100b637805c0589d1ac1c1ee3db216010e281201cd502a88b15c0bc01a030d8d388e11b596bbd80b026068cd1b00c,
  0x1ac1c1ee3db216010e281201cd502a88b15c0bd65aef602c0981a3346c0301a8a10bed91b2b661061183b8a31309103634e06200d01a027d87281911b2380d05c9792fa528a403d2fc53c272a62ca5ad632b51de488752bd,
  0x172568ae83d0a4c69560ec0b4ab46784e00001cb79334a8ca0750c34c0168000c8186980290006c8594b52a707a001b21792fa528a432454c488b296b56a0d00002201a8d4030b745c219f38027cc058100b637805c0589d,
  0x2909ed5002c2bc0d8ad15d5040b00000710c011aa0771462e4ad15d0b45d8bd2820b40000385f6c8218023540ee28c1e9eb0a45bc98a543f63b0a3aad0b433c2d00000e17db23656cc0c4430046a81dc51be62f653c27034,
  0x9c00003b642ac560ad2866365f8bb96a2629ed5226a2d80d8001792fa528a42a02f65f81a13106c558ac29906800003b644fea098b8cd2ba595542521880d8000070bed91b2b66062218023540ee28df304e0b45e4be94a,
  0x46c19c061b506a2842fb646cad98188320584806383406c138bb03d0a49446205a2de4c499a544e456cae96c524aa06680c000d90f5aac29e168000074fec5c661652d4138270006c81395613909c0005eb6e17ecf45d264,
  0x72a7a44582e1ae0f0c33ca05e0685500c000f7c0380e6a80351a80616e8b9f38027cc6f0100170162746b08302c00dee3db08c42c3600469c0883b88616c28c3808b130714e50ae02415417acb40480d77b01604c0d19a44,
  0x7d004c7820b046bbd09162132010b307e10a739789c60928bdc5b890040000600208e110100ad7cc058019f30c4e54033dc7b619045a124640a85b9e901a0000300b004f98103e702c05cde09d1ac0351a8b745c039aa00c,
  0x4007010000018019ee3db4381dde882041e080003df3b8080003d97dcd696dade07604800002128038000027f2034000021200300000212e018000027d200c003df040009f33dc7b600c0300b01811023b953e62b40b00d,
  0x3c00104487630c2b1e50a3034128178985aa92433822000f7d7883400010820a450640019cc050287b5060421088b4160007cc0540b3ee0f400d043390280880002b006f6583bee01c0305200d00c05009b5779008c44bca,
  0xa4001c8bd809ced027000722f61d984e000ee9dc83d00001dbf03c00001ddd83b0003b87b8f3214418812b906c001f301502c10c2205940c0a8eb8510440341600e00c00c060a46a80c904014026d5dcaa0b0d8bbda2834,
  0x5741486705a0b8dedbd0350be18c708d94b60f0001091fe180310de0c6000038620c40007f8610c4000849074fe184000075021800005e5565bc9a8b455817c002bb57a5e82f0006f8df42e00065632c2d00009cdb9dabb7,
  0x6d85bc991356d6af0672ac29eaac923686d2168000037dc070d98477b2c1cde0423da0d8770f71e608ceb8b702a1190301a6a8084362d50ceb5c0580d416bbc1a00e0182903b0336c428cf02b91fcabc1d83c2484887403d,
  0x1a82d7783401c03052076066d88519b00b4aedb733c67a3f82e0a106a98c2f0de0be1806c85a000428840fe0c01800000762a17c000076e61780036f6e2170003646cad98360037dc109a7031416bbc0680b3c041db685e,
  0x4675c1e05a6da3a09836c6d617db23656cc0c5b436906200083b6e678cf4508354c637c6f0a053aa789e0b156217c0003c20e3b801bee0386cc23bd960e6f0211ed1ee3cc119d716e05423206034d501086c5aa19d6b80b,
  0x1be27d9225b2924f06c85a0be00003a820b4000838037b2c1c740f6260301b733c67a2841aa631be3785029d53c338a493c162ad55c16f07800001bee0386cc23bd960e058211ed06c3b879a0b5de02c19b6215864c231b0,
  0xc4773b2416bbc01bee0160cdb101c366108563b1760508118477b2c1c0b1d716e054232062027b41b0f3034d501786c5aa19d6b80d068038060a40ec28ce199336041c1e05f6c830155924078001b733c67a2841aa63,
  0x6a98c6f8de53a0c4000237dc070d98477b2c1c0b1d716e02c06a0b5de0d03b0336c470c0a84640c069aa0423da0bc362d53c06c03236e678cf42f8a106a98c318df1b296c2f8006c8300922ab54818cb40e12ac56135064,
  0x1420d531a701bc0f00023b366fb41b00004600df701c36611decb0702c75c5b80b01a82d7783401c03052076066d88e181508c818210ac3607b4798f71dc0d818901284ec9d8bb007817c740f6180ac9b733c67a3fc9e0a1,
  0x16ed14f02060680f07b3646ca191b33670cc3886f06a0da3848390616aad01e00000ec583680000e3a07b0f44a21a8000640cc17c85106204384ab2895644243300000ec60330001b23682f86400001d2985f000db99e33d,
  0xda8ece598a1064e8f6842082304380000041d4378000042443700000429c36800004fd8330007b8f6c0e03602c0cdb101d08e0f001913608f1e0383c000f71ed81c06c11c118163ae1b02101541082d778f41d0fb80580d,
  0x6ba74cd604402075cc58230fa001f6b9908002103b9f7421f0000787da8ed8388172e63d99b9908674c3c8007b4f6cc7bdc7861e000002134245fb0777b41dc0035b3ce1dc0000211a1c40008e7dc00df686e0def700b3db,
  0x3a6f99fb3dc7b6158000021341d43bbee7d20e4f482b0547cdf79d702cf0d0c01a072000013df7dcfa5f6b5d80e7cd1802b0720e02b3a30f0c1d1d88172e1e51287c0381f4ea2163aefd40801131a6441d039000f7df73ed,
  0x1d2b08800001d2c08700001d28086000564aa07d0fc00003a510fa000850fe210ad03c8007be6bc3b8007be6b82b000004f7c488750721ec4d9db05408cf48560f0fd8e5bed02062c1c800004245190753e6bb02ca39,
  0x46f71ed81c06c3a00b0336c40741e3953e6198368700f4fb8490713a04ad8003980efbe0287b0a24c0989e90ac0203ba431ec894088645ac1e43f08610e221bb11c1c422c5788d6dcdbdb883c00001dba08d00001dba88b,
  0x280fdef30832e10c0d0100220bc04890456894400930ceb50ef8513c00bc003df36a24c003df36c2400000213423c003645522340036e678cf42e0a106a2353808b11e22c000da1bcdd931b796eede047800416bbc7a021,
  0x687804498679418c709561b22501f8001ea3b52d094000009fb8800000a409b647b8f6c1b08f0cc1b5aebee1241c58240511c0bc8483f546aa8b483f000fb9f7bed7b8f6d1d8160f475c9594707e001f73ef6bb01df6829,
  0x341b16ab4e1c2558ad0d915618c6f12023a308468352fa9b8638c512a0d400007636254000074fa234000074fc18c0008d6c8f71ed83602804c1483f72ace42104701c00c060b67dc0588480b01a200521d754682c5baef,
  0x69c51da29091fe0fc8510206a1886f8de11a9345086113e2002d0c92faa9c1a8004de998b40800001d0500800c2184000070c2184000e71ee3d42f88d00082d778037dc02c068b7068038060a40ec0cdb1354146108f0021,
  0x7e17c850f554c17c000790c804db236506a0fdb3106204d9c2d0df1bca242f8e00be00003a7c0b4001b220b5de00df700b01a2dc1a00e0182903b0336c4d50518987b8f6c1b0460842b00eaec00c9241081a0d8b5433ad7,
  0x4475da706c040001f301502c10c2202260803803003018d51f700b01a2901920802804dabb9541608d779d73607802c00440c0d04487630cf28518986200c41e05f07639c1e8526c80d41faa62140880001300622db2035,
  0x1a0381935a5d46882e82000c001ef9a104000001bd960efb80680b00c039caa45028066041ed5b61a4340a559e03c0f18501c00001bd960e038090470402d80a0193da0380000302411decb077dc034030163dad5c10023,
  0x12c0800035a6b8e296d84d0d6195c5a38024080e79ce118048000020fe080003eb5dc0480035a016034009a206e8e9ee04a7b6030060005b6d68033ee7b2048d12de7e00302500e000f7cd000c0000180180c6a8fb9ec80b,
  0xf65ed3db7ca00dee3047ccb99e18017deb6c063ed80e23c092181200780d00a78e03813801000f7cc580e000019ad2db01c031f6a3b7b4f6dee3c37cace58201e7df01c092181200801880a3b4030000021040c400002,
  0x280640c20c02402c0699407d014420340442dce01d7024001ef9c604400003339028031f308172ee65ae9d330808809000018f98030337c8d899c814032060eaa0c32cfb808bef80e7b42104145abf84180e0000058380a,
  0x300c4cb1c701efbc513c70820ac169fc0300000680b65c031f31bc01c04840b97732f71ed8060b216c5b9d73fa11df783a05afc5aa02706203ce382700000839031000f7cc882700008c133ec044000063e67b8f6c03339,
  0x8410516850106bf80801101277c0c0006c6f1c16bfa024000063e601c0480c35d7dcfbe03b6378e0b5fd00e00003005818028e54210463600600000d016cb8063e63780380908172ee65ee3db00c0881385608c10dcabf1,
  0x1c0000107304e0000680b65c031f31bc102e5c030223ae2dc0903478e06c16b9959261807827044001f51d804e000063e63780199c81404475c160b7044000118c604600112804018f98033ee7df01c09339028065061ed,
  0xaed75f709246101c1b0006081c42512e06a001e1b997b8f6d1d88172e0d00003608c10dca9f30cc134e9818000031f33dc7b60180700444a0600580d65c6f01182208a11df7b9548a05010027394730e688a01eb80c281e,
  0x14d3d1dbf578e00d8200e02804c1481861075c2b0350a2060003dc7b6199f6a3b102e5c36bee6ba248370153a67501a2160e00d40e2e87941284d83706a0004786e6088c00e0424540d80f0370000081c82b0f07a5fb0a7,
  0x740000080a476205cbb4f7ea061f2012732100e980873ce7c2c03a74275dd1829482060003916860e80000a0028edfab4f006c10074070dc1b40c1ed4181082088e1066c8280d40741443d84a4800600035b5f20e800001,
  0xf7cda03a0000040503b0068ec40b970300400883a608f91b1b99080624c400873c0940c00000200d1da2507602c3314401cfc0cd83b000004052250068ec0c0100220e9823e46c6614c48134520ec003ef80e0244804d,
  0x2cf1c968580b21f11a0701360dc1d0000020280706e7de00d1d88172ed3c1f1d4094ba01083403a08400001014d3de3a3b2261dc1d39e0a6084eb8550540840000178e1b91d9d3010144eb8293da8302108e0748c82783e,
  0x26c21c158007b8f6c7401502c1b83306d6bafb5f70924760d4220430740a87b02b3aec12028512601e89888e0105b5041e006812809ae85983d01e07e1dc21c431180540001abdc7b6199f6a3b088205cb86d7dcd7449015,
  0x53c0fc001785760f80000a09805028867026814a91181b41804682b0c40f015800078d915303c0002843a0bc6789c5610ee27eaec1e0000141d06f95413e60815b6454c3fca394806a0ac0000750e0d4000741781713985e,
  0x4fe13c001081fc4284a0430bc39d2d0ee09e171b22a3086001b737f62413c0000762e10c0000a0c02341e03c000028260140a219c09a051be378aa09f2f06084325c0bc39c9b05c4b4d907006007ea9ca403f0000f88113f,
  0x3a8e29e98b00a4859c63d47aae38123d6720f5dfc01a614068003ee0dc1c183bda1a814841853000f7cc08520004505591b10c21c9484f000c888e1146384a493a6c086000050fe21010c2791b2385d01a8632820d400007,
  0xf4e74971af3c05b408a0536a14874131260154aa0de4a09587702400001c7a0e80d49487015723c2ad45a8c1641540031d2c249d933251a01480035b5e80c00035b5f40900007b06823c3706f7ccf0983830730d71e93da,
  0x907413010c220770240005e18e8240000083dbee7d2268488245d012c253040700d91501e004000013df00e1edf73e97dad744d0910ea0740e304418bb203bef09a0901824a7b4894263074766281c9e902c04c42854,
  0x2303683008d07c3a0989300d421caa0020001edf68340a6069ee3db476055f700306efbc0b08172e7510b1d709a23c3704a494151ae96d0d8ba00ec0778e1e98002840a140f006f314008af8241bc388558fe0c6168ba002,
  0x25c26c2688f4941881e0e206a10c738f50fa58c2791c004a649f8020001edf68340a6069ee3db476055f700306efbc0b08172e7510b1d709a23c3704a494151ae96d0d8ba00ec0778e1e98002840a140f006f3141b401152,
  0x706074000b87520680004e76c054000010140a84d84d11e1b82524a0980503688525c1443381340aba03a02b07e008708e0128054738f70f22acb990227ead14c8ff0040013525a24e054000010141d01504a0dcba036885,
  0xa27a5029e005e0a80136e6fedc1c038102ad940d372704ee1b33aa0bc0741ebab048eb0140be77cec1dfbb100e5488c0da0c0235531470c45213c9540040000382b00e001e03b262a0ac0000777a0a00000777809000007,
  0x9602423807000029b18120907b50481304c634048000020283786e0da7141d08522a01c000010140601d803476fbc074070de1b84786d0240840801138a0244988e1362141a04d09419d0624a25c741741be02804c261df,
  0x1060240000101400d8201b038d8c3706d074454cb8850268d0f68570120000080a00400d8236347601ce98080881451a1d7358105181ed11c2100a02979001c0000a00200d8223b102e5c1a1d403806c0fa0700efc021046,
  0x400000a3b0060ec0100b01a1999700e7e008c238220040000080a07600d1d88172e0098236300e041fa812012e64201d3010161cf1d742c09408802000facc3811000029fa803608d8c0d8097e0109181ed02804de42e5,
  0xe4b50001903ece4038000020283300c00c0b80db390580640380001cfb40680b00a031f33dc7b6018228477dee5522814032080139ca3987344500f5c06140f0030000051d8026a8fb80580d0cccb80300e7e008c23822,
  0x7a2051ab89d41e080861cd01e0240000a0180199c8140327b4eb82c0ae02400001014009f6866006030032ef416034044070240b1e382e0100000cb6344602000001014fb43300c102e5c032ef41602cea04d092e65d03a2,
  0x8003c10027118730018000187b42104172b02c0f00f000028008027da19801807010030032ef4160340581902c05c5b22213a0c41010c39a03c04000014004013ed0cc00c0380801801977a0b01a02c170090366fc16b2d,
  0x6ae83c0408c00a001ef9c901000005001006009f686601a02c0324660803040b975de82cea399096e800d81c7447a1d1807000028008027da1980608172ebbd0580d01601401807012021e392d16e165d10fc350e800a032,
  0xc03001a4608411d1800500e2dd1a220028064f680200000402807006009f686601a02c0324601810918046608bbd05bd04002700f80700002800807006009f686601a02c03246018109183045de82c0281b37ecb5e889c,
  0x219800800006bbc0180000682c0180000e00c02809014c2c018000100340500001002c04800004d74040000068dc0180000ecc803800006c4403800006014ff00300000c19805000009b1003000004050027da02c06866,
  0xc004048030046c00080000401001000002014230010000040284200c000012db00a00002801014024032460020000080600c0000180101c01400008]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2.refute 11 11 2047 63 1108 91 0x100000000000000000000000000014d3da40000000000000000000000000000000000000000000002a4b250000000000000000000000000000000000000000000000000000000000000000000000000000052952da414ac4a49065df7de5000000000000000000000000000000000000000000000077de400000000000000325000000d90000659770001965940000036a000000da80000036a000000da80006db6a000000da80000192a0f8f603d80620a6ef0b0410000025927ff006359c23cc7f00046109c138c04000aa311c43c5000072168137b7ffffebffddfdffff1af7ffeff6dfd1485620ed4ae17fbf54bce7c3ee0ff610a87fdbe48fff1fff7f777ff000ffff6f7f7e8000ffff6fbf080000c14800a73802000234880a7f942000214000a7b84308020f56908207cb8022f56908417df0022606900002cf802004690861f69802014610861fff802200600861eff80150c000018000081d0c0000180006c01000000000006d003f80110400008410800c18800000180000008637f7ffffffdffe00ffff7ffffffe00effffffffffe00e41218000081ff _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2.cert (by decide +kernel) a hF hC
