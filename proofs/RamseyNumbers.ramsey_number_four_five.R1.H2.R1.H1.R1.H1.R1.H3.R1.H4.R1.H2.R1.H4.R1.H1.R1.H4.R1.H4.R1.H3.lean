import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1

/-! Step H3: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3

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
  0x7bcfb48c91900066def002004001f880f7ea00000803024675fa000336f7801803000041f7001022048cd99b000fc5f6012024001f8bec022044003f17d8040080007def7800801000fb5ef3de000fbc02004000fbc033f3,
  0x12fe4003ef336048088017dcfb00130700c028cf81a6101a8410887ee72831bf8000fc40900300267407b037ecfdc003de7defb1f8919756fd9c114720e4213d3f6000fc5f63ef7bc4b4770ef4b6fd800119756eac003ef,
  0x6101a8410883e6c0ce03f70b41c838863394025fdbfc0500a4efbf8000041f8012022005f700239c72c1a2fa08c145913fc000fb9fd03a0461182221235e0e5fd800004c898f0397f4001f6012002045f701a03867ccc9a0,
  0xfb1f7bde7e24b47712e470ffc000030040e5d1b2204c1c9903fe000041f8003004fec140467f872c39320066085083a37fa000090017dc044082fa3aa77c1abfb000fc409001006008088106f4c1cce80f7f06780f3f9,
  0x7ee071d10630b0ff513b7b5f42181182206ae8d083fd000fc5f63de80008dd1ba574f004968ef4ced109f023000cedd44010000099121c073000003ab232fc5f63de050119ff2284380cd138727fee08a3908510a28a9a27,
  0x2825092c402000fc401812002c1cce80f3eafdc303f7000fc408012002045f700f0d6195c000933405d979fa07a0f838afa5e6c901a400000f7801bef020fc409011002fb80299e33a079d0b7a60e03c350821107cd819f5,
  0xe27e9fb8007e266c01bef024004080117dcfc1f63f87fac200d19f00a6780e1c233a07805b7a60e03e001f36067d5fb8700de168048600d8bf0f582808cca81bb250700edffc024984fca02577ee001f7a384983c926000,
  0x7fa7098401a33efddfd82807a7340b99a01300e003800c622cf5b08000fc0228483a300c0019b006fb0090017defc1f7011020fe1feb0800a6780e01a3846740f00b6f4fdc148450907440b9cf07adecf307710a0e592889,
  0x153010000027f00d0299a5800000090117dc0057d1aa07afe0003f100604800810022009bd04607ac218399d01e1a8441f36061c4039f862e1e1fb8007e2fbccd8037d804800810022fb9f837a60e67407bf800a02ccf01e,
  0xc6e019b8060a26a403b0334a194188344126c813405000fc401812002045f719b020de82303d610c1cce80f014020cf3033341a8358590ca02dc0222412fe44382666e7f9ff8510e41b20040420a3f927c0000095d2c255,
  0x33a03e0001e33c018051a833e01c0d3033347f0358590ca1c990a090d8099ffc050e30107f40000093927a50155014003f7801016000007e2fb0090117dc041f83ef00400c0099f034de82303d610c1cce80f3f8168389f2,
  0x24fb008003336fc000802610de98399d01e0f4233f7800114244033980681a8333f874dff9b20b41c838851014020f937e354c89818630d8196024051fcfdc003f1006fbccd812002fb008bee020009fbb7a08c0f584307,
  0x1f0202984d0688a0e61cb0d80fa03b1600c0dcd4c0900000c090017de6759bb3503d01ccf0068100000104807c11cd4407000fc024035399018003f1006048008117dcbe98399d01ec0d7986a0d60d41a022427000003f1,
  0x61001d83c09104221fec0a394019fb8000042183c1be814001f63f1006048088017dc041f83f75f4de8ce80f80cdec2e400610020cf81a00e1dd839fc0e27ca04860812001f88037d8048088017dc041f83ef00467c0d19d,
  0x60e674078590bac0dfb40b000fc4018117dcfb1f8012002fdcce817610c1c078690c6c0dfb32700e0204419f034cb01a0305eb024003f100604800bf060e67407bf70d218c459eb7ee00009001022fb8013ef7eedec2e400,
  0x486d2070007e200df799b02404400bee7d8041f82fa33a03cea83006a77c0f19e00a018051b333e0a80d1ce81a001f8803022fb9f63f00240058430733a03d81bf664e01c0408833e06996034060bd6060007e200c09001,
  0x5f410029c0f016c958e84a820001f70020066bcda03704884a078007e004009011002fb9f799b00400e04bf733a05c0eb086f4c1e05c0c0d4195949fa07a0fa068720e2bea0021a0a613403b0500c6f83621806ec950900b,
  0x1fd04400003020fbc01012022005f73ec336195fb99d03b0240b9fa0e21c98386a81c1802c3086f4c15bc80607a0fa069be5f50003600833e06a083374221141382463affc05c0480ac189e09f4a2c1800012022005f719b,
  0x7ee6740b81d610de8350653f41c838b0600e03a0003d08ccbce6845091046093060010481e0244250480000100400ccdbff3646d0050397f4c943640480a3fa0900000466c1a9a309a0e508a2334a0983600a7fec7602405,
  0x44e000083f102400c008117de008cdbee33a03d81b0800ede9978083e61c43930707a0fa06b7b0eec14031be1101b20833708a0d4d8a1e0160e4d7c11000045f7012002be97a83d65e00001812002041f840e60e1802c409,
  0x6ec810c9cf0c61800d2263fc1b183000024004083f0022fbc01003336f79f73f1610de98399d01efdc0e8178130382c06060c7cd819f50e41c4038083ec07208b7939a1ddbdb0d08c018d48500726d005ba138ce8836227,
  0x7d8041bd32f39a11913b0760c7003008281703035bf7352018051a880e67c2281a3fd02440b0600000801a1a430134da06d04884a048000a21410cbf700004800bef006009f83ec020735bd04644ec1c02bfd35214428039,
  0x60c05e049a90a214190087110fdc3186038002ccd37e010120cfc08034c18003ef006fc00280638101c30081657024003f100604800bef004de82319d01ecbd8301e03a67a03006350c18003f0006fbccd80202404400bee,
  0x3da0680e19f33c0298300000400dd59197def79f881202003d903ff368e0826907290789413f93fc1b10ba7f2d9044000020060ec1c1b481c001f801702c7ca040007e20080199b02404400bee7d8de823227610c1cce80f,
  0xdf03e09000024005f780344ec21bd30733a0780e99e00b024e00070c100205c09000fc4018107e0fb008bee024004cda27610de98399d01e1198300701cc0ccc9c00d41ac2c860102fde041cd81c8699581d8220910906f,
  0x7fa67c0d1fe8280e8221b1826000018023520f01c83764089836414000048088017dcfb1f80107de00c011cd60cbe913b0860f02e064000d41ac0380833e069961fe0a6136090053521281e31c6401b20980000670207081,
  0x3fd05183000024005f6003336045f70107e0c21bd3078170000380833e06a0a9c0016ff57d9ed08f0520b0007e0204411f282a001f80037de66c09011002fb0083ee39ac1913b086f4c1e098630b0182001c000e0200280b,
  0x60cde81eafa81a0f913b0860e7003008110502d0d40008014c0441233e7b40d412000fc5f7803336048008117dcfb008227610de98399d01ec197d4097f704c0bc065f801a0b0630b0182001c000e02005bfd33ebec0d047,
  0x7fee08839485049fcb6227000fc4018117dc66df7bf00240041eafa07c67407c065f67317e00b060018e999e7f304c0005781702c000810dec96000007e200c0900160e67407b0380016581800006048088017dc041f83ec,
  0xa02d818083620d81ba270c4c899288744e0000199b020fb009011002fb9f83ab232fbdef3f160cde81eb03610020cf81a824ff4fe03e0166c60683700ac1e0037b8161141b4098266740ba27818cb0358404208a01206c,
  0x610020cf99d01e8403588b3e6fd8faa121101b03921138a0c002ba133ce89d2ba78024b47712e1de97d2093b4be00031860421024000117dc04800afa5ec0a18300002400408bef336fb8013086f4c1d8303d07d035bdc12,
  0x540f92f9b135e02d2f8007d8048088017dc04113b7a0510341f303610020cf81a6f702d8302060e0dd2f881104848fe06f4be00008bee02000c090017d8fbdf8bde44ede81440d06e0d81f37b816c1815020052c1e04b03,
  0x7f611c000037d8fbccdbde024005f7010022fc40125f44ede814303610020cf81a00edee05b060540801499d01e6bc0280b742ff4cf1b13f807823bfb3d2e89d2ba68288383b86c62e11c003ee33689dbd028606c2004306,
  0x22fb807a5f6161602cb047ec9800005e0b889d2f8007e2f79f7bec232ead13b8228e41ca428144e001f63ef7bcfc4968ee25c981138007e200df7812002008ce80f6f4c2113828052c0c03a5f08e110d400633c6a40f037,
  0x8e67407b7b5f41f03985e62e859110200541ec3f3cb6066780f3fb3d20dc0e32210c214f6c080de7b8e4bc901cf29bf9c70681ad0e307000fbdf700500c6cd818004c0980003ee002044092600f817585a60000fc409001,
  0x616c302e860104f2437c00076ffe014044984fde5000024005f73f0022041859ea3fa1ade4800004fc0090017dc044083220c21bd0b1ea0e6c2cfe86b6f40003e0730bc859840007dc048088107e0009ef3f100600422844,
  0x7dcfc00580f0fa1e83e30b618174443fd0760919240b4200d035b277fa0002f8580c0842058007fef2d2614128495d2aa4512828520b3b044ff4003ec27e95d2a8a8796001f899b02400408bee7d802c0f00f6f41f43d07c,
  0x7dc1f43d07c38d030003f1336041f6012022005f73f001607807bfd3967341a01739c6680d19f012e002f87b0fc7c1fe80033600809011002fb805837352039e53fd45017c3f2160e6c2c359b97ecff4003f133604800811,
  0xa0908882c1adc0334012070d2b7f063058003ee7e0044dcb273ee0241881c605058003ee4501acdcbf682400009011002fb9f6002020fc0cf81a818c8a092280c220c379ed106001f740c0c82003f21638c1ce09000,
  0xde1740ba1239b03a0b8000fc20443a2882c0000900108a111feb7d6681f840887450cd0003f1336048008117dc041f800208a111feb7d0160798400f61805ce6b2f06e03841bca82c17d143806682200481c34adfc18b34,
  0xd67e193b0402e0c5fb1cd1100e10d418000fc40900100600808bee03c0a02230861611407b3436a6d1fc85004d02e0b41763d0603d06b388c1004b340000098f2100bb06000012022005f73f1020fc18400f792c2dbd415,
  0x1f05c04c193967341881739c7c00d4190000081b83834a86818c19000fc409011002fb0cdbee7e0c21858880f41f40799f81806805b2c3e47102883102f05d93b2904c19608c17000fc409001022fb8083f061603c2f87e,
  0x7bc008019fd40e0720d0377fcc89d1072742725ff000020fc0e59ce06306800012002044013ee336c220c01e700c2c3d0888321810381c66e144189a5013030e200b832001f8812022005f70107e0fb18430b1101e83ec18,
  0x22005f63ee7e011cce84408ac1c14308616cd0028060146d4cfc18034e00e401d0c0204411f260e001f880302400408bee60e0a022047610c2c2299d01e6780f334831065113fe6f4180413f70cac11fb33400004008bf1,
  0x2200983af608e6740782a0981358437b6170619a19e03cde903bfe0390657b832096bc8d48077fc00030081104869bd0007de66c09011002fb9f63f06160140300a61a720cf81d0c02044101a3e4cd0000037de66c01012,
  0x2e736070057fa67a0c00002400408bee61617c3f06b434c10443f6832000090030026759a418830001f880302400408002022fb8cf19d03cc2d83af601e81c0e1de5ee0dcd48075e4c101a86a66f060003f1006fb809001,
  0x838c790e3a10b2e8a0eb346441c99002674b005d3c18000fc5f63ef7bc4b4770ef465074003ee3361ea061c4017070003f00be1ad93c1b000fc401bee022041f83ef02400423b08616ff983af633a03e0c07e0d7064fc056,
  0x7dd06023b08616208408606f6ff98399d01ebc8eb1d4836c9e0ec0806ecd1c13293ae51c839480ca07940b0d82e0260b800024005f7011020f79f880300411d8430b6f6ff98399d01f060288315e4758eb81e836c34fe809,
  0x48088017dc00985b220df04a0b80033600a0931e017048003f1006fc1f60117dc66c090017fcc1d7b04733a03d8430b8301804141706a0c59601a33e028cf01e7fafe5fe80000604800810756465f83ec7def79f8811,
  0x82e00009001022fb98580701cc120706a0b28460c000006045f719b7bc04800bf161611e05c1633a03c0539a33ce6c0f3c982e2220c417000fc4090017e004008bee006c2c0787a0ba7c109a1102e1acee304076020d6c18,
  0x7d8009feb075ec081ce3fe82e11c3987c05a8883f07b62e178ce80f3d47ac0e8173b87b81b81a446bdc3780e63d060003f1006048088017dcfb0080027debd81002d08e67407b7b6160b20b41733e068ef2f78306a0d4806,
  0x22fb8018017bcfc1f8b0b0f81cc2f3f644488c3487b0fc218e3c087347b9cdc18000048018017bcfc5f83fd60ebd81039c05aff82399d82e1f03985e4441ec3f4180d61a4e3b9a7367b8f801782e001f8803024004083f0,
  0x5a081ce417062129791d63a875de601c03d0620b40b83c7a9fb05d83e024daba179ae89e7ba57a0e9e0092d1de905a213e688000cd87c8190700586f81c87a0f800020fc43586a0b27f90806f7a0849e7c0e79b07800012,
  0x4a00008bee0240057d2f608cc1c003f1006fb00900102066c08bee08e67407b075ecd1029036092750ef03503467c0519e03cfe4ee00b02e669bf0090fce0024800006048008107e0009f8bec7bcc1d7b04733a03dff3fd,
  0xfc1d03ea097fc97d85b040b297c00003022fb9f63ef0240040101008e1f43a07e092675fe99f034bdc03b1862c018cf1be03c1b43f9fe7fc0000199b024004ce80a012679c001e7fa00012b44000fb80081102409c12afa,
  0x6048088017dc1242399d4c01d82337b5f41cc13a094101ec138007e200c090017dc044083f009211ccea6001ebd8290274be8450787b0fe19d04a120e61d9bd9f84200b00b83939a1d8003f1006048008117dc11cce80f,
  0x6f79838526881242399d4c003c138350ec0b4e5b7b617064e60466f4cd00e8175e467986a070120720e2f700ede43a20f4221fc33a120461541cba2360e84138007e2fc13000f0f81cc2f22710a8281732902e7303b000,
  0xecfda0707a79a839e7bd0106001f88037e004800802020045f719b6f61458583409a09c2484733a98007c1b396cd0cf1a503c7f5868090ec15a0708301620c0021241e1b43b00060e09c29827000041f8012002fb808bf1,
  0x4100b43da2210600001bee0240040881004e1242399d4c0dec288830fc1d03eb3441088ccf06d03c7f441800006048008117dc041ef3f16f61458583409a09c2484733a980078830500b5791d43ac75e05bcc038079e4c1e,
  0x2f008e7a4c27e4e52c24946e2412f8007e2fc0cd81200204008bee0060081384733a03c26834106081841cb6f6c2c120518366d19a00b33c6940f1fd61a026063206441c84180002400c0082709211ccea601061f039b08,
  0x836cd0cf01e3fac352f9020980e5bd1a58380258380002400401003336045f73f07d8c21858880f41f5ffa6036802d8640c02ef2ce7a4c034505bfa554ae4088100000400ccd8117dcfc1f63ff6401c838b220726d005b0c,
  0xd6fd98240b000fc4090017e0045f701033600d85b7b4c003c3e87a11083c2b04c81684c359eb6080740b9dc81c0ec059028180a0041ad7fc001f88037e004800810022fb80108304e1242399d4c003c1102061072d85824,
  0x3c7f586c1601267c0d1ce4be0ec1e0766441d036a08106001f8812002045f70107e00080f1fd668c2c07b040d484c1a9cb34a97c2ac16000048008117dcc2c2f86b7ecc120900002400408bee6160b41540b82d04841213,
  0x4040090117dc66c0f2fa01ec88283204be1c4edbfc02efe58600b60e0000900300209c2484733a981838830f81cd8420805a1ed11083000fc401812022005f73ec020fc00130710609c2484733a98007bfe8170499a19e,
  0xfa83c41af6090df44430604ec217d3344266782881e354e31c69dc071039e52107fc00009001020008018117e2f7841b0604e11d842f60926753000f824cd0cf01e3fac1c368720de838e4a0779cf35e63fc000fc400803,
  0xfc4018117dc005f63f0020049f788360cbd97d37d04e1242399d4c003dfe07d0f4221078487fc17c35b2a3d60680e8176587702883881c78907005794ff0000117dc00c090017bcfc4083fc08e1e82499d4c0821c838f,
  0x7100103ba2748e9dd42544ac40dd20006109812f87a0faff9e507244cf28003f17d8fc00801e6109800785f0f61f835c126548610b9eb1100682408a02ecb0ee051071039ff40b00066df600b64a0edffc028089309fbfe,
  0x4aa9507f0ab27c91923000796ea12aa54278f280013b2069152ca56142ea00000300266def3ee020049f83ec022fc57d026364029bec0b6100798680901ec10351fd7fe98005ba133405ced9cf65e97c0d00e0f4dfc28bca,
  0x48c0003eb33750000010030dc1c4e4b3300066c08001022fc5f7002006048da00f610079869b20126658237d0d47f4053ff4c097e070390fa1e90c06048c785998174be000cd801022fb9f600a354f2986246272ea123000,
  0x22fb80900104ebe97b03d092001f880333600408bee024041f804733a9800784904e20dbeafa5ecc19843fc04cffcd900a33c07a059fd61a0258206a748fe4cca5f3b67380b851751020302460f41b58382700004503246,
  0xf889c4287381a0f824a6001e07a098173d81c4418370720f10c1b47fe1ec02c0237c9309fb3c4b0d0811092122bcd27a401ea20c003ef00400c08bee7e00f81ea126440881200500cc9dfc9b45f810022b2c43019c41800,
  0x2fb0013ee04e0f5bd8470bc6743e22710a1cc1f0491066780280601467c0d2400806d4d7845106001f88117dc049f800f65874c0e8175f88001a86a64e900003f1024004083f0006fbc013ec022fb81383d6f611c2f19d,
  0xe283d088677ec6e9230007dc0480081100400def0107e0fc41383d6f611c2f19d0f889c4287381a0f824a601060b41002a71cc0ccf1be644079c60370787a5c69b47987b1e687179e83de807b42020c000037de66c09011,
  0x33a9801e83e6f70343e0730bc89c4288308809429b8e48c0140300a4be67cd7a120fc1c57b01a05407920083000fc408bee02003d7e02d80c05cfd2f6000fbccdbee0140141b83935e97c003de7e2041f800237ce31c69ec,
  0x398159230007def78083f1004fc00300f0fc1f438b3437a179c61ec02ee35c7025044081909cc0ac900003ef33604808801006fb8050056f6c2d9a0410841ecd59c40540fdbd1c400000df799b02404400bee7d812413847,
  0x7d8048088017dc66c0800301467c0d0051061241384733a9801802f044778d58380728497b0007e2fbc090017dc0400880601e91985b343e81ad23000020f79f88027e003c3e05e3d87a80bbbf0d26f5e03c104a08810321,
  0x33c710000120060044184904e11cce9c40f81791387300c018003f17defb008bee336048018010200084184904e11cce9c40bc1f00519f03401802a6001e901230725ecbc8ea3f60d26f403af708014c2140e81e018003ef,
  0x1ebdcd681c0820bcec2f6000fc409001004044018107e066df700637c678ce81e1061241380f060100298425e4750ec3223b2fd80381c06e0f00b8693567b005871362025feb1305a19d0c2460001c842bc948000000812,
  0x5f034ec83902ec94f607148c00009003002008083f048c018df2f60920a84184733a980ef1d307205d911ec06c094388765ee001f881200200c4182733a03d7b00e00e6ad7902f5ec001f881200200c0880633c20c1399d,
  0xac10c1f852356bd9913a1060108252f23b0bf1fb3a20d28a1d33a5040ffd7ba4f4a03cca10aa46e03c000f51fa8f11fa3e14cbdc003f10240040119b006044083f000c6f8cf19d03c20c1380f48cbd97bbf9016038d6841,
  0x7ea1581f9ab017030042465e41a4112135ee001f70116089180019b01602c000033566ac0000335a6b4003ee0020440930b33c001f70116f66740001200200c013de022fb9f8bef00c678ce81e106124138474c003cdf246,
  0x33c12423bf44c0fd57b888838844040225e4900000103bc7780001140e81c000100227f4fe80000c711fa01e09209c23a607ea9000787d0f8674cf042110bdd0d21104003c000470f867413842106104d699e110125fa260,
  0x608001f8bcd5ee001ef3cc5ec0000180239272400002006c812000000c711fa01e10609c23a6001e1782f99d33c7f4208420c01c4391ad40e070ef24037cbd80703f072fe90934401e000011be37c000ce82708420c209ad,
  0x48d0300400f00011c3e19d04e1084184135a67844006388fd00f0497ea17c30207838070043375e40d42f80001e018e23f403c20c1384744e1782f99d33c7f4208420c0900d6a073920957b01c01cbdcef1be79c0d836a26,
  0x7e8981fa85f110c1c042465e41ac1a82242617c0019f818c1005b063560a9838007e0cb1830007d8069820007dc0040881233e67c0008309209c23bf44c0fd407b040f8674cf041084220d685f4320b41002a4266ac3580b,
  0xda9018583663800001b1c6160003306566e9002b0254221980005f01e11c39bf460e67830006388079fac1240e070ce82708420c24a465e41981ab375e4001faa270cafd92330700003c2387333a09c210830826b4cf049,
  0x82108d685f8247f58386040e070ef2f20101998e37b3560fc2922800c000d58224208481c9ab00008d0f320072cb0d59ab0001581ab7b6f600011a1e64012c1cb2c360dec000033606c0003de742cb0003f1744c8000072,
  0x33c16c0002503e0982fbff0cc0001384704a07c13238092230112320be00000812006bf4248007d8fc496847000f79f78ee04e0000200900c67c07818000fb00c00f000fd1fa8474c009c2488300c7100f00f0e61d0ce99e,
  0x234001f6019032000cf05b0b2161303f65e49182382725896d7e8007e24b096000232eadc12f20006782c9c44c0000cf05b0b06ace2000106231fb27a48c518d58007e2518a30007d8fc4a388c000f79f79071060002d85d,
  0x5ea001f801039a734003f00207a8f50007e0c9d938007ea074fc37b000044fc1f8000678358633e89698e000638bc8138f02589692d0007bc66c780f000020c849464f2c70003de33642484800022040fa1f4000fb5f791a,
  0x796718052877040e0b5a4c282954800f61f0a7d438003363e07c00043486018b820000640300433c6d0d040e0725460028750e001f7011340680000030046d0da000336028050007dc718e3000108220cf084000004092f5,
  0x808930518b1488a1c001f433a0960eaf2212518b2285744001f71b93720002d8590b0851d0800006df1be00033a0981e82808c67835863116064033f57fedec0bb273d4919791cd04458dfb0832125917aa7b0b62103600d,
  0x62ec5c003f1780efc003de77eea0000050146d0cf839608739d20007e0040e71ce000fbc02805000f79c638c0006741e82808c678358631160640300404ca1c24b7c044229d0a1442a2102404c80e6d0069b983ae88363cb,
  0x7183f4840f571a8b5a83c1272efc003ec2724e4003f171ae34003de210420000023746e8003f03a474800338788f0de1304782ea09b3bf67ac5c423a8000fc0e7bc1000ce1e23c3784734e73a826cefd9eb17108f0000002,
  0x456de4003f0652ca4001a962e0140508481c67d0880f0fa21c381fb0fa000090103f67ec000023526a400338724e45c78510a0e91e0037072820da3a83a4efdbfb3d01c411bca2d2682a126134000bc8460840fe19d8b9ba,
  0xc282422a087821b4079fd00c06c020ff3901347eb3b0fa001f71c8390000091e21fe0001e82808c4d105338724e45c7bc00fae31c6b290c818830a0908a821d40ff0fecf43e80033cde4510931fe9943537f1fe000508ad,
  0x7a828231a962efcc0508435067c2280f6088203687a3c44d00003d0501189a20a0fa6a58bbf3014210d419f08a03d822080da1e8f107d000040fe1e2000008d41a80001f41e82808c4d105338724e45c7b8c71aca432062,
  0x41020104b4733ef060180a02e740199a583a4d00000234a694003f03a07400007f0da20007b0400c788fe1fe0081e83081b394014070fd5fedfda384d68e000008125febfc00002394728000103fc7f8003f00207b4fe000,
  0x8e0f4232364144d022a0910019045216652211c8b043f87c4380173e44d0003f03e47c8003f03e27c40008404e7bda38174c27c09b0703f8e44003f03e07c0003f125cd1c003f03de7bc0013407a8283e82705011c23236,
  0x7ea6d02437c016228dcc1d797011260a31628a9c900004c0f41404611618c35a154280ee0385b39ae303eb8d720e3c9a00007a0a02307d268144283917fe0dce81d26081f4001ce39a11c138f04688d89b3910001f413828,
  0x38ce41c7b8d39a0edd42f279620c849084989ecb5a2a4aa4007b0f853e5ac000a31628a91500008e09c77a4c46c97051ba8000f78778ef000008da9b5000a1cce83d050118cf06b0c622c0c806008e850a3272688544206c,
  0x1160110aa2a7ec858dcb0701a6a019835092e080019d050118cf06b0c622c0c806008e48b5a2a7ec6e4059b436a0ccb58001081b1c122a000a1cce83d050118cf06b0c622c0c806008122039b5718034dcbf60b62103607d,
  0x220440002835002ed400007e4d81b00007e4b01600007e4d8db18002a8a0d400ca50e001f61542a80014399d07a0a0cf06b0c622c0c8060085adc1407070e30069cd372e35fb38f0b61f5c816b0006741e82808c67835863,
  0x33c674cc1931d63a53994a17acc57397017a0008cbab6e0440003ef2144280019e0d609c238634b6c70360841169707834a50ed8cc7ac06c0a00880c13727194e90d24428d712c21c2304003f2584b08003f25c4b880019b,
  0x252574cf94a0000640311a2204b01384717ae10a515b5b64a4ae99f17a000882801bca1c5d2c11c439d652db000465d5aef594001d5adb5820008caca50e0008cbab6e2a00003ec2b656c003f2582528000062344404205b,
  0x2206783582708e18d2db1c0d822d2e0f02d62f54398f3263a56034f50027c80ac23727188fb5b2b6378710bd0000640311a2204b013847708d98ad94a500379438e2582574620a0546a1c003f2586574000e21ceb2871000,
  0x2b00001399e0c61ac45a5c1e011c8729f6b227c8095d37239c8fa872ba0008cbab5daa1c0011a220c70360840b66783588b31e64da7a7320232ce32804e8438c0b83302000cd90e21c0008cacb500000960c10320188511a,
  0x2206783582708e18d2d8840b622d2e0f06382f4ae94917667d3990e21a64cdcb84202601ae0bd0002f4960c10320188511a2206783582708e18d2db1c0d822d2e0f0302e11b315b300528ae99f38c560952872ba001f6158,
  0x10816d8e08b33a9dc5d8cb512a013c1702cc35437b0621c524a9154000044fb9490004656490e000fb46a8d50005513b2771943280002708ec70cf06b0c622c9625b0b6210360bd2a89d93b8ca17a000960c10320188511a,
  0x17c331b38a76b82f80001900c4288d0041aa35c8715d216544aa9a02ba001f790b2160008cbab6e6574003ed1ae35c0002733c18c3588b4b83c023b1c2342ec65981500e106a987300438668bf5a22fc0019e0d691831bf6,
  0x33c18c4591a1702dc8727517e5fc59aaa1402ad5bab6202608e325e2002e0000b314eadc598007da3505f80017a67835a460c6fd98e06c10816c458ca1de3040c806214468880274b83c02395417e9ccc9994708600aea80,
  0x7e4b705f0003363e85e8006386783184704e3c05c08c106425a63636c063c5c00004ec70cf06b0c622c0c8062342f5233f61de16c4206c4b8304851101942f93b0b8500354ae90e3285453a1f50de2e00010a1e009c23b1c,
  0x7de3c46a000170bc884883118c70cf06b0c622c2d8840d8f2db198f6c03292e29717a420dc8ca000bc8652574aa2506500021220db008c17a278dc9c653a4207b27b17c318910c1194384650007e4b10650007e4b7c60800,
  0x33063cc98eb672098b20495cc594c08007e2ee8b30007bcee4ae8001a846878af23561b04205b21220c461b948c02ca30fa4f61bc8b40417ad70c017f708550c98904a64580011955c550003ee36e3e800119756da478800,
  0x7ea574b3181708650ad987300528703bb778ef5df0e236e30c612a36b826c484044581c8163f71c0000738e250e3787100021220c460262c8124b2ad35a2380610e236e380003f25c26dc003f25ba6500005b5e4424cf19d,
  0xbc846083328424db8c6186308a52d159838c69b671247dc6a8d75ac9786c0c2000465d5ae94bc0008cab03ee001f92e42940005c2f233c1ac319ab6381b04585b108f2c6501900c458840834f63508d0f1212230b599d,
  0x2a82cc003ef1e4384003ed7de46c6c000024040ee8c20002e17919e0d618cd5b1c0d822c2d8847963280c80622c42041a7b1a84687888c708650ad987300308708e71c4528699291d4344e336717a2cc59800232eadb60d3,
  0x2a81bc5f97f80894dba1431522b86686016ab1d4189719ca8c668002aa335550cd000fb0b00ca000fb808b0d1700000c806234678ce88b0c61ad8e16b170bc8d585b194350788e016664d9cb2d04a07c1122a1850386c0e1,
  0x1c6001f61401c40000c8062343c4c98840b6948cf0871660105c01d33a1b0c0bcb08c0a01e8cd1423811b0cd0002cc0c806008384481c84a61bc700000d821c2d88479663c0c8062343c4c9a523303a475af221220c46251,
  0x12e45954aa3168278000d517e424418cf1883396aa7c304458002525e44244188c22c944aa0601aad2d3e9f71f02b88dac717625d4b8bb000fc9b111b000bc88488315a7dd298e369626c7c0f222c001f92c51e4001f697c,
  0x82e0658d02c0a34aa96b000fc971960000420a311b280001f701133246c003ed1ac358000cd1080640311a1e264cf130433e16d290e233c660748eb1942ed7910910623059a512a81806aa7d3ee2a457092590b1d3489e,
  0x194bc8848831182cc0219e0b6210cc1934a4334f13041c467c5d89e15a2b05093d1c27dd299c81aa35871a7d2809e4b5aa72983106297c2fedd8bf17d322db84f0007e0040f617f0002e8620c559c5f0001091062cc0c806,
  0x1ae550560cb1a033cb02d92aa2b0002f21062305981900c0105c01d33cd6071a7a6981a82c8e1390204562a71402852b8ac0001bc7186a3f8c106b0d52983106297c2fedd8bf06532ebc4f79861580000c8062343c4748eb,
  0x7e4d909e8005e420c4627a6981a82c98d122240492a34b22504bac71a0001f92de19a0004188c52ad5c3009269832c0008311832c679602aaa55ab860124d305d80013c0640311a1e23a4758ca5e420c598041707dc6a8d6,
  0x2aad5c551432d62b0003ab57a5ac0009e0320188d0f11d2329790831182cc021601a05505f8d51b0b5d6a9c8190609478d000020c4609027aa6c500d0000bc84188c196554668d00b0181443550d42b44825927a50c66800,
  0x5ca334002f221220c4601900c4685db572aa5806414f33e334670d0598b486d0c800066c900d0000465d5b6a19c0007c0a954a334000aa2865ac5d80013c0640311a1e23a4758ca5e423059804170678560bb19a310670d0,
  0x27e3200009e0320188d0f11d23297910910623059804170678560c83ee354aa0cd6ae50cb589552ed407086a0b2721470810de960560001944244188c03a554669601b4331ac0e34f41a8f8a7d0e4334003ec2c2368003f2,
  0x2b6bc8848831185504813d5345556d0cf188b3d6a0d91b2000668f11d23ac6a8d61be551788902f4620c4a621ac001f697a2f4000fb93f1aa37c7616127e0008cbab5d8584003ab57e4fc003ab57c4800011955e334003ec,
  0x640311a1905ac540cd2409649f8aa1ac0004f01900c468788e91942cc020b833c2b06416b1a62a09c89919a480cf8ed1b40289f8bb1ac3646c1c810437d2c859158000300823f8fd8379ba1be0000c8062343346995c,
  0x13c0000c8062343c5790831182cc020b833c3287489e158420a30b416a918350591ac2f1ab9431765ac699f727456cae0d533eb68aa0f811e30d47ad40ca60d40a581c623c001091065809e91511ea90478002aa2f0b00bc,
  0x5e02a00008f1660640300417027979109106230cf16b1a656cae384272264cf8a8388358411c84ac3607093d6c05545635e2c23404c800336490560000d41646b0a8000bc84601900c468a18bb2d634cadb841503349013f,
  0x19050db189e12035cfb8a8000465d5b6d13c00047af221220c460b3032018020b82342784c8c870856d438dd2b0378cf8cd5942a05689b3eed706b9156bc580aa8990005506a9f71502a4760b5150001d5abc16a0008cbab,
  0x33c204410605e420c460d380856836140356650c58bb0002640c8062343c49499f6083a847af210623059804170074cf0a81a656cae3846ee4e4aa94f27a384e4060104204f89fc6a61687019216a001790831180640311a,
  0x7dafbc8e8bb0000b0668b500023c0c8062343c5790831182cc020b803a678ce89925267d8201b16a5506a8d83ee720300823e27f03905a176321b18bc7020b066899000144281d219a001f78f41780006c0b3032018021c8,
  0x2a82a0708de6c6d809c8e51c0570ac8e91b20008cab11d20008cbab5dc3800019b1f2378000601041bcfe0dd0000640311a1e24a44c92a5e4424418b30086785d8053ee7205e0d60c0205a5b6038c6386c8003363ec6b000,
  0x640311a1e239d7908c1066dcb11091b0550540e11bcd80728e61c0584a50d72b836c5a0c63eeb40568d253cba0620d20002645981900c0105c16211e46878af221220c4601d33c6749499f60806c5a8d9702374e40d8,
  0x57636c000d913223c5981900c0105c0d2390678408820c0468788e75e4230419b72c44240e99d0de3753e94c1743106297f4f2a342c8652aadf02082615095da6b5614414048a2b1ae0017908c19050c542c64b2a8c498a8,
  0xbc9301091062305981900c0105c11a33c3c4478992c439cdb8d91a47203008210235c5d27d506554618c65d05294115f2806505418c8086ac3608f000bc84608336e314620ba15095d2c0ad1522b9510db1262e8003ab,
  0xad594e0c4352590b68fc4522e800002642310002f24c02cc0c8060082e00e99d150108278b54ae6792c0ad174180e425600a515c08ba0006745a9091069f4f886c35688c328ba000264f21d20502a0000264268442a099,
  0x927902b02d1c48e86c8000a00b05a84b6087406b80004a11827b3d4183883a37f18c038690000046f46300011e298520c80320186a2f24c0424418b30082e00e99e33af2d2b8e216a2a0278421741b46ea8e3c4720aa87a,
  0x21220c0e8041886a4070fc1cadf0730260a83899ea29534964228de1d43940033b09a39d7f91a28a55117a2b13e3a80000135c39c0000361e398002f22121c83ca8e6705540f9645508d4b68e5000009910e00000f420842,
  0xe2ccd2000b074c047282c1d4001f81d31ca000030d90002e0cf005014720cf860028fd9230d20003204781900c351792601660105c01d33c6745d087102720028d218835c6c8e01ca2e8000d800a298520c80320186a2f2,
  0xfe3b07880033a09828041170310198eb43afd8309ca438015963a3352c80071496fe0503f8ec1da00008a041d8000013141d60006c80417067475046050310e904803a394750001b20105c19d3bc791fab3403c074fa1f8,
  0x1f00005c19e7ea0507c1c80c0208409f13f88442d0f900067ccf00b658699fb0080b0181bf8f40fe838763a36403e00020a41ac943a0f4000674130500822e0cf046050311bd0333948710e805658e8cd4b2001c525bf814,
  0x1e81fdd1a0f6401d03c949402fd42d0001a46786f9ca0162e1fb2463746e5fa8140b41fc761ef0e41e4bf8c602a0398005a00084cfe1f10b4168000ea1b2010768f13bc0d8ce8260a01045c19e1f2918ebbf60361807c1ca,
  0xc010420d2170074ce8b50b4380278df000364020b833c6742d0870ba2204cb7b3c87481405a0006746c8041d43b42d0460767782d0001b20106919e1be7299600b1d43b4ce8260a0104789de06c3e01985a0b084e04a09,
  0xfe2c12a8b0000bc8848830fe38d2a0de5342c0568a15703c5271831600008cab31e20017908311823c0c8061a8d8c5d19e0d42cc020841a4208641ba210651440df1c4a78751512bc524768007e4d947500033c1a859819,
  0x2aaa34360e0446418690e60ca290002f21062304781900c351b18c84c02912a8b014c42459804170074ce87f0da95c710a82e0d59469551740017908311823c0c8061a8d8c520c84c02cc0219e17421035082356720bd0ed,
  0x1186dd4c9281bc2e871800232eadb58ba0002c17908c1660640300433c2e8520840d4208691ba210a21450cf1480005d2f24c020c4608f0320186a36319096052255160298848b30082e00e99d4ae3885a8a809e108b8356,
  0x170074cf19d14821c409c800acb0580c60f21d1be201082098283207466a5058461480005219e1022cc0c806008720438b05e420c4608f1a8d8c530c82122e07e0e32243154ab542aa3789eb606a2640580001b0bc884883]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x33a13c2302516606403004390cb005af24c02e00e99e1c61487a0ed678844a18f14ac4f07c00033c1a83f9491d80507880000c010438c60f21d100a0b640e8c768000026a871800746e9600ba71600017926016606403004,
  0x5e4980580b3032018021c8658c80ce84f08c23c5c01d1f03f115b381b48306f8741b400027825422264290491be0005208f0320186a2f21062cc020b833c210350f11be3e5c08da2883a86d0001186e88428851433c7c800,
  0x1f0000008123383a8000b833c21c2e8886f61247502d04084c2e80033c21c5c37b0922202e99f0147407505606a12d08b7a04a720d280b010c907500033c21c5c37b0922202ea1364c094041b90166d0e404c6f43a800025,
  0x1e03bd18906000fb808b0c1f6001ef3851f20006c804170dec2485a608174cf99e1f03e42b37a39402cdcb240103e0000c404a14909a1a0b03e4000d90082e1bd8490b4c10cf80a33a0b41402a64c78c0401c02c6e47500d,
  0x104728059b97ec1607c8fb6582e1bdb7c092740830c404a1481b210746c80a491d70e4819f33c286418000271e03bd18920000fc5c311d0006e5fb19e0b0208cf80a0ac0d425b250e41fc76320744e8dd2a1c74e0da00827,
  0x658311930250fe840763a36404a80019e0b06740f92405b0249200033a07dd182a640124a4bf5248001fb2467ea04dbe0790e25fc830000b4c106c8040ba2e0cf37b0923e0411ca0166e5fb05820c0b41002a4203e00019e,
  0x3a04e47c96623a4fc620250a40d9ddb88240e297938b118519a1b5013a3891709d0003e4fa11d0ac0d5d13887144e97938b118424a335069c3884ea2e27e0020e92006c4e8001ca01667c051ba25412c2b03534c4e4001ca,
  0x79cf61d2bd974f004238ee1de999ed3db20ef709685d000465ee92d000465d5b7220e001f63ef7bcfc4a410728e4b47712e53a3b8003f17ae4e4003de7ac490003040ba418cf058102729960496f81e4388c63e8038ae924,
  0xc010e432c640674278460162e00e99e1b41042e8493c878c353890a40a9822133a00d41b1a67103e07c91d1b4000081d41f00002d30433c3640205d1f0204e50d86584182c09d7ea7d1231490e2bd892320480bdc9c825,
  0x4acde4970000a235d0992d0001502b0492480006233e10e29c528f24aa6548300016606403004170074ce8841e2310700d71f00017926016606403004170074cf19d04a13c6d0501ae1750986a1b400012af24c02c059819,
  0x27a29c9c8001b42cc0c806008721960d8148328478d45e49804188c170074cf19d160c807c1062484b8439391a64f4ad95c2aab6861a8f5a860c9700003a4b4a189f4b295927b790f2105be13900007496b3c42250c21259,
  0x2b6570aaada51a544390f88081b0620e01ae34c000b3032018020b803adf0478d45e4980ce8c828627d1b24f0841942e93f000674130b3032018020b803adf179164148328478d44c04244199e10e1e4388c651a3f0aaa4f,
  0x33c204412f24c02cc0c8060082e00e99d1be180520ca11e3508488303e098b204927e4f5a11550aca346206f0d90106d0001483284781900c3517926021220c460b30082e00e99d3903606d12e03e098b237c2724fc6993d,
  0x3a678ceaf24c023c6a0a419434c0280a39067c410811b4c106f90625a3749221211e000520ca11e064030d45e498059804170074cf19d1a6208408df1b441896924424cf1088dd19050c4f8424b29151b14405abfc69800,
  0x36a3681a1a51de8fd208fd28a910830000923281d8da0001341c0ca1a6000090103b63280019e1022085981900c0105c01d33a37c9686033ec100a01b150374f8842424828920651886a0fb00d818290000b3032018020b8,
  0x1de290000a40146784088216606403004170074ce8df25a180478f004e11d09842352825c639071ee348306f1ba9758212e5fe4e4a203148a9044993f000048f093900011c1a04d34a3bd1fa4115a4b8001a908ee05090d3,
  0x482514a226a1100019f33c28651c003ee022c24a000016606403004170074cf19d0a21409685d0d44fc0008f1e009c238b3032018020b803a678ce860104204968df1480289f924424844378dd4ba4b824aff066510d2a41,
  0x33a108278a4390cb062210412e8dc832071e3b1c686c0f44e5008310ca220a4a5a110000ce85033c180a000534a104d4b8c01618d0382618884104887110e407d89971e06426b8d5fe3280d83b1d81b03d1e228e11c780ef,
  0x170074cf0495fe06c440332a26944206a1ded14440001482cc0c80600872002aff17006c0e84933a108279a901c23c780472480cd091a51de904a294a4d41c8368e61d8070a880015a2b93794a0002cc0c8060082e00e849,
  0x220520b3032018021c800a23c238b803a678ce9a51df074a8849132210353452b00001682a420544000a4166064030043900144799d09e2201a04d34a8420e82d110000ce84209e2905981900c010e4005352e3047847,
  0x1e81b47620e0380d97f9cd05a5680019e0c018ce532c60867c0519d04c140209f42920700b320702bfdd192a0da0b41aa1c41c7341b1590002205981900c0105c01d33c674ac1590921741a86a4265600009906621062159,
  0x33c674441581be2103505a0ba6e5820f91defd8cf8082b247409b872b4d0c1d03642483c3f888000cb005b0433e028cf06033a0982804108c569d1b201d81b47a03b0a4328ad00033a1198219f014678300260a010604854,
  0x6582e00e99e1da0382d30410e02c02958374698951242b0000ce84627e220520b3032018021c86582e00e99e1da0382e8410b4c104388f1e03bdfb159026569a18367824e4a89580002905981900c010e400b11e3c05c01d,
  0xb40009f88833c21c520b3032018021c86580143505d0b43107c033640871d18f80000645985d33a1042d30427e220cf087148018021c86582e00e8461da038ac0334124a83a20d0b4000ce84627e220520b3032018021c8,
  0x2869acac8001f04fc4419e10e2905981900c010e432c00a23c238b803a674d2c1d1de0a0a8a411da8317f9450e89c5358fd2b0000198350924a8000f816684c9f88833c21c5201900c010e400511e11c2e85a066695a28ef,
  0x83a3bca8b45482bfc3514503652938a6a27c1b47605a0004fc4419e10e2905981900c010e432c01601447847170074ce8f84264902d389254699c41581f23bc2311d1da830eb8742b251538a6b1fa1680001900c8f5210fc,
  0x678438840b018d8e1f20d8c102d0880000450305a000678ce81900c010598b803a23c238270be1682d8590b096dfb12c48c1600008f1e011c5981900c0105c01d33c674521c800a02c9f88810e168278c41c0490951a6,
  0x4d44fc0008833c21c420581f602c4785a0f4bf509a0c1da3e00019d0506782440316603c30006390010768007e0cac59800110678438840b03ec0588f0b41e97e99d0a20b109a0c8062900019e01ec10031f2008180e408f,
  0x3905640495a1f40d0328e70fa560003f30086940300901e67cad000006700ac80033a1987c04214813c4419e10e2102c0fb01623ccf80a3520342d06c3fa3c0138473e4974972ff03c4fc73a450504d8598da2b0000a2944,
  0x8024031a50320cc7da0910e1d03c8e02be1fcb0000006708af8005fa675080c474613d902131e2578000d72484a8d315c000008dc15b000674332fd0b0678420871f602c4408f33e1680507a1483e027842352034ac060,
  0x620d1c838c272e3dc696000009c23afd33c6752da460c6181fa95b0be01405b2c374571083a36405810385f000bf5083a3658c80058057ea6740a19f2bc3c47612d42613c2104d352124071602c00000519d04c1402099e,
  0x16ccc2d06d2f4118768e0426144bd0005fa674b58510a00b108bff2da148bd00000200cd616d000381090e70a45ac003ee022668b1000008fcd7e99d25a5809515a342118b080000801807bf35fa6750984f084695111a9,
  0x2c402ce40606f4c1c290c62da034c18002c05e82c19d7e6010b08067ea0780797d0a00b025bff8065f8b6852302001f81d12fc0017faf406a5f4002fd33a84c27851188580b00005fa160ce8b83fafcc0200601e585fa962,
  0x5884cd6c03302000ce86633c17cbd06a0be0017e99e33a5e8b01813065f49212a30c050cf80a2b8694058df390204bd0000b0678b11da0167208d86082a070c30007eacd00f17d2fa0002c19e33a1442802c1aeffdfa846,
  0xb0678e4060104205fb0fb11e67c05008306034633070ca4b46fb7c352104c1800390678408820b023cce8665fa604c184609e6b44c983000720cf0811041604799f01418013847188d047682d1ce60c002fd0b067428850,
  0x4204909530168a41c0e04f05ac007180e1c6001f81cc20e000ce8665fa161fa8ee3f07d0a4b335ec361961875eec80c43ce74aed1d3bb5752ed9d53b720e62477000232ee0c48007e2eccc40007bcec8c3800030674332fd,
  0x4d63f4c40000161607db2c00a38c2f8f923a6743338733c1a823b4508c209330ee5fac81d1a1041635c920746024f91ea4213e29d35987000678410470d49987719d0ccbf42c1f83e852438b335ecdf00280b5ee104283ce,
  0x3060147000b0b03eccf08113a2e07804706615120b0128a52938a6a27c1b4760e300038c2f8f923a6743338733c1a823b4509e118412661dc160058fb30e81c788144ce67c049880a00b06689d13a00002a1b7021d0a29be,
  0x47a9084f8a74d654400049294078a5000024794a500033a1997e8582a21481a97e2744e8003f17283b80005f30602c2c0fb33c204028181706743302708ebf4620e31dc079ffaff05a38c0012a0928c8a88ee00017c0c0c4,
  0x33c2044e99d0ccbf4a88510a00b096a13806ffc2593a4185f9cb83a72c3087715100067c2f80830602c2c0fb33c2044e8050302e0ce8661e011d7e8e308c13d09b7f418e5c3a3961dc4e97f94a038104198541d88283693f,
  0xa02d9609d1c6c100d93a0a21401612d1ca739ff83a0be0002c0fb33c2045c301702bfcaf0562740002f9830161607d99e1022740299d0ccbf4cf8082a261cc08e308c13c73a1327438c003de72661c0005f30602c2c0fb,
  0x2b4cd0c31242a2000011a31c6000ce84f0a2274d295a6686189209d0006742884f2540cd9a17d480380fe87213a000cf19d0cc5602f8ef2589183586a2f417c0002708e6782f8630d696c2f80033a1997e8580be0605c183,
  0x166782496d008034e40c60c0c1cbe80005a1488397a00017d7e99e06a0c8950334945b44b00449e721838602bc0002fafd2a20d4190334949004b06549e544000582c402cce8e32a20b01c9582a2001f8010396560001a5,
  0x8cbf42c19e3905784097a1f6264be98300017d7e99e33a580a8bf525a584950b82620512c99f1260292795c34a194058df392204a88002c017d7e85833a5880589d67a24c4a0972a21190615e2f45f4208996701d0a8800,
  0x23e60cc3000232aacc18000bebc88401821220c462fd0b0678ce84609e83109b3d1263dc4a0976fec107113033e60c058d81f62043a33818cd482091235ad548d1111c237966b636c0618720e40003d86711f30c000ce84f,
  0x5fa674c325967a10828a2b274514c30000161607d99e102014a88e40303105c05f5fa6747b89430c104280546f28ad80a5628a618000d80bebc884018118bf4cea400ca1f59c0c6084dfcd6b041c4468cfb522244456691e,
  0x2a20002fafd0b0ce114b07096491159da2886300005f5fa6752ba5967a2c4210516708ac328924c26240005f5fa674498f567a108289a9310000a88e40bebf4ce80530c24c7ab3d084144d4986000cb0058052a20605c05f,
  0x5a0d42b0f72fc6842585d000fc5e3189000f79e298600017d791ab33c180ce9602b691805bf52b8578003f31a4348002fd0b0678ce9510303906218639018040c151da23ccf80a1ec620c4897260578c60410846d10883f,
  0x33c544d5860160348af0181c82e0e432c6406202e9494b24c42e8002a21744a05f452bc8d599e0c0bf4af0181c82e0e40c4016cb02593a6f28aca2a560ba0017e85833a0f4208420ba84d0600f30cf20cfbc7014624b69ad,
  0x2b4134668d7260d252b9050040000131e0040007d8b3016130da15100017d7ea5949e24c7200033a09812a400bebc8b2109118678d58d20c0251fa946092a21428220e48707028a2de250000583e87e03889400017d792fd,
  0x33a098128222805000015e33c180319b43905002684c2b43941c81639a5000019e2a221d0b240428194af0000ba250ce82604a900328e40044c4389fd004001fa85d33a0982482203e0942fafd0b06787d951016180e4002,
  0x4447f4fa00e09100c0f06a608c05bf8512bc000ce82607a0a0cf02536850024bf5668578420871da23c2d06c3fa0797f851072884a000033a0f52015e1da7e1110652bc000ce83d050678408793908880240300c03caf000,
  0x6741319e04a5000595e1f6025be0873100240019d07a0a03c8714447f601c06028620000492bcfd4ce83d33c3ecb1087102900e5079012888c304501200000803364618003347ea6741e82833c02c7d8874801e438b17,
  0x494008001240ac079252ff0966200019d04c07c2c00904a02cbe9b40441308395e0006741302548007c2c0091707f5f98041e61c87016d46e0dc11158280001f78f31e6000ce8260506781280911618c359513f0125fa809,
  0x300080000233c208350945fa17c5805d2bafd4693be77a81c78931374cf8b312a778254000582927d0fc320666cb02e8000b0678ce85d04a07c132401281947209512c260011402bc3ecb10810307206200531041c11032,
  0xfb4bb8950000082faf2118bf4cf06a1043485805d28ca204a80b658c81038f1374a280c0964accecb793a67e5142e80021220c708de52c2580019e1041a87d1c80302540005f5fa6780106a10425058095640cb07d1c8,
  0x21220ccebf528c050968961d89585d0ac17c255f198b7c4f844c0d26b4391289540e86103e8ce4582a84a80021220c5388e14aa60790c31d0304720007bcf7c690007e2f804c0000bebc8462fd356d41328a64a25504a895,
  0x12a0017e85f16000979109106160058d86583ed90095292589f1818210f884b3e14ac2e8560be130349ad0aa18c1d0c525118229c470c35301d0000ac21220c891281822a80032c5fa17c5832040e02c2c0fb1b0174012f2,
  0xbebc884883118bf42c0743927204a804030018b015b2c203c32bf533e5884eb3d1302f87990320a4f54e12b18645dba8d21a03a43a00033648469000336494618000bebf52b24f1422f80011852aa3c61898000fb5f791c,
  0x67c3104e8f30ba0008488352ca605e89d0001d0cf0600b10558219f0142047d85d0bebc84188c5fa6743ea7e12a318069135065308a17f3021bcb58950001d0cf0810babf4ce804030580b0bf513a2650896d0ac2540005d,
  0xba1600499d04c5b412a40128194cf06a03e0082faf2118bf47d9512bc180a309813a3cd2c8be0e80000105f5e44244188c5fa160cf19d0ba1d0300813570547db0433e0284a86560ea0496b7c1be2d05b0e00dea34b90d1,
  0x1549051eaa214c2540005d1286783519d04c0952001f0b00240201800c5b4078222b41443a07112a589fa9d01ae0dd108740001d02e99d04c095200710081600496d0445682889433c1a80595e368fd41c8d744225400004,
  0x44244188c0b06787d8810e2721468d812a588840961742b0940aa182d55510a6542538888d90040002c0fb33c2043a1c81b00142e82518867413240128194630b80bebc8b2009004bf5fa9461ae4a8920966029585d145,
  0x33c21c2c0fb0163b44208f0b41e8cf80a0bebf4ce8b303e0b016b3967839c808740006741284f1f01740005833c6742e82501207c130741880080597d3906d02b04d6f4008000740ba67413025480250328c617017d79164,
  0xf41b0cf80a0bebf4ce87436a2545981f0500b01533967839c8089500002cda84c81c0fc4a1a80500b0068e712a0000119e10e1607d80b10823c2d06c3fa67c0519d0e84902b40e03c2517f82c0e8001f801065025000002,
  0x6345b41104d2b48801c8090000082e99e10e160ce8950081d00481f04c544b68740000082e8950e817d79083108424cf0870b03ec0588f0b41b13eafd33a3e19f1701e641546b4d2301d00000233c21c2c0fb0162104785a,
  0x3e00240019e0bebc8010630d6220d5802000bf42c19e33a008420871f602c4799f0b40283d05d0e8180e40040305647d0650122907c07d2b439c1a0020001d0cf06000421c2c0fb0167200205d10823c2d07a0d867404826,
  0xbe0000305801e0640499f014168458630d67c02f9b64b4fd836058000fc0f585f000fcc0201800c0242c1b60b41ac2e80000270c2d0000040180481901e188450800b07c045858000004019c10b00000101901e1783d87e,
  0x841445520d4240a0240d339a6d5ff0aa00007c1321764e0c45500000425447a022481dd0501f0ccca6023cb26a915222361242980033160c0a0520003e07c98209500003c0c9f011e000f525a110000dd3f60e8001ef3ac,
  0x92088688000841450501f186c9c188d0000fc1950c3000fc0f70be0000083186b1101d0360841162544785b0b01745204f084144d480d64a2980b8aa1681dc5b000414ca40f8b4000fd4440740d823cfb08412a05c2d84f,
  0x4174458630d61d02d8841101b04789516cc10cf8d00ee7bdfa81d1547d9fc80b1be6ec040b6000344208260a0c91060d2076118143911be0019fb3d288348000036463440030417c05c098d01a21f5060d000007c13327,
  0x7fc37c0000b10816c720d04181181403d75cfdc749a93f6038380df1a0001f8bad1d20000f8264323400000260867c3a0880b62103806c12a3403b9ef7ea074553f90166ec6f808154000008126fa3a000001024c4072000,
  0x40900361c340000b61c83a02c05f0bac100e19f1541a0349ef7ea89c0f05b108fe46804f0841441a04d1be1c0762f210642476a7d4fe5ccab1155242a8003f12903b4000271e04b92e8ec000fd4479f03ac05c141cd,
  0x1be1703b8890d23c43a08801a2103609511e290278420a22d19281714c2900000137e3c4000aa16c390740580ba3411381e0b6210fe06c0e023c4a8a402e13c2105109a6a406b250ac6d46fbfe03e0a1068df000040ee0df,
  0x4c1982b2f2212420b28aa12c1b14228b2222a80030433ebc8841b41b1010588df12c3f47b24e12c0008cab21be000da0a7162949260e2162000da084622064f106c808f2d260b1146910550007da5ec530000042d82c0aa,
  0x174000848831c23787ea991f4001f69781f0001f69791e40000380d1d0211bfb240a41305881f04c198790960d8258000e80ccbc8849082caa11459111e40010607d1620007880d37601c7404f08414426a23414c944201f,
  0x1383e8000021e40940f8260cc088702f2118420b228a1820e4b79ce2b0a21823f51f067ce82ce23e5b96c0cc0000097910800e3c90e1b41f02e8892d959c55c661745b0c088fb0433e304000d85e4424418fa1742b0940c1,
  0x4a05c5cb0ee1f482dd33a51823e02933c6fc29c640df1f6a6c4e0ad23ca68be0c1000465560fb000008038f23683046c32c1740d4892d964055cf1b022845111c8c10000097908c0ae1301c96f678739440a72883e06fa34,
  0x1f6fa5f50fb00066c8cbeb1f600023a676a02307d2784e83247d0001e00b0281711f42b8a22a039c5a87d0001e009d1a2392d4235500fa0000082b87d41a0b02805801a3c8531870babc99c88c106424843991a83f145398,
  0x21431cfdbe87ce33d1a2392d4235b03e66ba40c898c0000f79f2113000fc5f29030002b4570a9574aa0590a748e33c003ec29a3000011a220438938b718033c819135343f08f0ad56a2dc00119756dbc898007e4d8481800,
  0x1981f506850058304238271e03bd338fa2104313917111a0e4e7234288234000021f63bc7802708e3c82ba0b1f02dc850c05363f131be87ce31d1a2392d4235b03e66ba40c8988d0002b4572ba48e2c8638001e009c648c0,
  0x2222e945c0e3681c19283916e0003ea0d0a2140160b11082a45504768e9b1a30fc1520019ca501f82a8003f5284d186a23912c5101bc1a1520011ba39152258000021482982b8b61c83a02c05d0ee224348f101a6ec55096,
  0x848946380004a11827a0c1820006801e7ea3a0288500588946884607affd200c001c6a01ac062b00641c9fb0d81c1e5c02498300001b47f20e4e70c0000341fa8e41d03c4068a904a07c130660449017915821259476a90,
  0x352e3d06b8c01ae34143ae39a3a41d9fb64a1c0468000042dc3c0c11a031cd480d192330333ff41a0a0648005e4340768e809a6d05d111520a44b98cc000900683f51d03440380e2c4694da019044130fda110e03240003d,
  0xe07340d0950768a90d1a583a1359dbcb36a3847ea36034000083f07d81142420f6561b00b9ed39e0680d00000200ce38b7000104638b60007bcf8b04148000010580be1745b0e414815c468b77201e0600c119238020826,
  0x72ce65cc01a0000084688a1002dc680e804c218310580348301a04d34b07505af26721bc6a10018ed000d00044e210419091da9f53f96c18e0000108d114340312271d0099c60861001602f85d0faeb9c80e971e7edc686f,
  0x1980c435b271920000108d10c2004506204c0684586b11e2544406f192fd51381719e0a10620b65a34c188760340004432739a8a81d8cf0007bd013041920000102611a2183105830e3a00d0280548310586f3f63b077339,
  0x2340d0c903e3300d0000042344524010c1882c02844a33c4406b1d0330760cc0000081408a10c895be3f51001883787044833c478e81841ac1c32d0ec0c4678000500a9058cf0000084537c7ea218400620b0865ffa17,
  0x7a3303b8890d28290f02219e00185a400d8330000020c4219830c9000028cfb0400a1442802c39c0e41b9b011a0000d01a000008468621142180d02c7ee0680000211a2184008a0c42911385b1822d80d01a000068d481a,
  0x3e63ec0019f60803d200843c4c183606316e3e800002034028cfb041927484680530c6c0260cf1083852022704a1182ba0d19e0000105c1121a50921e04438400002034028029b030c130cfb04192234079e260ccc42b846,
  0xd6e849a327428835fa8841147c445000034028028cf09e6d0268e80926183186b7ea0c5938cf0000080d08d01467d8200f00a748e73f519233c1b3ff81cbc8460831f4170448691c28490f0fb1d058c31a2a4f433c00010,
  0x1c23405b86c44eccc2ba121f4000010cf04c068468050ba13c1888a0ae18c320e841a134229b50c80002781a11a028cf80f00a174450e83f6134da8561c23405ba270d82280000210a3847080019e0980d08d01467d8205d,
  0x4c0f41407d720e3dc69cd076849078802280010b10c44e7c4898000041dc8600000269c81800108209fb15b1f6000010cf04c1040d08d01467d820050c87386483b06c3e845863424c182d8784461900000233e03c741fb,
  0x608014678260c8228e70c90763e8320000c83a067826034234050050ba13c1a04d1146d4818561f4228000020c440c0006419e1040d08d01467d8200f00a22c3186b1103ed8304f1140d081b8c22616d1511481c30832000,
  0x3e0a0450630d63ec7d20d0b6171139f10340000105c0b8000cfb0410a2006e8cf1f4000019c519e0000108510a0003202803e0684680a33ec10078050ba3a01682a36a13c293311f421845000004218430000342340519f,
  0x1f656c37874014234cfb041141707d01f050829090410840fcd81de3680d87d00060c13c211131f40003205e44e7c4450000041cc3980010c215138a40f80000107c0c80000105e0bc0000d01a0000680280a33ec1046864,
  0x1467d8200516e2287d8fa0001902f06b0d23411387e000fb800811024be80d0000120240001a0bc1900486b0d2341138090000683d8640bc1f00487e0ba1d00280a11a3e8740b71c21482b04c36a0240005e0c8fd844073,
  0x5e42e8419082969ec8b8007dc0457e0fa0000240d1141c21302b3030fc0000481a0bc1903d87c0fc1d07d1141c21302b3030f60000519f6080692f91409a0a8e711400002802b0322612c8a0007dc6bc898000bc1903e074,
  0x256000089d824a000089e6242001ef3d12380000d8143ec4600010c10a1703d8090343848b8224148341f1170000240d0e10ac1747d07e10ae040d8741101b0860be098148da80b1126ec420950b81ed0d83e80e8281041d,
  0x22e1f8428741101b04488f1082548605c0f60240d05d0981482b1b51f402cdd91833e2f80411c02a4842537f0264941112b4184d01f3d37a84e8238271de970a1935488460003387aa4e8003f17a44d0000840b683108c07,
  0x2281d04a8a403a89ca00fa0ac5209e940000080112152900002d940000210430740e80008b8881001b1138741a0014050fb33e7c5821180002200481a0b82144487e0e8210361172304f41002242a45c0021141e1289e800,
  0x11045c8c0740e022d138d00e80008b8090341747d84c0ac3e98187412a2900e8740005008b9480b689c3e0d01485247d8fb00001405b252920000481a2905008b85d4242184a8a44220741a0fa42a0b4a400022e0240d05d,
  0x2c4130290c772a3b10620b094e9890ba564031c0007b0e81acfd8580be3a4c38ee0d2341138840b61a05b80a012069cabaf418ec0763b16723b00005244e210fe30404008a0e894186bc81d8c743231c003ee022bec45800,
  0x1d0358691a089c4205b7ea1ec0481a0b061cfd8191dc31c7d9170440d1caa0c18e000089d922e0000481a0ba1302b0ec1f6001f71b31d80003d8740d67ec2c1871dc064348d044e210fe3040b6fd43400903402d9608b,
  0x796064818630f61d02c0b71a03da010ed4dca744b8d44a425c000124061d0000020ae15c000090341743a06b0d01a4683f544e2106387012a0747d3fb0ac0b41aa184344601b41d5e420c76a7f5045b0358007dc04579918,
  0x2800000c86b20618c3d874012068268340ba4940a8971f40740d8d018e4304b8000247fc638000120682683424a4602986b0c640c2b85805b075e5c042788fc4b90c0fc3847884b01a3d58ea4e1ec25c002f210623035857,
  0xba14c1a04d12e45c45bf5016340da0ec1c21544b800012068268340a61ac319030ae1ec2c05d0321d04bbf51a04303487e1c23c49e84a01a080ddc1d797010a001b1f4154da24c1469412713b12e0003586301231c90815,
  0x68900a583c29a000358631a0fd481809034094100224805610e83c29a000358630ae0240d097422088a40b71a0fd48c14b01009068897000044081d529600035863206160860690fc3c4069bb64801ca40000d618c0481a,
  0x6be3f48f8007bce68528000d62980481a0b04689294b5ec4f81e1b45eef3c1041d1be550470a51648dc470007dc6c4a8800374538778f54a0538002674c811c7e25029c0004b8680d618c81857012068683f529a84908853,
  0xa60d00694e4385447c3d011cfd4ab0551f406ca292127c37d2684712e00052a1c0d615dd30f8012068da32c23e081ceba52a0c8090956000fc5cd9500001ac81858235074e82f21744ec46108222449452cd2a04788f983,
  0x7ea3904581e0323e9fd82d06a460a40250a60d8a88086fe3440e03c3ea3483404704ed1c77a704662ad36a6e20025c002401c00f0a40000d6298319030ae1ec0481a0b01744b8680d8e78a690c0fc384a40f11c86e82504e,
  0x22e3900e8171f40b4ab0683eac801195b000294358630ae31ca839d73e5599d3a02ac000358631a01ec2c04704ed1c77a704662ad36a6e200558000020f05340006b0c640c2b87b0120682c05d12e1c0370716663400280b,
  0x37856a432ba0000140a2b60004b88429a1ac319030120687095b1c088c0502f16e200178001001a10e8800000240d0e10d618c68097108534818570f61602f85d04a84906a0a0dcccc223ae05e01405b2c2a23a48c14b,
  0x72484af00003452d218221e08c0af000006bf8ae80012e210a686b0c640c2b87b0120682c05d05e4502a83c1c856c7d14b03c0886806929c5145702a39c511182431e00bc0006b14c0242e8ec1b05746fa4b1e02b9218ae,
  0x1c856c0695e05a0d4259182965440383924a070ae89129c1a034a264801b812a0f122000a113e12c924488f647c24400009228210ad85801a1ac319031c85342b87b0ba3e80f01b1a0224349bb29c01ca295d038510af037,
  0x3a47418202f00025c4214d0d618c818570f60240d0580be174178911c23412002542483437333088eb80280b658544748e41160780b8fa7f60b41a9182ac1a0fab2004608c0002f12e210a686b0c640c2b87b0120682c114,
  0x4863c04d09e122658c28ce046001fa8090340bc2e8fa0d618c6807e10856c3494d0ae40c3d85829c390a281b37401c5315d026070a20c70d00dd218f01342784899630a338ab000232ad0488003a0484158680000b42a84b,
  0x248a06b0c640c7204a034134298a60ba3e80d9452422449f09a00037d26847122001f71a40fc0004b88429a1ac5306320615c3d8090341602e8237ea3403487e1c2390ad94e05e3e80d9452ac0f05702a39c04ca20c7,
  0x1000285b8230000240d04d06814c4214d0d618c818570f61608a04a1c856c0687e2a2269fa94b078520da0691b0870a708e7a0238000092281ac319031c81280d04d06814c2b87b0b034034a1c29c3e04d02d0aa47cda09a,
  0x206380318e40ba3e80f0d01121a47d80b376430788d814c0082b87b0b04690d83e4140820eaf2174230849082ca444892cd50c55d6d2d930031568ad21b8008000021e40080006b0c640c0481a12e21011853068238708e0,
  0x1f445035863206390a28a60ae200158ec1b02446f0ad48623800080100001e039110000011809034158263030d618c818e40ba3e80f0d02183c5c601b0a415c7006c18ee3401022414e38010000460240d056098c0c2906b,
  0x242c440e08e0001281bb7f29604c4b8000460240d056098c0c358632063902e8fa0360786810c18e47078934718e34010890d23ec059bb0a415c3d8580440d1c73d3410f501b93a11c11c77a644d03f053a4411c0002e809,
  0x120682c05d046130290561f63e98180b1b03900f01b1a067c860890d23c4dd80211c5384d14515c2441d83727c79c0100000408c0481a0ac1318186b0c640c7205d1f40786810c1e23ec0708903602c4206c18e2384b940,
  0x3f603ccf80a2063900c8a60ae0240d0580ba3c40688b0981482b0fb1f43600f0d01121a4dd94e134514570910760dc9f1e7122000090103f2238000020f61ac319fb03203c0481a0ac0b42597e046000358a60c640c2b87b,
  0x1f6e30068e001ce344231102607092822414e38118000041ec358633f603ccf80a2063902c1871dc0642b809034174118fa03c340860890d22387889101a210459bb09801d8881303849411034418e54118000041ec35863,
  0x1f83f4aa0580003608d12824e02411800232ead750090001740481a0f61ac818630047ec0781933e028720231a0fd40f0fa0ac0d48b80200008c0107b0d618cfd80f33e028818e403215c0481a0b0430448e111c3c426052,
  0x21a024003f25c01ec0019b21e1ac0005d0d23bc780270463608d11122a1ad60809252024000ac250b01609220d60007782708e2304190852e1a4000231b0469790ba0b0420889120bab348f05d000465d5b680ba0006c11a,
  0x40c430853e2224000493681343d800004310700d70aa068ae9b409a1ac0001f206218428a46f81b4120940400000f82003407c0005b0b815c683f60b208c0011a1b008c2e8271e03bc348092204389490b0d64483da96,
  0x648c94268a71d82b000055096740538000926d03d84c648298000021883802a84b3a0278000250d6211bf8e62181ec1301a09a3b092055116c94488971340004387011c25c00002112064420e63c44303607080b0109a891,
  0x48084a589a00021012909092df05316521821c3828b14c0000f8255e42698209e15804c57026048084a58ae00021012909092298b28870e0a305700003e0944f0ac10e25c6810c1580000f82513c21053026048068e6843,
  0xd62b05714d1043a02905316ec00e70190787ed92b3318a0000102a05a105048b70000681682a1d80a80037f18214c0d0ae000124ae853158001ce39d73ce7d9d3a014c0017900d04a07c1009a15cc108889e15804c53026,
  0xdf0860aa0541f41620d0580000137c2181246e0530a4728e837a088391068aa03829cd033e28a2a8000021883804f02e1b8000628846fe3985707b2182d40d04d36a4902a88b64a2444b8ce0002d420a0a16a000011ca,
  0x1242987b1be0000100d7187286e02c15437c150b718253416000004370e50aa0a61486fb7a2183406f800004370e50520a6de87201c34037853850116064a39fb66637c0020a64ae3999b8d11c378000e8034208608aa,
  0x698d5c6a1432a86809e0ec0000084d00d718338160841e425dc033e4263e82884e1d80b00038167e5147d0002481544bb2521821c680970004902aa0a64ae384bb8d12e000010491bec987082d3a03c80000264c830228e1,
  0xfb808af821e0000c91a0384f0eb95408a401168fd000008daa1309a3ec0000210816c1103406a84c7d00021220d3e17f2983b0000021a0bc84188c394a04408ec18884c55053154000012f21062308d1242e4df99e0c8,
  0x272369bf33c03251ca18454b2ce4888fc1b40007130422251122911000018022ff068134d2b8836a3e48e82d3aef042291100008c530a52a00607c8fa1f60b5c41240aa8685991d6781340c8fd3ac43c2283d782e3dc6910,
  0x1a01c0c09a14c5401610310c214790d015421c6d0c10340a8298524342a80000204602405007030268530a52a00b04290310c29036af21064253e8891d8e407900d15434043888712e308801a0a01044caff71e071c69a0,
  0x86e09e39414c290b764cde8538de16e000410e80a6148881100000086e09e3941246f852220c999202f10237888800004208338de18e0bdc6a0971c4400002503e0803589e6082780005e0c8fd86d0000460245280a,
  0x9c0e4e71111c8de83003f42c4540001c03c6808880004c0901094b16e000012f221220c048a501403403b8c03008c550730bc1906d1ca13c298a809910c22437a7d1d82a80000213c7286e1112202dc7401a10213c4c899,
  0x9fa82503e2dcda11e20621842a1909c1357f91103cc4c8f0007ea2dc129b422a4708f0000042108b9111c8e044384e072c91893260901300c8c2238000013136fe0782738122e0000101f04a728620e00aa900da10c,
  0x2440000105723c200e514d1043a0720530a44440f0de600e00d004b02e47c4733323e001790ed11900907b3c0ce3209e28a55254c8f8000b815d13857000008e50c41c00b82a9b44801381c85c2187384011107e391bd080,
  0xc8470910e470221d8901d700154da04f1828440d05223e0000111103cc4c91000004478e50800ae47c911111c8e0440b12032075c002e0a6de8290480743088f80009e14c0005309e068278000042b98985e03c07472415,
  0x368150198555fe7681681903a75cd00451fa30d9e06d10e7ec7e80009c1357f93a0000083205b1a2c990605475cc90748870e07ec9a000004c4cfe01d0e0c449480000421007b043c4c4c3801d6224a00000223c47c2d884,
  0x302643209a0583398202c000008118aa0122940500d00ee300c1ca13c3e0533f62a00b04c873132001791080120280685f00ee300c0aa23c47c8188610a489138642504a49a04f2743f45500010a40d138640b6fd4051b5,
  0x4320118d5038fe44d143304964a224114a3d452800232ab452800006c284d000004bc8419094fadf0680d51187294088122c264622130a6264000025e420c4611a2485c9bf33c190d30658d43ee2640002301202806807,
  0x7da5d44d800058214818861481b4100231540240681813217c0393409e34043888712bc8419094fa2247637c1aa2fc0511a1f24a892055710df99e11d0323205293a3ae1145309b156d2c6a0905722400023f45a3d853000,
  0x50416c321282684a42793a36a6d02a0330aa7697f81903a0b4eb9a008a5486186d3f621d9e1411904f15482c0000085500901a17c038180460b08188610a0806837c1481b44c93410e13c4838036a26c4a03b28edf816000,
  0x120e00da8fb2741002713f482914189362722400004f10a40c430a40da09c7825d6f82242392a0aa4b920aff2882400001f04a19a0e81a0440ec000090140342f8077180617908c106420163f51da4788f90310c21491227,
  0x12e3c84a0000041904202307601dc6018128c990612a0530744a0000042103d8977006d47d84009c3a105087720419c7b8d1280000108610a34048326268490e53241022400000210a40c430a40da09c7825d112c102384f,
  0xd613c4b94d1043a0720521bc0bdc001b220368a70c52885140e2430780e40180300000d7c8030000083584f394c98923241021d4740de05e25c0006b0d6000358dc6081ac000020460ec03b8c0302103209409e2b993304]

set_option maxRecDepth 100000 in
private def cert2 : List Nat := [
  0x74064610990000082d8840c84a08e1221c8e0443b1203a05dc00550960b8da3c109e8310883e128001a3827206218429224c289c9a13a09e6d4da05525cbfc480000040b01d8ef1e00240500d0be01dc60180462404a1ca,
  0x580000d04c248c0c048000040342f8077180600500905811c138ef07600da38901287284005709e264a68821d03902911103c3798038002e1542582e11c25999a6741e19c0180000413c913261c8e04170816f4c4829048,
  0x1168480ab3311c1ac0000233ec104480f6fec4c730df09e06c0a10c16a3108a009254544eb845098000011ca112338358970e613c5608216a3a01505239c3781e03c000224420646fe808f10ce15c1ec8607016a45004a12,
  0x8a19e028f51f88ed1e8d6120000013046fec4c6f81416e1ec0000233ec104480f0587281e04c29a20835b8041206dc701271a0f000012400048000e81124903582f414849c733371a238358002483a0448df09a2d42a90f,
  0x7622411818108191bf8e615c37c860b50340a87d41d0540001180333ec10068077180602e83c03e240ae9ce0480f0000020ba08c0180d00ee300c03c33e1ec421ca1043a0128c4254278a6b0411237c2682604815489a1d,
  0x108191bfb131cc7880d8142181b0383812744b42513d0348201f0fa3ac1ad9006b000e8dd2a0b74c1ac000020780ec0199f6082241180d00ee300c02a394130a68820d6e010481b71c049c684c00067d8208912e13026000,
  0x4c4c0eb116662504b8003c47f02f09400040c42a27120000321280980000199f60803c0680703008c4483c07613002b2c0d6240278ac6fe5345a81a0a45441b0443bc0f0000020303107012a05d07448000004c104480f,
  0x1ac2f14b05d0000081e00333e03403818098241791080bae308f88d60803c4b9ca1045345d90910615c8d33f4143585e38e52cd81c68f5132238094051366389d9271b626400119756bac4d8003364984c80011a45046800,
  0x666079093800ac264000021d00ec480570302007205203c379c004b0aa0b81a9b02400e44c8000040f00199f01a01c0c04c12015d8200f234e317905d106424841ca23e2ec4b94d1043a0468990440950e86780a3d47e1f7,
  0x88544220000207e852800004240620e00aa0b9ff89e000008cf84c120c1007b7f6262502781d1883818884a0aa1c46609b0000082e83b07800ccf80d00e060260900aec1007b8c12e728a68821d026446a0a71ce3447012,
  0x14ce010481e03a3918008207e8400180033ec100684b0aa0b84b18639c8e5360350ac0e4508fc2a28f03e8a60000082789033ec1007b8103ce0022048074778220000042402ba0a71ce31c681e14a0350907144e179068a9,
  0x64c6d46f84d04c0682600000c03ccf80a03229e01b1b0b4000010f2088c990484f0806d426000248155090440000182d00f01467c1e00000401c0c00d00667d8203c09815c4805d08e09c7783b68e2640289b29a27827844,
  0x61900395f10a0f04390c0460180799f0140640c311624df89238064c1685d1120ba965278e21423d55185a0005149c2530ba0000104f2486d46f8401a6824098b70b4000010840c857c4283c10e4300300f0980940f85a,
  0x10c214448200f8df0af86d0e65fdc681371c824951240aa41c168291ce2640000204600c0300f33e0280c8070302103215f10a4301e08709802d88b126fc1680e124076c990484307e0f8f3b1b094168000025e442046084,
  0x4a0180799f0140649208b08c35c7a1ad0822980000200c03ccf80a1b813c128196fec989512442226c059ca6662043a8e811c5e80989b0000082782500c03ccf80a03222c2312d1e86b42089b0000080300f33e0280c903,
  0x14065bf31203ce002a0560905b44c80000400c0300f33e02803b8c03008c2d0991b80942789b29a298059ca1043a01e0da0ce31dc6b8e4128281785a000008128060322990484103422c290a600013c2304135a1040004f,
  0x1c013c548540906b45480004a0180799f014064458460823d054800004311930530a60000100601e67c050840c857c4283c10e264059227022999304f2746d44c80000c064078550960ba0197e2da158530000040180799f,
  0xe00c0300f03267c0505a7ea2642b8901545342080b394454410801d03900f3800a400c0017a06a1480000200c064548c404a8242081a116148208001322402b80601e67c0505314c2a5c080b2442a80000601e67c050a6,
  0x2240184110a40c430a40da22011b890400607c84f0a46a018042080e209291d0a4000278890061044290310c29036888046e258219f014df0100f9254155c41a923a108201250a40018219f0140700b0ea08200001018,
  0x6262440d8ea148000680f12182a40012410816824b7c05a430788874244f5bf0a70d806582094148000320550888344387075c7ec7485a00000811803030218428890403402085264c4910888710231839a0c402e5477052,
  0x14200001064109012029011409445580010e1904201902a2503640417c4049e0604a229000124108169088df058000420230302900280a33e03d8207b0580a8150000044903208404600c0c0a403e0ec548876fcc9453b04,
  0x580940f83b0f629dc09a91426805237f6f4268860ab0d82b05d1014b02709f82c000190422524a65105d0000049452b10128a96056000084100878a400000843864108071898e6218290598601561b04a05d4b293d2b0a1,
  0x2864f0302560d60000108464c100279b565802c213030c884035ba674ac809084a64a8341f02c000210c38520be08c0c12405402c1600a11a67c07b040f625109070054000011870a417c1500b2481904202300606054887,
  0x138741c084a054000010840822e8929e31a84e04d2324b24c04e0007d84dc4d00000402c4231103225036404797015260a3122000548870c822d9284a0d6c100d8911d41ac0000203221c42121082054730942181b2020be,
  0x378004000020be61c11803030148150c62181cca68d06f839829855608104cf80a1b80942220d102eb9008e9054000011870a408c018181080a9c032609e6a018042080c0cda8a901621c1601f0761ac2183e6f843048b04,
  0x1281c0360890464ac160300841000483e3ac842048ea82a054048000042100419f01ec104a06c0c8808860030021c0448232544901602503e0ee0240514027d292511eede8304157964d51fb290801480021227a0b000001,
  0x60601500833e03d8200918c4303994d40402400002054020cfb0411203c8d0230060604206412880836070218004293800280240f83b16f012029d214027c6f9541b002400002030e000a01b0c82118200f40443001b18,
  0x54000278097ea00cd4c140a2fec1180000400c0c00900c03ccf80a01008c6315b2181ccaf8090000080480601e67c0400a03208c018181081902615f016214860a910ec45bf04124901d933186361082184a0d008c00002,
  0x1e211820940de214360cf6580148187012a0240ebf50460a8263200460000104f20667c078846082503806c12a0240e8187001bc428cf0161902dbf50601082001a0ac0b4a8c1d08a2c1120b70980003208416c0c020125,
  0x25fa84c0c82102d8030304ac278520aa138289b403402c7d0566fc494160190821b04a02c0001902da1241a120290000c821c380e83f63e82b02d03241c2600033e03c423041281c03200303008c6492b03e08c0019f,
  0x16e1a035805368100269865ea0c60d01781c41c34000012fd40186b1221ac0003008452c0d4100ac244001a9096c598590c0d600001023058025fa8b733e03c423041281c03606400606198c0708acd58581d02e43182868,
  0xa2484340000040240c1f26260741580000419042009006060cf80f608250380230d0e000f01d0e87c83002b11acc99b4070460000138162402d8f84e0560e4e702b00008ccf80f108c104a0700d816c04bf50060b01281f,
  0x9c1449082b000008420097ea00c0c10310a0ad9304f350100151b508202c9482a00021481884012fd40184c056c102099f0141ac340b71a20ac00085206190420030304ac15b040821a03580009e025fa8030546a42584e,
  0xb60618cb8103c4885d06860a5241f8321344c9262502841a00030421220c320843accc0190601861b07627d06400008bee7e101dc030d0521143b9d160a05c34000006105820097ea1a01590c6320c02104024a0ac0004b,
  0x4a20ac000020063c58219f0820b01daf2012fd45b81f04a1302d8183680c8058196240785d3051a8400992374a0508190000120619217e016074d006b0000081502b058025fa8b7108344860031e21058203b5e407c1284c,
  0x1ec119931380e0759b02b0000081502c012fd45b8250982100c02b22ec4cda01e03a02d8902b0000081502c012fd45b83b03e130320840b600d82041056344860f10d012c358560900c81ca201841b047c0480a1805009f,
  0x8118030303188600912038120055054000048180460204c82a04600001084012fd4018180540adc032603c074279a80601082030324a6d47204101621d8882a00000815064108025fa803030130158050142349119f,
  0x242e046914b39411c138f01de1a5a38d84e08cc5002c0644288590e056001b029952c0c8bb0b921ab881900033648c1900000408c0181818c430b41672d2a501600000408c0181818c5342990c01215dfa8d116e1510882b,
  0x18c5340485718809427a13058000010230060606310c01289ca68731200ac0280a394488cf86001e1d01580000402411803030318a68aa23414c3990c12015dfa82a04a13c608ae4183846882b608106038290aa0cc3a99f,
  0x3000c04bf504615c480c62185351382b01067c07b041280b01500511a729998601d01590902516e900018000040ac0419f01e08c0181818c535820940e60242b82a04a13c60a0c80e114a8a11016ccc1500000408c01818,
  0xa80ccd302c00000d8200614c065c081c054fd4951a105300c1580000646cb100b0540000180614c060739a106a08c0001901e0a60181800000c278081c06944812a0120000184f0aa138289b403402c2b0350fc02000002,
  0x7ea430190d11c0154190000580b0000020580ec059ca0ea204630d001a1704d82c00000c9212a2b81f81d8007ea15c1610c064344700550580000190c0e6344608332300c8000020062a9fa8c601a5880e81714a1c468855,
  0x1a04901d8200da02c441c90b22050882c00000dbfb043740ac0202c05c4906e03b04a035088a90b20b000003004dfc15804058fd42b83218c034b13240321502b0481840ea070e013c12c1705849e940490b212c0b800057,
  0x560ac000030585344315b37419c350e81c81581683505c0ec068060560647282b00000c013f50ae0788c1072b00640b80614a010069a60aa12c1c82e41e1988a85880a0b8000710dc898170000580b00002c2062144807c,
  0x1c08883403e2fc22c1b80b442ccc348000860f8d683e0000f4131ad0d00002e0591a011c00003004dfc158530080180cbf50ae588152130160701281f16ee05201b435a4301ca222b00f41101a064000860732be0b000009,
  0x580180c80f3740c823a1304a07c348e04441a01f01a2fc22c5982206e1788c06b078de813af21185184c06e1e64c44e8320000092cb481c41b8000271e04b118827000040089df0d60000102b0a60101600603203c1281f,
  0x80182b0a60100300f0320b01904f4440c0210401d65688c2280d2129fab2c0e848423b20086e98e83a503e0b0000113d01d0003ee3441a4000020560c8818851201f0680200da84c44059064000018026fe0ac29804,
  0x29a31cadb8c71a3a0080470e80940f8221888880206807c0188c0190263941f00000400dfa85703ce000200601e06463962054059c680b0201d01281f81c39408000004825c7074000040f00100000080781b00ce0002032,
  0x60803c4a005666fcce506f62606c0308d12e07406b3680e1502b14a0580001582b0000080182b0585344315b374e303386a1c80c863b8d07c13c622221c0011c704a07807c6185e05600001003058218dd06a1c80ac19067,
  0x6a1f84311a11a2edfa85702ede0470120ceccd8ea1206c1145b8665e5016011092c85947e2483ee288498d6178a9919a3215e0f800002056028cfb0401efcc029ca6fe25037b3305837c7307b088170160000040ac0519f,
  0x585344308218c3a00685606a1f82204f08488c160000060081602b7e6014e50821d0158a68c601467c0780601a0d43f086608c001f15d1a00985a85c0880000180201467d823f300a728410e805a7382b14d18c03c0300d,
  0x4221d4e500b01c5880bb2f06a56016148052000010030e61d4609ca0fc02c160000560ac000030040ac02bf3014728cf80f00c0b1c0053064050a68861040488d8c602a034b102b0000080182b01467c078067e6014e508d,
  0x120ac0202918c0340703b22afd42b8802365880a81903a29599a110ac1201d0c205200001802374024860292480ec23b7c016154e50e00ea09508829000431fa82904a2dd20029000008018577ea1cc8600905683014848,
  0x4248282a0560900fcc30c23680d8160000040240519f60803c4a005666fcce506f11a43039a027ea15d138601d01590902516e900148000040241180405240c4807c0404901d86d016034441ca18c11c3aa1101200001802,
  0x11a728cf80f6080184a06f6660a46300d06c4a8923150fc11c5402c1be098048000040a404bf318c028cf80f00c0358209400accce506f11afd42b82c04a07c5ba233680fc1b040662c182f0360001141e95106c000cf80f,
  0x1a07482e02e0120005a82605c00001802052015f99ca012208740350ac028cf80f00c5346300d0fc2344304f08488c160000060244314d04656cdd00d0ce1a81d8e81c81581683505c0a40000901200001003012015f980a,
  0x7ea15d1382c42613c620e00081381e409058000128b74800b000002012fcc050c433e0942780f60884c2e0571148081480001202400003004024a6886052015f980a394318cf88201ec10740060ac0b41a80d0fc0b07283e,
  0x3740241590c05834023b7c05a13c620e00081382884a00c8a00d00f0321801a12182a38c2080e0580000100301284c1281f16e084130241881ace7027026bc8371cd106424a30f326210d4b2330fc2f4168000041cc86009,
  0x1c0888e90220720fc022212b001838827032df8371051e695d19930058000010577ea0b0df02b01c0250982d04a07c8a8e04446d0020392b00880d16d07a0d8000020066f81580e01213c7022209c1441806905c00001003,
  0x613cd28340620c0d4b8f272e31c68360000080182905840c3e06d110214480d00b208004a1309e2258204e0a21291401a242f401a2f679e38d7b82d00000c010090566e8161be01c0b81b0474260b41281f6f8124da0c4,
  0x2360340a9620120000182910c5340482b2b60b8dd38c01c19c350e81c80c8080c708ee343a02503e088700e3072738ac013020000018020120a41610310a2403e0201a022436b041101650984f05a6941b03072082414800,
  0xc2402334ac941a80d7f00ac00015024041062110900a40001001200c1185f254df02a85a34ad10110000121900a8000122100900001216c0800000400c0482929a218080057e6029c01ca18c67c4100f06405009006,
  0xe000140467421f43006310e2101e8070900b204a1309a01c0000f00c0101e846350e31c00c403616c7f87d71ae41c782c00003c03004608849088621707200a01b00a41d7a1a95fe0760e80709a3999e33b0ca4f197007,
  0x74000020843a4395ff81d1707f9840620d9011e594147035128a524a62b41700000c0104203d05011828ba419a739bfbff06e0e4da10201c78a0386c828395e5872499010a082d00018c43884050119d08070a284d08848,
  0x8c104202e0741885c1c802806c029075e80760eb7c5e41c8849643c4a343d14f2aaa4c1700000c0104214936872026b08092789fa86c20e0e81d000074ffc1d0008080e81d0001900100e9411708e1840d44a2949298ad,
  0x60240a810024fd48391802e2d9e08071c8300038000c018c43884050119d083d01ec100300400e0981682e09101dc000d02806cac40e00a038d2b816230743101d5e4df0849640e47894687a29e5554980700009807806,
  0xd87ec0080000605404823008089fa80709813c0405234a07c5b8310606a40696264a05c69bc13684a0070070000540901001208c023f50980a41281f16e865128450900601580706a3a00d06016c0b58240378205c03800,
  0x6620e00cb3505600001809020009fa8040165880e81760a2942c06c80a0b400010024054018091628301481a09021c7d07e002004000100240540180904a30506029034120438fa0fc004110000c80f0068f101467c0080f,
  0xc0390c044004951a50aa0bc2480100000c0390c00207c110237ea2ddff82d36846c1584b072738ac3040820581abc101a0681e96218406400800012054093f500e430008b703e089ff82305a6d0260047020ac889ce,
  0x272c10941fe01c1b208c0e03e83c008000242148180703e0810cbf516e060000100240240aa0c052060438703f601c0001001200c118072180042780834a0d0950300663a00d3f53528284386601a0b4b132536805c69801,
  0x240080080a33ec10078940e01b0033f300ecc41281f08a120e731d66a090069d21980740b90c60a01c00001002000080020240240a8030460100090310a0602780834a0d01892a0600cc742ff7ea6a44381e01a5880b8ca,
  0x1200c0384f002028cfb0401e2503808d00a1480412a1be38c1304d03401c000090200480100111a028cfb0401e2503805203e01c278057ea2dcda04009a3a00d1860621160d14a81c41c1d0170c02d20890c01000004815,
  0x36802c07162350064020d90300000801500602401012002fd5098b744a344129a57023e80f3f866e039fc808000008090017ea079c03370080700302a03201c000120120040280a33e03d820940d801c4286f19e00400012,
  0x80a1804f8a04a201c000037ea02c1696200c0640c0000200040100902a04801bf54262dc0f8251a2894040181f40685b0222366d01c9ce19405804000006fd40580e2c4cbc0b822000054090030022dc0f8252305605b039,
  0xfc814058412b20340b0000123e810849010000080120040050981f04a01c02bf3014e00cf81d608394e740e00e000018010120480101002a01dfaa1316e07c12bff0104307238110e0608d9b407273910b0402c1b05f404,
  0xc027c5025102c000008090240080801500e0588621301007c1302416e1ace722104e0500986c0e02f863c0480a1804f8a04a206000010002008090090060550980803edf0680260482dc359ce4420500986c39a7bc21860,
  0x9e058000100020080921303e01c81885040865fa8b700e0000801200200801a1303e094038080307498219f3a00580503734a01c000010120480101002a06003a1303e74982016218021109580d81c01381317c31e02405,
  0x200c04815024040013f5030108289a5702084d48340620c80f0661d04e5c008702e010b102a016072041fe0c01b0acc042183fa0281c0000580180100401c081a57020c01920906ce40108000060240d1181f406000007,
  0x3e2064303120ba9652b10402600008811000004018090200080382109c14425210034061e80fa79e1a57baf60224840a011000044f481100001c0100102c00dfa818084071f980a7006a0cf81d01e5880300d01a0000b007,
  0x2180440680834a138288690161f80c04a03e090219cd43e1ac1386c0e00520240524227c9992f4a48f85100b00001c0b0030120040a8120200080880d010694270510d202c3f01803edf06802408621ce686b04e04d010e6,
  0x352bfc0701b6262e03c00400003c03004608849078760fe7f8f11fc036c2030aff39002c058003360300580002c00c038020020340881f0106942884a03002ce800f028019c000401000003816006004048020240400a813,
  0x7ea0602884234a0d0188e85fe21c1913902f0201500600001081806000058038010040400a80d010015f980a11a37cda99f09a03c1901a008cc80200004c1401604808a3a007806008c101e82808c1f40587910e1d4e4805,
  0xc0000300f0100000199f00c0000100a0060000200100404003806112081820030680c00d2090a2e401b0020000100b0070040040181000c2258202034a1382884a4201a490ba6658c81d28030000580180701200403012,
  0x20008040060086780100001042804000018008041ba004000011d00040000100e134008000120080b00136a0040000200a008000027e6024000080121b0040000100480309401000003304]

private def cert : List Nat := cert0 ++ cert1 ++ cert2

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3.refute 11 11 2047 63 1537 58 0xdf000000000000000000001aa448000019120000000040006a912000000000000000000000064480000000000000000000000000000000d4800000052000000c480000195200000000000001952000000000000629120000000000000195200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000bbd2000006d4800001b52000006d4800000000000006d48000000000209fd3401010001400004f00000008000005f01000000010de000000080131500000323800421353008102008001558ffe0088650006cf00eb8aa4760300000fc75035000a0000fc75030804a0000040000000007ea84002000bef001a19a39950000380c0200001cb6c120880a04000dbfc8043837b5f000c8e2cafbfdf6f4f026c1b9eb7ffff25e81fdef7e67c25695a8dc6fff2bd9de5fdbd0002bd9df5fdbd000fbff01f8000000fbff01f800000024a82050000000001015a84a9e0000c100a0a5313f80000000000400000000000000000100890c8e40170024a206020000024000202025000000000e020eca60024032e2e0eda760620322000004879840000000000008879812000044e69861876000464e79a79871080e192930000010c0000afb800e4fd7b972f908cfcfefb9ffebc84fffbffffffffebffffffffffffff609533000a0154000002870e9432 _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3.cert (by decide +kernel) a hF hC
