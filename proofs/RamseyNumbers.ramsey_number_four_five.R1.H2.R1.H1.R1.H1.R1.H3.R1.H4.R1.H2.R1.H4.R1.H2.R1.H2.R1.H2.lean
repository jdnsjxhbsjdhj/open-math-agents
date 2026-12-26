import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2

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
  0x6e79604010003790100100b7a6e5b900378e500401000de402dfb7900378e500200800de801de77dde400de801de77cde40000779def7a00378e5b79deb7900378e5b79de400de3940040100396de378,
  0x140779025002378e8360900004811043797e5ef0c82300011043790782008def080000040400c240941e7141e001b9e5812048006e79604411001b8de00300c006e005dec0004001de802de5b86e000,
  0x1840000403048040081108345089c5c39d307c290db1f72c868eb200c01cc877e0001204410de5f97bc21df4000040301011048207671108c227170e07f1f2182517b7c00004009b800c23090350bdcb,
  0x44040080300469db344df37e8ea2b0d0350bc2572c5e039d9e5c0000c040d8390e1d3df80000c042188079f7c0039400c040041104b440837c0340edf422df9c507f1f184690000100b7ade4611a6f7,
  0xdb344c7c61e5c0601c0dd8dba765e317808e6086e66028a019d95bdd901c8879700003010020d035c39ce72c2de64006e00104403e5004e5c0d78f44021d9178071a76c090340d42573a268ac3ce6000,
  0xbbc340d799df2141b06e79eef001b8e500200c0401c0d72de30c808c45ce0b799000116e41000c04e537a00469db31d05c1984c6c1ba2879c2812c0dbbeef001b8e5378de402049b900f7a0079604469,
  0x346d189e78246ebbc00041b9de396048111a76cd1397bbf988521e05e1ae6629090540db7ee346de2f8c86e05076ef00396de00100f6c0d035d8399d7f7ed7a2c759e417f99000110401200c04e5f44,
  0xc80f89a2d6e826184187a61a05b98000020136c8ae290bc4712dcae600004410048030137c8506c1b9e7e5c00de410045b904b9400c04de869db2ef7e7157bc230ce2d7e861878170641a86b4686c1c,
  0xdb226098467aa2d0646187b9a00010049b90441e1004d7d799099f704c1787c1300379de80200404de396db2eb7082fe0a22e0f84e640000c04e5379008016e410de81207b6ce60541285074dca7502d,
  0x89a2b09b970180d71f9a001b8e537900b7a6e401bbc1edb39801807035ba0639989b9a099c7e600001002040120784013c4d72c327ddf509b99e6400bbc1edb397e60138af9ae60000437a6e4110481e,
  0x72c05759e417f9a001b8e5379de80200c01de0126e79604011012efe684d13c4007b6c01807037636e9ce72dd9063820c82f8a622e1073e0e287f5fcd941a0676484e211b862c439b001b8e500107b6c,
  0x481004403010010f0460638d17b8c8681c7d8360e60571426e6000bbeef0000100f94012ef07b6ce639a0d8390e37e7140d0982a766278945fbbc00010026e00100eef07b6ce684f1379be5e298b02f,
  0xde77a6e0030079400804de3960400d766ef180066eb8b01f6c72e27d20460f1ce89382e1383e639a09b9b08df6d181a0701b8761d00003db0360e628c442fe6c000437a00c04005e971439e68006e796,
  0x794e5811de40d764066eb8bdb21de622613c48130238a039e345e8ef8c0c9f287400e736ce639d0d8358a398001b9040120f0460636ce639a7d8290722a86861e74006e4120601405a1a8645ee7000,
  0xe780000c016e004009b904b7adb2ef8982313e27181d60179972c17060320bf1e8237ce74000441004b6c11450899f913798001b8de402de8016e410048066e81887438114507de1d0037800b7a6e003,
  0x7d800010020d42f72e1d00004e537900b7a005b904810bbf6c8777ee639d1183ce784a729d40c80f8b5ba1841886816071f67d8000441004b7a00c0101378e5b6c7e5f509b3f715c21804ee0a24e0f84,
  0xe8000e5768da000011b8e537900b7a00411048036e4207141fd141e01807035ba78f110721d8ee02c30610640bc1f9f001f67d80000c01e51b8011f607820df4220db7e714070341f767118763b8e05e,
  0xc30170640584dcee800a7027e03c09c29bf09c1ad1e7e001b8de402de80100f960177c185f6bbdbac4c601b5e2e867e461099725d9609f9f8009e67e3627e0014644d559a3a10000100dd978c6002713,
  0x92cf554800de394e5a5c33d09a07a000378e5151549129667c33d52000046e00100f9f081d30ddc507c1e9fa1d015d67905e9f800004126e5b8040040479400f7900b7c185d30fb0ebbc59717457da02,
  0x47796e003040120137a00778e5368e55b9e5b9f081d30ddc507f0ebbc59d141e7d83e9fa348ec430be1dbc9f30140e06016759e478e127f7181806c021cd6ed52e811845a8133f494791f2929f5f64a,
  0xd240f37c19514e6392f5d1e8e028e56ee92488dda52865c7a100369da395dad6258d57562e2da800da395da76ada400da395da7690039400d5152e34380db28a717927c1b67e003969ee594263400002,
  0x37ca496dbac4c181b6121b4000040304b78e5368e55b9e59f6bbdd679060c8ba1a04cf380a42a7499ed1e47d45a7e895b8a900396de402da3956e7946e011de37a0041d09d182ad1a4249e25dbac8e5a,
  0x2ad09278976eb23d265503c19398e48228e1817ec8a920751abd7479680a37545738a45c6943bd03ccf30ad8fc585055aae31b40040d68b0503002863bf29ca16829000de394de402de8016e410048cf,
  0x1ce5585d0b25c0000c04004207141f8ed52c4635e7f0ebbc59d167ee806d1b40000f96de402005b96e378de81204404e5368e54207141f8ed528d79f74f6a09f110df0ebbc59d141e7d8a90146da0518,
  0xde402de8016e410e501204796de00400c20c386e848186e80f7142707c59d141e51497a066533c60d7722d701dd66f5d5c0e02b56739e253c7395497001b9e5b7800c1205c20d1509d775cd6757d59e2,
  0x6e779009d6014970601cd1f2502dbe6fc1b25c00de9b9c8e08064970000101003041b9e539604952083118d79f74c377141fc3aef167458ee7e1b46e8481725e34382819c509532581ce5585d0b1b400,
  0xdf1d8c38071803ac40a4001b800c011b76c7daef8ae290d61d8b005181d601400db36edc09700001010036e1f6bbc20d15c5e7dd30dd528d4271b461df0971805e789e402c05d1f480746d00003005b8,
  0x5e179bd0aca40004a1785c006e41705c000481084a120000400794040036e4129ea81761d97586e034d8849e205c7385e6f42a7e00394de0cf99400de1b83355200368e5749dc4a90000100db801086,
  0xa067a9f860dbb7001b71e7c188486ec3ba00eba100004c43a00000400f0ec38006e418060000077a00b796eb9f001b801f71001b801806001e2790d8dc00000de47900000de2788001b07384b29db800,
  0xe8371e84001b76c1385308e2ddf40086a2005e2000001de803beafa00003d17450001edf46d002ef1b497014a42a7a1e8a1a880170140004a208800004a1a86800e5909e88001b4972a55299405bbca4,
  0x7630e18371df7a0e940000403011d879c5e760000040400dd8e90000146ddb1f68ae2908c2f122ebe8c26dc79de74000080472fa30000100b7ade6ebbac000146ddb1f6bbf45bea2018061df62c21b7c,
  0x7e8337e800de410045ef7bc0004810045f97e400db04d1122614c00bbc051b4972a66554ba1e8b9de96819ea7edbb7018006dc79f0601c8486ec3ba0138537e80500010045fa7e800e9486e9400187a4,
  0x972a76ce777c20006d8e28e7f650601cd9219e9800e5b64d9000de363d8c00e59b9423a5000057d86ddb0972a45308df97bdfa8ac338b79d187a10015299620e8a819e81cdbb9f01b70e74007e5ef,
  0x54a65ea7aaeae92eb000de0e5eac00de1b8393aa00394de0e6ea400de0ce33800005c4710000421384c006e419064000481180a020036c8b7110c7a800003c471100002731cc0000378de300394037a7,
  0xe7de30df650622773348d9219e8a82ea1551443e9ee0206613c1c0b369c47494533bac2f57b91e45494bd0036c1822425ca954a65eb4f463a94a4e472f4bd003943d0f4002925bd7ea1a4c2f7ad000ce,
  0xde011de40225ca9dcb733911e398cf9e8cd4236cbbc60dd375dd98e22945a4a2689ce513c3abc8320be3b22800a277763800e84050d022db1f68a7a625ca9e9453bbc6121b7c203a401b71e9f638a060,
  0xe7de389dccd2018e70d8849c4393437486e0a14509c2d064cea08e5d19553992a4217f5ee898ffad2c805001b94a10800247915253980004b183940000f0c39000e58972a50947c8a22800e51b9e59b8,
  0xd2291f0721ee22e905ce5c06dc7a7e7c8abadcc0b02a0e8bdd141c36000047212f400ea02e2280001405002ef7d805e84220d36c25c538a4a9997a5548bd883a2a067a9fb6e1808adc22801b71e9c37,
  0xe8dd9177a822832888728a439e6e3b179f60000100dd9764000d4370ea38d14e43978d0b02a019094a39f6381c714000460563800e5b8c4a000de38b424000100374ce50000101003714e40036c01438,
  0x8869c387a1a400014d8715f68e371e9e1de8dd9ea05d360007d8d87176c0177e8662c8ae1ddedd67905f8e00000403759d60007be5fa4172190036c015f6dfa291ef97e905c7d800361c5db005dc7a7,
  0xc4328b5f81841987a38000120461e87800041f87e0003921f099f77b8320a311397a787c00de4107b9ee00012041f77dc001b76c08df9c462b12ba73961f00017060d87d8000461f36000014d807820,
  0x1e87b7da1f8e1f904df709a2b914521762d87c000077acfe45000051ec7a7d8698e24508c3209aeb8e0000147b1e8691b76c8ac548b4611761ebe8197ee09072450037a82609000107edfb0006ddb1ee,
  0x1b76c7e5ef140338ae2d1f27e0004d08e47000691b76c0161fe930e1745cdf6471cb97dc7a7e8c2dea02f88a1f0006d7da3808f9904c4bdc43272a4700004009ca72800db22b8b4528e0001a46ddb005,
  0x5c20fa41f00005c187da08170690000501400014691b76c87e479f8441f22b141f705c187da08170050037a822080036c1f2198b406dc7a7c47a8bbc527307c0002a139c6bbc0000403719c600247,
  0xb79045c07000000f0ac2800de8107a9ea0006ddb0057d9f77b9f80cc198786121dd81a081d8e0d8ab64d970c0006ddb0051a5f77b9f80cc191f21e1848776068207638362ad936587c00de4118360d,
  0x87c00005c771c0025ca954a65db00520c851f22713aefd17a7e89d879e7adbb180000400de779c001b76c0161fc30831d885e92270a84ebbdeac2ba7065d885f9c0579f70009039e187c00011e178400,
  0x87df97bc33141fa1b76cc5718c322910b150036ce5c6c01ba7e7dc7070286f62a0646187b1800001de8036f5bd0001004715c54001b76c1121fc639701ba7e7c187ddee7e0500cc1971e1e0a0612022a,
  0x7e5fa1431520c762147c5539ddf068dc5de87c0000804779de000972a7a59976c8a62cc61d8883a2076819ea1b8615442a775500004a188600004a1b86c0001406dc79f77c1c1a220c6000009df77c00,
  0x86c1ac840004744c60001b40520c762147cc3b157e5ef7eb210cf18551d812a207501ccff9f55000e500fcfc00011d4750001b4972a76c7e5ef7e8330b79d88c61c84001383f8cb150006d25ca90161f,
  0xe500c03000553181b4972a4ce7ea650174321e1e8827f06ba20721b9eb9f20b7001b43001f97bc337e9541b76c017a4c382dc870f88f3f1d39f8f79c0a1e9d0c00de8107a5e900004c3f0f0006118a1e,
  0x641587a1c2070c000118721c0006ddb0057e5ef7e833d0f440a2453905d0b6237a5c2e4f72dcf4300378e477300396e4b7200004005c270800db1d4e7c1cd16fa0b45d88e2a1d3440033f031d475000,
  0xe5c130c84b7284b0002301b71e7f990630c0006ddb21f5530ce5c06dc7a7e7c18d0eefe8f44099f77e0330a019878612022a87c00391ea71c2d0679a878152021cd100087d540170c7db430983b7a9e9,
  0xe8c1f714250004b0177e87e3a0d02f096eb728810a30c87c0004811c7f0c0004bdf8050784d13f6c8a62c87482dede487c0021c6e8506e000120401185214003a372b715500012c4b0021f08e475530c,
  0x13c40db21d73a221907287e390204f00002de6fc8e40000b79046fe87c00011ce7380012c0587f710941e13440db21d88a291d0368a0250004b094380d23a0940087f7112c050961d2063a8e4390c8e4,
  0x13c0012c0509797d8c4fbf0220d051c30801a23783765d9025000250146ebf30e082fc00025e5f7112e1d13f1801b9f06005db1c5e8c320bb0c73a221a0081ca39bf0000979701b9f0637112c050784d,
  0xbf000e50f13c400150308ee3700003741d00004b0142520c76217a415637c38200ea24e802e0fb71728250002501483e90551f07612c38088341345188a298082e0f81713e281a06c84a3700002de740,
  0xe5b5f9180001b9f0b7450721e067a725ca9db0258b03c89dd08def602dd67945d33a468dc00018972a5529976c094058ab4702de5eb2fc904e861e92908ed918006e0e83a00091a413ba41000f43c646,
  0x5536c0170e3948321c6e01b7187b1f20b408a22a0c3430036c0148218a2875b60bfa46d0000db1df89064c7c0012dc55536c0142dc38e520c871ba1e8dc828a030d822a91862bf9d68dc00de35ebf800,
  0x87a46d7800db0051907683764d8f9779de48a487bfb6087a46d0c00db07420a24d000012dc5db00555237d0c390c744d022c89076e5c6edc7a08dc00184052174087b400036c88e2a1d3440023712dc5,
  0x731c7d90180b428d170e070871ba1ec323b8b0190ec3020af67421c8840b175d61b800046218840004b1b87000db005d03438922221760d7806dc763733640c21c88e4618afe758620000579de421efe,
  0x1b80012c05db1c58dc36d94621b8831d8851f30ec562ce802d758a4def71062127906c1b800de4117cdd60023712c367176c0146ee5e2c8a482d835e1b8008df6512c3671462db02501406dc7a7d8f9f,
  0x44a1701400df068dc5de188001b84b0d022db0388a405e5f63094801a22883765d90250006e12c3408b6c0e229e5fa70182571f718506c8a037d9428730628ec2d094000146e07820c38e420c8707f0c,
  0x6076000047806e00004005d51880054a6584a71ca44b000120421009400014050000512c6e0e0220d36c25e292a665e9552094831d8851f3a488862883a2a067adbb708a28201b710dd50e7f489e39c,
  0x75de000002de6f075c00005d775400014752136c88a2488c4971c0000402deb79bddc5000051d48425ca9db0881bc2512c7b1d87c2175288a2488c4929000e5b5121400de3501f0001886e1733f84b9f,
  0x46017cc00290051d484db069172457146219c7c71f52216178601a782291043c0f5e4d1f3f7540b73dd7e9c2e741e00000373dcf0002b0b1f7df838dc7a0790007140519f6091afe7573f0274710c30,
  0x804000077a00dbc6f000db0431262715000290051d484db229888410f03d89e25d9f6615041002011521087017150008041706210e7c507520100012c7a100021b87050394e4d8c2ad91f36381a80400,
  0xbbdbc7e81d84000780411203501484150a41d76c05c1885f9f0320f1f085d4a2319dde8077b6f01d7e9fbbbc1b029c083c000639f0333f05c75211e11bb7b19dbc8041d7e9fbbbc1b039c083c00de60f,
  0x86e207e81a076176f237dede0000051d484785de1f067215c7d4a3700026138e48800078041014752136c89c351220f86f427e01906e178439f059bcdede17787c19c8571f528400003009701e103b7b,
  0x291e020c7a1045489e26120410008415075db04283c35122208ae2d7e5fa12867751dfe7f7b0601c86dbc068540036c8922c0f20f000a4014752136c841e08922c0f1e00021078041108051d4840d60f,
  0x185c7db0831ea260b8400f8487be288a77e17806e9dda84000005da76800d48752106f21880774687805c18a061f08578000de81081a060036c89a250f9e0001de293717740001002774a4000052136c,
  0x842278b0691707a0f645715e41a22d0b84008d540e1e000041184052136c84225120498b468205de29371840001046171f6c8a43d8a08117b8d9142a0b22d0b8237cb7e4a10989400de4117c9f200041,
  0x36c014841046171de00ee101206f2020f8b44309e45bac5c0ce0205c1984c410036c0b83ebae2a09e0f0004101484841e0185c70f075db20f8a62b12048000831a0817761000041185c701484db1e0,
  0x7f800de5f17c400db0052206f105e8850688b4481dc431182788aeb0ec2d82e150641c7b5ed0037a7b5ed00001de803bba1500011c760b003790401182de80033f031c778000011e871c000401185448,
  0x1bc418508021888780481df6c88a2310c308963b000051bc4185080218887839f1201c061e81a077db22d7b6250c237889ed000330b5fe8dc00e7c1c062eb7b82c0adf17f81a0e5bc7337b89400049fe,
  0xf77e8a9f04278d4a23b003797c1f0001ee0d035e8df1dec1a075bc8ec007b4417d9eebaf6c8942c031f1df81a076296f034defa383c00104052206f8504821880781ed8ec2e1003e83e3c895ed00005,
  0x1a2ee001ed105f6016eb8ec481c2ee7baf00b02a2f63b0036c8b03d0e154bc00009c3b2f6ee001ed1076c8ec3b0f318a05ef8a41c0d035e8f7b039bc6f4198ec0004720a04007b4417db6c7ba0f8ee29,
  0x54a657fe2c0f77e0e0828a9d4e9f477400b794ceeb2fc904e861e92908ed20800db23b0ba2d1043ddfa2adc482207488781a208008ec2d0b9ed105f6db0350aa2982cbddf819019ffe7c1c7fc00851e8,
  0x11c1a0b00012802000023b0b42e7b441db22d208e471ba77fe1e065ea0e0348a4820006821c81291ff0036c8ec2e8b5ed105f6209f77e0280662a8788120800db23b0ba2d106ee014700b5ed25ca9,
  0x7b6290f6282044187806dc5df01463e9c2e0b5d025ca9994ceeb27f44a78525253a2414940025ca9eb0ce54a653c587a4a423b641000972a7a59112449653a3175494006e524490007b4417960b02de5,
  0xbb8e42f4700722c0a62a39481e9e1e6f419208008ec2d0b9ed105f6db005208300ce378a5f70f438dfa2839006dc7a70b39f74200070161207077c637940849641d185e0661e208000077abe2410036c,
  0x9976c796231907413e1f8360e33a7f52a6d9b1138dc00de41183a0e0036c10c30125ee8b37e79400106ee01470209eddb006dc71f77c6388a2312525001ed1076c0163b0b82d2083b0f229a062b10843,
  0x7b4417db6c0162988b7e18c4f495f77e44604e2d04c00db0330ca2d49400209ed1076c496378a622df8641d20d83a3b051f519000048107d5f50036c8a62812a3b001257fc41bb8051c0827b5f625ca9,
  0x7e046118007b4410141301b71190637a1df1c01300013dc406190827b4417db6c88a238dc43127a37b9cc0e06400064209ed105f6db00504e3713c6388c437960f1c04804c00db0300be2d8dc0019082,
  0xdf83d7d48200013014671061f03861878196f5ed83816dc44fdb02e0bc328a5f5df86400013014677145d7b4417d8612261b87a1f25ca933a659fd129f3218e41913f6c77c0c3666d52a29df9fae65fb,
  0x33a1b8e67f448089f046038646f67805899d066d5241300013014677145d7b4417d8612261b87a1f25ca933a659fd129f3210660e13f6cdc40e6f416193461d0820c1517ee270d464001eddb2298a23b,
  0x6f77104c6d08820394e40a77edec1f11a338d81d0b95109f0dbdb3f1740004b2211800dc4131b77e080223901f07b18c323a039ff0bf4610400014972a665105ed7d8131848919e1e13dc587e0e0645d,
  0x7145e13c41173711921004c6ddfb7b080223901f07b0d80b3f02417c20820b81ac708909ddb00011bd48900379830820004f105c51737104c6ddfb7b1761017b461902e0bf0dc200917400009db19000,
  0xdec20088e407c1ec3602cfc1abd889039e50004f105c51737104c6d08820394e40a77edec1f0785d039e511a3654427c3602cfc1a2245d0005d0384f105c51737104c6ddfa1076c2f54723c701879400,
  0xd18640b82f023081900013c2f52b239ae6a06115209fb00002de6fd7e0001744f105c51737104c6d08820394e40a77b07c1e11a338d82e09de552a6b44a176f0160779fcfef62240e7b400dc4131b77e,
  0x9d6657b40004d445265576c0013c417145cdc4131b77edec618406476c300bf25c8c18070826f01a19000038641900013c417145cdc4131b77e175ed8405e7e1fb76c0e1905d001c51704fdc77b8405e,
  0x5a9665aeca17400e5768b7e280016859ebd8880057161576ac5700004c6d7ee5cea89e6a34b5795d8320f00395a960c000131b4056a1aa5a2d36a000e5768d25fb001b834cd30015f5815bab55b00255,
  0xaf62259a28208007146d08820394e40a77e07c1e11b2418418070bd2085c190007144fdc4131b422080e53902907c051045a1705d190468ce360b827da9e576ded5414f9a95b9acd39a60f50d5c88a28,
  0x5294b5455c9aca24690b4b6285a9384e6d1174004b55f4bab24b4005a16c59ec942c0013ddb17419dedbc04c1e0806d088e407e02717713942917a1e7b6171715042e36da94f9ad5b34e695720f6a143,
  0xfb4610c006f5bc0652e0037104c6ddfb7b0780521070c62811200e071bd6f019208000145d210707a05d001c513f7104c6d08820394e40a77b07c1e17419809bc0c06406f0417a1e85c558cc5c20a36,
  0x9f25a9963b0015144a7c96a658a40004211844000641757f461703ec0f410221e00001deafb57c001740519f7104c6ddf822080e5dece407c1ec630c8ea817d80e1a12e070162f4430c1d702300d0419,
  0x7fce407c291740519c82118838c81c844579070117236daa297b55053e3b34d1a378e36a25883e6c000130806d088e401665e9543a0da8911b1b42cf419a80039441906002c4b193b910006e53b4ec00,
  0xc05d0021a80000e05843dc4131b422080e587883390291740519c828c83e7fc1f1181c84457dee6c021d009f6ad1f3f7545c8a5ed540d553e3b34d1a38da89620f6a0000381610f7104c6d088203961e,
  0x369dae7f0013f69141b367c001b944110000130806d088e47b4d69726650e6c00002de411bca1e000160701910c5d0146720b7104c6d08820394e40a77edec1f03a1e20dff8c8460f9a8c35e5cfc27,
  0xf8466a01e8781c05c4315f7b8705c1e86275409cfdd02266c441129dd49358d797d43e8a7c56564a967c002c6b1d3d41da6b36a5001b94f53d0025e9a143590009fd6359158566a556400e5768b9ea5,
  0x9f0006a01307a1e0701910c5d0146720857dc46d08820394e40a77b07c468cc3e9f02779747cfdd5172297b5db5414f56e3b34d5c42e285a9665aeca79400dc4131b422080e5390291740519c8207e33,
  0x20857dc4131b422080e539029dfb7b07c1e070166a21e794689f30dcfc89c1f0109c09803421707aa96ac35cd6591a80027795fa5ab0001740515c130806d088e438912590d69566350ea5000300bf25,
  0x524d735a5f54943e8a09691a6b1da8002bdafcff824006e0ff3fc006a39fcfc5d0146720b7104c6d08820394e40a77ec901dd1c27079d60c01905c43def238243e17308d0809794000641710c5d01467,
  0x39265e955250d447f6bdaf9a97f40069566b3ac36a5fd000127f5e50001710c5d0146720857dc4131b422080e539029df81f079a8e7f2475b3f0774709d59794837fe321ba1c0f809171d09b11044a77,
  0x524d73595b9655250e0959aa541cc53e2ad8a11130ac5ac94230800e5768b82b200107316ad8a0c23e0feac0f8001b83e0f800395da2e1ab400b06c83fea50000519c5704dfd95a554466c000201b422,
  0x1b94c130001b840100002bdaf9a9aa40054ba54451b825a459a4422cc53e00031542ac9314dab3aa58f31400b14c6ac9314dab3ced8f3140003b71700141b422080e53902907c1a7941e87b6a5414f,
  0xaa5a569166acd2b50ac127ac62fdb0276cf2fc00b1ac74ed078a2ad2fd313fab02fc00d3f2b3f570d3ac1003943f4fd0013d5093cb5d42001264ad08a812b00169401a9ab6d731a284c131ad7392fab3,
  0xdaa22e96a99b16653d5b57228308006a0196f40e04c1e87b71700201b4223901f05dfe3976a09c431740519c8215c29dfb3fd1f0f068831e846c9213051e59b15053d493095b9045e96265e955250cf8,
  0x9ddc79d8e322c00068130806d088e407f71394291186805c19172131794354944daa22e940519c57309c7a0d1146ce3b16ac4f54faf95b22c8b003a5691669108b278c522c0004c201b4223914354944,
  0x170130806d088e4dc4e5da8270640519c570a41f9955250d448888b9f3197fc468a6755414f56d5c8a16a5996bb288b003a5170130806d088e4dc4e5da81905c0519c2907c1a119e51a05e84c8b541fd,
  0x9725f958a322c000146715e589765b27cc5000bfe7da8065bd03b7170014dec131b77e079d27561e080223901f05dfe10c5d014672088b1702715ce50a67c847197fc468a5ed5414f9623b83cd330800,
  0x130806d088e407c4685e360741609f47e7f3f308000077abe4bf000431740519c8215f7104c6d08820394e40a77edec1f07817065a87f9bd039c0878bfe7dd5748141708b3081a119e5178c544d50,
  0x8a16a5996bb29fd003a57f6769dce36a000e7f24cfc1dd1d310000519c574acc54ac0004c201b422390293f9075412b8c8834ac002689b9792b0025695ca341c009565c268fe000160572475a7c074f8,
  0x1a05ec10f8c012b6a20f0c13185c1c10c004c7190603ec720006e170021e75808061d783c000806d088e450d521a37139429df81e09f6a4c41cd1e11c673f0fb1203a1e512226a15053dfd6a00056d5c,
  0xcfc86c3c5d003790420a10c00dc4131b77edec20088e407c1e014431d463c630c8e9e813dc50385e1c0410c12e7e01b190410037104c6d08820394e40a77edec1f07805174672084322e026f0bf170c2,
  0xdedbc4b81a03b477033f0539f30800dec86200687839f060646f12e0640e84c82c605c22c00de81081c820001c05a1119000104051dc6f2237104c6d08820394e40a77b715e81708410c17061bce7cc2,
  0x25d069b557b507174000806d088e49955250d449bcd735a09a95a669800042163e000104051dc6f2237104c6d08820394e40a41f0785d22e14094c22104617400308c2000c20581de7f47cfcc200371,
  0x954dc1740004c1e01771104881bc77174862008b290410005ddc4131b422080e53915909c41014771bc880a77edec1f07a1409484168468ce360f87b17076714bf1f20f05c19068857f8f8d4c16d539f,
  0x8f43c0a76a733a0213187a04815c5d997a554943339449cd1b1d9a55988b9f550b3ac3b08c717400444dc6f08b002beafd3d1d800175bc1d95095a554445d0025d96d111d800175509765b3705d00256,
  0xe50e0380005465a964a2564004763b43cc70005d0146f850842204104c201b4223901f07818192121efa00d429808e5067a76f4bf000051bc88104130806d088e407c1e218807839f060647f8278c70f,
  0xc50c780a6095959380915414f9755b9c4d281d685b167b2a0a6bd6b55e1685cf7174006e0f73dc00da6e9dae1700395da33485800e5768cca0a001a66a1af81c00da2bb6a000da2ba698006e0d234800,
  0x781fc300521236107a30db131695053d498ec7b258bf001fd42c9600152258d29707b0004104c201b4223901f078052206f176142105a2ff9fcfc0c3977e0a5d6e80468cc2e1ec838d84b84827d1c1a,
  0xc30052105d107138cc3c3dc0004c1e0806d088e407f0c0145a2105d104360a713e8fa011a338db3f09f6ad1c1a076026f0bf7b6563414ae954312ea959ac3b01a912c006e0d03400004c201b42239029,
  0x14b44924e93d8985c001b422082539528b2d0b4001fbe411e47e9f85800e591f47c00e59b94791e003a545a5c7f4006e5164580004c1e0806d088e407f0c0145a7b676441af00013078201b4223901f,
  0x806d088e407c1e336502a0f0a50cf003946e37833ccda48cd0001e0806d088e407e02490b9940b9000130780585d44939895d6485d400078201b4223901f80a5393d249380004c1e0806d088e407e02,
  0xc3005168841744112ce501ba74279f77c188721b09cf70d6028c0190683c6f74763b0d4a00bc0c837863de3b8f6bcd453e3b52112469fd85975538cf12c0099413014f13a187a40b933d892be8933c00,
  0x3901fc3005168847b51295e78995480005d10413078201b4223901fc3005211df030e50a636daa337788313c5a2fded52d59529519a7a550ea959ac3b01a94900000b79bfccf00013078201b4223901f,
  0xda9c513c5a8ed127b5fd76d5056e6a5e16e4c1fb97259ea7ab37c9da49300039437cdf000201b4223914333aa96bf4a599a9645304c000ac8c68a130ad73956130003285bd71a4daf00013078201b422,
  0x3180012c0519c5d10413078201b4223901fc308477c0c394298da3333c5a5214f8ed301ed300004b0146704c1e0806d088e407f0c2104133c1a175df030e50a63609f3f2241977883dfa330fb2305e12,
  0x8ed121edfd2cdfb97259ea7aaeacdf2769212c000146721041779c504c201b4223914333aa9319af3a57a5e69fa828b279712ce882cc006e0e93a400030131b422080e5014ff5a5aa6a6d7910c627ac5,
  0x1fbeaba90145a2104104c1e77ddecfc8322659eac9da48b300013078201b4223901fc3005168841744112c6713ddf33ddecfc0c20ce5df8298ce360f827da924808170641a5213084b232255053d49,
  0x6c83d1807002446a9a4af4c6001892be892bc0004c1e0806d088e407e0205f0c0148486d488c21c53c5a8ec4b2b112068270645d970fe2b65b2cc67d1f3fe7cf77f4293958ee9d096f52885b8ee3cb3,
  0x53c1a09f0c01467d1f3f3dc293958e455753c4e8a40b92bccd33a1e524c69fd625955701c0d00369de77a00768e5403045b8e5002010752134703dbadaee42f95ab896374e0501c0d051cbd2310c642e,
  0x88e407e0205f0c0148486d488c21c53c5a8ec4b23cac4481a09e12174412cfa50344f715df77949cfdd4d1f6a5415b912a96a9b559ab26459ecdeaa6580d003a599413078201b4223901f8091252230,
  0x806d088e407f0c0145a2105d1044b03435493a311a338d8f719c30cfdd4d1cbf475ed8ec9f0340004c1e0806d088e407f0c0145a2105d106028c0178721b0f14853e3b0354e1ef130340004c1e0806d,
  0x808196f5d4e7c1c639492421e85bac50d759112649d3f5047b1ec00da2db1ec0004c201b42239029397a70d41e07e02065bd0b1d4e7c1c0167f5896555c0701c00741d70b84b00002de5bf03c0004c1e,
  0x714678f78e16b8f5249087a1633a655d4f13a292a418120c0004c6d089d4e7c05169fd1ee1720f905487b000131b422080e5e9c1e3901f808196f40585f9050fa231883000131b422080e5e9c1e3901f,
  0x65bd0b1d4e7c1c639094a05c714678f78e16b8f57f0f440dc342173c4e8e412761e65a658133650274f0a50900007a104131b42201484e802039029397a70d41e07e02065bd0b1d4e7c1c639094a05c,
  0xc30841680d1a45c1e9c518ba019c350a42c80a30395d4c3e3d067a74279f755bd02c640700f639484a0d4e3b8f12d4f01c7b440d020d12240070007a104131b42201484e802039029397a70d41e07e02,
  0x19f468746700007014848401905c130806d088e409c6117406e9f9f6f55f0581c17319d1f030f00bc3467000071845d104130806d088e43977e0a748c4c1acff47034001744104c201b4223901f07805,
  0x1b43501c5d104055494b2a47b970fe9554d34a5be7f131790c1c20620c0025f6ddbc7b00007174130806d088e407c1e808678e824df85e20406e9dda1a400064130806d088e409c071040521210037a7,
  0x806d088e4e9543aa566b0ec06a4b30004104c6d08ba001c871845d07806e9f137683617a3c2bc0004c201b4223902701c6107805064672f5112407003406e9f9f6f41c19c009c2ee9ce742749000013,
  0x19c5d360130806d088e409c1e01c612f41c6f31807e020d441e8d4a5450b5721de805b21caf3977edab13cff14028db738965414641fac2ccb998a722f8efa46865b4af001b839cbe00395da33d2e400,
  0x62253928ec31800e9cdbdf9bc4c4642fc0019c13078201b4223901f80835107a35295142d5c8742701c6117405c60d82f41c6f0af1c1e8bb89015cdc46f1436e725925e50fac2e4be3be91a196d2bc00,
  0x56665d23a35295142d5c874271845d9c8a22ff46c501bcff9fc4c64df83c0d9bc638dc9c09d2d7aa2f8b92fc0004c6d0884173805213a0d20203901f3192c3d299932922d4b5000131b42208005a4d89,
  0x952526209d0006d08820ea51ea3a903b253950ae2c2842c000ea8be2e4d00004104c6d0d74808ba301c611741e9f34706f3f63b130d8c6000af01484104131b42219c1e080e407e020d7a01e8078405a,
  0xa50b592a543b0b5001b94a4b5000a22bc052104104c6d08867078203901f80835e807a01e101695950e65d23a35295142d5c874271845d36f46c501bcfcdcc4f7e0f0367398e340b5274b02e4f0a3cec,
  0x31c0a95028a0fa3ecb5aad3c560d036000e5768b94d000395da2e62d4000806d088e4da8962cd502d000340130806d088e409c4107f7e0f036e9dced1b14370b54b0f43c24c2e4ec478b02d0d42c000,
  0x3902701c611744107c1e0146780a1d0d551e8d4a5710b2bc8416a10d23a01e959997a550cbf3181d6f09d2c313cfc0c75314da8b47380a7001bc8cd844d1b359422d5363e8e7ac467001b94d4e70000a,
  0x2bcb03fa5b2d4000806d088e499543510b0d39a1695b3af8b00019067594a9cb0000f43c58c950af0006920c6704c201b4223902701c611741e014841c3182f5e82405746e80970ce2740004c201b422,
  0x31800e510431800cfc07184130806d088e409f0f16dd41a48319c35107a31765c3fa55264d6739db258bf0006920c6704c6d0d422107a3874203902701c611779f277a0c4ddf16f7e0d9fde9f147685e]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0x107a351020390277536acfc071870f20ce97389653ca12ce703c0002d4bf04c201b42239143e973f09c691061d01c61c530f20c670d7a307809028d6c62631e8b0360e900002770d8000c63ff30cbcbe,
  0x3c8e9000b5030130806d088e409c0d104690d748cfc0718747075bc2fd43e8d4420dd4daa22e9665c3c6731ac53a4f07395098cb3178b09c1e87e0a11e8f1318009ae6a454f1000b52fc131a46d0d422,
  0x1c61c530f20c67310ffaf4f1b00d62649a738962680004c6d08841e8d01599ce3c4003c0e9ea6223c4f23f4f3cf15c264a1b0a70312a931000e51053cc00da2da3c800e5768cf8f1003943ccf000394,
  0xa040d000b52fc130806d088e450c690d441e8d4420c277536a88b3f01c61d1c0c19c5dd200d075bc318e926ac5998ff5c288ca0be034002d4bf04c691b43508841e8d44080e450fa5994277536acfe1d,
  0xa040cdf8690000d01c61174130806d088e407c1e014841c1f67f864e7e810337e1a00021c811a1dd210707a06700007104131b4221a435035ff21c06e839f2740d0005d04c6d078052d40cdf80d2109d,
  0x145a1a05d9725f4488700083e94b020c000806d088e4ea58c5c1767efa550d44a14830000701467034611744104c201b4223901f079f67f869070bd0b3a30c2020923a0645edf95fe9c810006d07b9f,
  0xe7c18035fe0581cc642e8785d7688117342020411a302179df3148744c8700006e7c1804c201b4223901f035fe073a71740701467768811705e1046877c6107ba3e820006e7c808833148744c9a00081,
  0x1740519dda2045cd085e07b1a268350b2028f747c64af067460ba1e21cce274cd3a17a9388700081034130806d088e407c05624ed9349d0009a04c6d0d41e080223901f8081901c0519fa7d182c18406,
  0xcff0b025ce0f89a05c18c8e0806c5e7e12b20c07000201b4223901f079fec701d0674780830268001a05d104130806d088e4018870d829c4c8700006e7c1804c201b4223901f035fe0581c01c61193a7,
  0x6f067875dfcff141580d9725e36c0d00007014637147504c1e0806d088e407f0c178770904f0c0612f60d1586946d139740d0004104c201b42239005174071840d19c68204873977e0a7a3e8348c4c7a,
  0x18c77c630c7d84f715e818467178707742477ccf874350c33f2f5d4c501d029fe73b6a03552510ce2d0b39b4990140001c0518dc51d413078201b4223901fc305e1dc2413c30184bd7a070104cf0741a,
  0x12c00014781e80019f0ee80841a0481c0000147f1a0001585de8067000051ac5d000051a85600378e20410000703413778240000519413000051f40d000051f8070000504c1e0806d088e407c4101c75,
  0x147926400049fc21c0001b9f0581c063a70d03519c701e80d10de3204638440d0000519881003a01c06801c208dc7000006e7c1803c1b067a70b42e12c270983c638290a2020d0671c07a03612c4886,
  0xbac2d0b9c62c00001b9f070180909d7e8262bdd7274000146ddb1f70c925898792bc0001b9f0600f06c9d75c267c8290d9cc2740001b9f0600f06c190581c12c0d21c33084287cc26d08994974427400,
  0x1e080222f4e419c2c2fc000178a2d400e5b892d00001b9f063a7c0d5f17099d189d2d1d709c262f49d0027c0b83221cb4002eb2c27c2cc9d00006e7c16e9c19276eb2c0b37a40d03400de9eb2cc00,
  0x495fe21c312d623e10c5002027cc28310006f419854b008031db1258de2321f842d4bf00396e0cb500378e08b400081264683609d00006e7c18e9f7b09041070160370357c99170f8274b42d46d2fc41,
  0x8f084314d49751b4765f3340095e56474c50009de9dbd01b9f0600f06c1912c701c000e7c18090c50c0340d63719c70078201207a63b458483621086c4c70000c43141e0982d495fe318003101e09b6c,
  0xb09663e8005414953c963dc00e50e1384003a007174682106315c90548f19825617d0d818f2000909754c3c400e82313a0633b400175c57a0603a00007806e7c18e9c7a10e1218c5721b127683620c5e,
  0x15b41d0c44000e56a1430004110541d0700395a91070000566d050000566104000fe5990140800da2b640400015a33f8003554fa70fb3f69935400015863f400015803ec00daba55494450cf71da22,
  0x4ad2c001296dac44ac00015ae4a400e5768cd927000e8409fbeaba901b9f42d10a48ec3450b001b8344d1000e8a70fd49a96a28ec3b0000157449800230a01d91000107441245310b42c00e5768ccd24,
  0x960ec440ec00084850803a0633554c51a614acf949db46499fce8d500368af0f9000e815e583548c4152b49cd50010c830f9354007efabea4d542c934b10c4c0c1682b430400e56a64c0004150749c8c,
  0x19c20087457f8cde80ed3a0840f057853122023dda8f2384dc46d1d3e9fbeacc1354d453e58304007efaaea4f221214200e815c06e7d02354933b14c51a921d91042e59354006e51742c007efa901b9f,
  0x1b9f063a7dec0803c416f41b306eb75c267bdf20a436730c100008dec9d107a76f406e7c1803c1b064242d0bf318c18dc6d304000237b27441e9dbd01b9f0600f06c19090b41c0c60bc300d0358df14,
  0x90b403c9d1c01b3182f0c0340d63719c1e08318d1484337a01c000e9dbd06406e7c18354c6054ec494873b42d4400004a043b40007821808ec0002f0c31435400e7c181848126468869df10c6f35000,
  0x1a1de10c5615800e9c06dec242d0d41c2eb2fc70000c101b9f0637b1c21e2742a7b9cce8c381c000bae1e0989d00006decd4e9dbd064c1e7c18090b44400b03c7006c6d31a371c000e9dbd06406e7c18,
  0xdb2269f8700037b09006e9f9f060c11c01c1040b15b472ceeb2742c7b9cce8c3810400e7c1cc1c19058d52fcb02ccb30039f0581cc1cd582f47064ec0cc27db0870b88a89875170647686f2fc0020499,
  0x1f87d7fc65775de1d00e7001506e182fc000146d25ca97e9f91c0501f87d7fc65715dd77874decb31721f8500e1b12ea041c1c0002cdbc05c1a86cb3001529941c076018621b1b2719bd0a2cc0091c6d,
  0x1f87d195de44000db1258ac884d4000460345c00014e591c6d0a844bbeeb7a9cf2fccd14c79e1d25351f744000e5b8635000de3853340000dd131800016471b4421c02abbeeb7a8bf14e371e4c100005,
  0x1f87d19627715dde1c5c352ee7dc6c1422c4d800014e591c6ddb3627bdfa7e4701404231b61deefe91917073454d47e1f4657787000005396471b76cd88c131b61deefe919107bdfa7e45045c1cd1535,
  0x701410211000002de5be50400014701b76c91c4414c79d6e2dd6831441ee4d93c44000e5b574f000de3564d800009c8440000146ddb0e591d101c04473ccd4d8531e7878b4d47ddee0cc70000051b76c,
  0x77b7b2cc738af987539f0601c86dbc0694200005139ef1c0310b5fa1b4972a47e1f5ff19744775de1e474decb344000014701b44e0fd101f87d197407744e000700fd10728317539f060af099c27a414,
  0xd1420000513c4e1437e1e06a10c170639f1c0e575031440000d05345c7000020088e5140000146ddb070139ef7e9f908c3144125184661e47f899421a84305c18e7dd41404245c4e0006d25ca9db1dd,
  0x95d60503f000051383a1437e5354ebaf6c8b22a09e271e072865e01bf9f896110515a00002de6f153800db02d0c5488a94d0004e1436cdf84f441dd77b7b5083a0b548440008922c1cd480004e394c6,
  0x50afe3944e0d050db362d8646def7ebad4e5362c730707822a1e08609c2b8d8700036c8b3482006c1cc1b8502520814170701c000db02a0b2028b4515340013850db37e0ea2c5354e568805206c1cc3f,
  0x14237db362d85251ae0205c1991a1320afe1705f1c23c318000c430318700000513850db362df9101983f395420d2fed86461c1253b60214c441347873e2b02c728646e1bc091939f0fc00015101983f,
  0x50fc6b1fc4e1436c8dd25318703942d0c6238a9d417f9f7148218c19be88705870000050fc6b1fc4e1436cdf8531104d1e22d8ac311c21973c8402e14440801c000014a471c66440000143f1fc4e,
  0x1c2eb72834d84c675a1e0602b80819918f820851bf81c17d424b9e00e80e7302b000051e06a84c510036c0ac518b42b000051c1cabac3f1ac7f13850db37e09853134788b62b864848504820225780c6,
  0x2ce277e83b13800014972a5529976c1947d77474715ff0af7e0df408b06cbba6f172279c54f0fc000ac2b0004e0ac2b000051402b1f87d1944f775deded420e82dd002b0000513850db362df83f1fc6b,
  0x1ac0096a5753c4e0001a075bc12400014651f5dededdd1d1ff0ac972a43f13829131ea064bf141c6bbc493042d7ea312cc790fc000077abb4500000525ca9db0651f5dededdd1d1c5d003d8b06cbb85c,
  0xde9bb1fc0001416e7cdfa95396b6c21c0007782505b9f1acd334a5f1ac0009416e7e12da8f7ab26f4691c37c6b1c145a947e4e6c31ac006e53e1f8006e50e1c000016694b54a2550c1ad9a1ac00e56a2,
  0x37a921c08de7c1805a391fc081ac00014df2548e236932598552a9ba75872ea912340001465716a56cb2ed31aa63d9cce89500005701bc0af6a515511c07f021410639f37ea56c9adb572e3fc7000001,
  0x1c29f2807000005195c5614ee5c47051551a1c8d00297a45871c0000143f1b4221f420c3888078217ff0c195c51702b0de36169dd1d232139de34e023dc46dedbc469fb47faaea4e4da81b703ab1ad1c,
  0xb86b1c39fcfc89bd80e1ac00014d30acf7dedbc4684909f6a195c5171ff0601684a391fc0870089454e31c0a823692a396f3ae90515afca9aa1c000250aa25a9f5156ea248d0008da3e94628eb61e93,
  0x7ff0c195c51706d0ac378d822080e409c7dc385a774748c9de138d33dc6b95b0f38c6b000050fc1e085ffc30657145c1b42b0de360887d0830e169dd1d232139fb77b7b6f11fea91eea6021184939027,
  0x85ffc30657145c1b42b0de36088203936a1f5dd1d232c384677b7b6f2021ae65e955251143e88f79ba229bc70544a32889657276455c0eb0b961177616941ac00b12c26a8c3af470000050fc2107a02,
  0x156969da6238001b422080e40af6adefa55494450cf78888d1c1665a96be8abdaf92e400c8039c023894254c055d61aa08d00395da2e825400e5768b9094001324d0d023800b0ec24ec8d000050fc1e,
  0xfc1e0870c195c5172120646d0ac371187d77b7b126360882039027774748c82ec385a8a48d7ec4eea8d33dc8e519157000eeacde4baf64691f38e56a4d855c68725000015fbea88ed2d5e6560c23800,
  0x5e1225095e954450e6e448aa74889cfc3f00152e96650677b3380e4baf6e88e3911b16aacfb41062a80001419dec490adfb13ba9ea8d34488e541157000eeacdebda5038e56a4d85254000146b05dff,
  0x65db22c4d46f2204680819068f81ac000842211a02390170641a09c51d1ba003b7b74889cfc65000050ac7d7fc65715dd77874dec3f078201b42108b0cdf83711b0e8c8e41685c0ba36da8271246b,
  0x848511b1e7250000fdd8df05b8b02180817064511f4001ac6b0006b1847d08422808e405c1909c51d1b0fe800ecff7b7486b00061db22c4d62d1bc862020209c191d0f81f400855c6073a7e7dc7cfc74,
  0x915e9184792539c45c23000050fc2b0b43b1946d7e9f90a125854951981ddeccf194000143b0b82d0ac3d0fc371ac7d1976c8b2192520245c28494182546684b7b1a9de194000040370c950021905c19,
  0xdc6b07820084228081706451c3a3218c75714a4c305e08c000176cd62245222c1de19df1e77886a4da124f06b000650fc6ddb02309844881e970a242d3842d423000051b76c0ac237e44a0a1354962b,
  0x25046c30751c745c470e0746a84818e7f3f290890289400004734a4000050ac37df86119745c470edf1311e06a0601c05a13d1de5cfc1bc4dc0038940000518c75715e81786a774650003f0ac6508f7e,
  0x2515250c833de612cc001391d47260250000142b0df7e252328cc6a218612a8b306051065bcdef4873b1306c0900c0300003704030002b0df7ee7f24c8f3f06ca4c51c0028b3000644c4aa000050ac37,
  0x6ccba2fcc0cb7315d8ba001b83a8c00028f5ce84cb32d2c4bf000f53d3312e8000fc51218610842007823108300bc030ac37df81b700b3d1f3fc4f12038b3000051a87810c5116c61080423901dd1463,
  0x47d1eea65a97d4f515162851844e67a265da7ce02c57da58b1000050802fc477b06051065bc070610c3471a8641e043108e4daa65e955251143e88f788a673891425951b12c24fda25aec5af6be28500,
  0xdc1814443064b3d237b6f06407016197471ff11029c02c483179e22fe5a97cda44e5d10c0038ce2980bf00005dec18144196f06a18464194200bf1107030d1c861e05b108e42e8b138ce2980b1001fb,
  0x184210801e08c420c02f0fc033902b0df7e16c781a88610f9f1a7244c723cfcb3d17471d4945494450cf79c26143cb19a4430001e1b483df9d62c400014861a87816c610842007823108300bc3f00c2b,
  0x2cc692a47b7efa9dec20c38e33865713b5553cf7d514bd4c5c1887c216061be5f46c9e9f0196f11fa60ab6007c000ab2b69e2ac00def182f40e0712e2cc0010830c3c37e83a5548f79de7638c6900005,
  0xc381ec305a1d4300bf0f308691f27ccfc25982560646f1ff1235c69000210801e08c420c02f0fc03df82b18443c3b0f1973f1a4a91ec7c9825626e5d1788018b1235c430000510830c3f3fe7c37e801e,
  0xdec2f038ceeb12ed1ba247070544a3570b95dd85a3e94a4cb821400dec497ec4e567a9ea8d31f33f2240eeacded1a92470df9787c000d3df82be7f120600e849c0239151f0000dc42e837b0844612420,
  0x1d6c2d17115981d824893640e360700000510c1e0870c0ac371182008c420c02f0fc033936adfb0ee807516b7b1a4661e4881f265e9552511439b8f788a6f215c0454965448d1c1bce88690000554a22,
  0xf7e19870214752204e1f3233611c97a593647000018e7f3f0801ed171107489038d84d93cd675cd76598ece046a7a2140084818e7f3f07821c303711820108e4da8300be655494450cf79c6229bd51,
  0x10c0001418e7f3f0c3471e36a0bd599804e2525629b235254f3de5856cd281dac5b07c8296b21557ba84e001b94bc8500368ae07c000051a46a10c7884818e7c1e0870c1642b0dc4608023108300bc3f,
  0xaf7e0dc43db097d606b8de2b2a42d184792226554b0e3dc6a9be121cd3c7893610c000142b0df7e08c420c02f0fc1e080213900310c46c3069164781aa120639fcfc70d1c1d31f451d44e995529bcf7,
  0xac230bc4210c6ddb237184661e44e1a4881522b87e0e128187e6390980870823001c50ac690a1e97a9c2e7015e7dc00240a78c69001c51b5f5e7b9ce5e0e1a4000b43b391f90a04e0000508c420bc3f,
  0x96466000861b42b0df7ec90b1178c5542589750f18400715f817854000230fc431b42b0dc21128200bc187fa00c73420581b268197000b0207f13800014611e636128000142fdb2378987910c000143f,
  0xc0008c3f10c6d0ac370844a088300be3613b9f00f3f16f0f00c00014208d46d0ac378d8651281e08803df8e4e7f3fc3f47c506a218aac93237f81b7000a1506190466549439866243403000c54290d,
  0x88571be2c16c001e81e1376c8b2321c854000438081edb22d138000641ac94430000508c3f0ac2f0c043078201b42108b7e0dc4a00c78c3ba0c3f3fe7c182cdfe800751701c190629f06f06f127000a,
  0x19475c305a0003f08cafdfa00128030ac4e0f85b1841e8085a0684e000238004a00c3f1382b0f8afdf85b8da021f4bd06475168518ca230885a0036c89c610004e1e85480819068bd3e07117232717a4,
  0x604e0c4237f8160703f2bf7e12803808193e05bdb22c186191bc5b002020644a3e0517f8af088e4e830edec6f16a320bb1cd180e74b18cfc5cc045b7efa947e4d944fb16c00e9543990d635e6816c00,
  0x90a4d3c065000fb19643924bb19400015771940018c751de0e16c001eb6c8b1481c8801b3811b82516c6509400de37f19400e5b8016c0008c4a0fc182bf7e138317f85b07b6c8b061864721bc6413800,
  0x8a02df817066001441ac38f81686f8cb230b84a0004ee7f3f08c4a00c3f0af6c1847a78025df83d8905b1c47376214118650c638c3e47184001c4af05df51e8972a4edc381d91e0bea3ac1963e5f121,
  0x4976c2662600c0000c230fc2b12829130377a86d2bdf90676c25c18bbc4e142262a79f0f47a2673f7a4157000aeb06e1863e2f8fb3be4900c005f122908610037a7b04e0000308c3f1284e1841e0806d,
  0x548231a0074976c89a2d1e8310fc4e0fc0013884183a41380001c5d1a2147a1d818c9051c4ae7de017e0620a619890d1380017468060647f84a0005d1a2451805f120740fc0000c230003f08c0308432,
  0x1706a001a4000ac3e13007177451847ac2865209d90660221c4d05815e7dc00240e73866000611eba20ac4c54807174681805f1201c0779f8033f798ce9cd0f9ee7955465003a479c5f1840025ca9,
  0x18c9012b9fcfc6988c6a17dc779874eb066000972a7a5808ed21c4de881d3920051c708f9204864393572632891d0003f46c92e43480700000560c6c00084175e818c68240079148281947986624346a,
  0xcfcc2e7e000603f000071748418082764190280e809ce134770002b0f84c01c5d70074180820641521c740005d1a048c6069134872d4142d39f2933f1d0000ac3e130972a552db05d1a06621214121e8,
  0xfa231e03f00007e10631847805c19144780020221c26110b5708b41e0000c42739095112fe80a461d000017621300008c6801d258df6c1742b0fc4c0f8660c623e10741dc481a60221c4d2d4b4291ce,
  0x1c5d2085f05c511a1e0e7c608506d08820c38e818cf884ce4997a55494450c904451b368763f9a41324441074414acab84c0000564c7400076ce1a56433c1300008ce801c680af6c4943f133611d22d,
  0x1805f18c57da827c61c77839f2cc0f131fbea7ab940fb3f5261e0909754c0fc007efa9064071748217c17144687839f3e0e83851146cdaa64ac23d2b1e0fe692c41e0007ed1eb76dc3313b6a07800019,
  0x368e17efa93a078a65262b8aca7878000e801c5d1a47a8d48418c791286900214a04861e4003a068c3b0f18f3f12b9f1a40008ce801c5d1a02b0fc1e0806d0842280837390170645184cf820b0e06869,
  0x3ecb6a2043000da385fbeafa91e0fd6369ca78a71f478000da385fbeafa93a057064071748205e131e16d3ee9c3765e60a8823c7da78aea354941d0c831601e0002709356d0c1f1051f400e56a31f000,
  0xa769c2dca5a68780014b52896130001a0078dc301742f8bc22080e40dc21078e805c1910c519f21320b468030ec3c6017f6a18c57cff188c79f0380f131fbea7aa3c4e14451b368785314654290a396d,
  0x1742f01c688bc378dc21080e802cda6f01c0586447e7c1207f18c7102311186348d5c035c1b451e59604c1e0fd4988522074416d92240001599220004320c65c85001fbea4aba7a952b17e1e07d1e000,
  0x3c4cdecb36f0841911fc44611c4d796078214fd498881d105b64780033fe7c181a0078dc210805ddecdc03c1b9f2130711d7f907491295b08d23400da2b923400cff9f384a91edfb4783f08c2b10c30,
  0x8c2b10c0717468235bc1fc1c19078122591c4780003f08c6801e370782f1747820b461800ac607800089cff9f06141050e12a47b7ed1e0fc230ac430c05d0bc071a22f0de3708420078e806d14801e5,
  0x3902b0dc210788dc4461d140a1e851193188d6127881b1837c7940f5914f38d0b4508522105d3527c9db36c10062ede23400060e81746821063c60b31900a03dbd06c8d00089cff9f06141050a91ec3f,
  0x395da335264004c1244cd038314c250007efaaea692a714c239308313323c00498fb4107423ad8238006e0f6238001e0a127c89cff9f06141050a91edfbea91eea43f08c6801e370c05d0be2f08820,
  0x7174512081818281850861e0007efaaea43f08c2b10c6801e37078301742f8bce8cfce1e7c18225410507827c8c2848d1ff7b03c1b9f21320b4647460c63ab23cdd251053f08e49c994a4f3cc014,
  0x7a2a47b7efaaea4431a0078dc20078301742f8bc1843e5938079213458d51f466982354b36cf7a387f4808e001fb47ba93a29e3f526225240152959edd23400015ac014003a1263f4881d105b6489,
  0x3825e238001a0078dc1e1e0a91edfb47ba908094d1484c6281ead1b9790b3769c225244c00539f4d268007ed1f4648d25000eaba90fc230ac430c05d0bc071a22f52c9f9c8e036c7f055c0eacdda488f,
  0xc3c7a1e08e029c0c601506c84181e5d16358181ce7c09788731ec9452c9f1327245014000a91ecad3825e1ec000fc231a0078dc301742f8bc22c3f7e078781eb14d1ca91edfb0aca423a122188f268ad,
  0x78781eb14d1c14080e450d4454a22e942b10c213a0a327e7236dbc1241c1e4848d55c131c0eb0b93f5261b28c130000dc15451e51304c0003f0c0231742f01c688bc2b0df7e8dc220842007814d1f14,
  0xc05d0be2f08b0fc502039143511520841e3a00a338a41cc8418e141e44a20cf79847b0007a54a22e96650bf458d7a23dec4b08c932d66b52c5af8a16ce711cc000fc231a0078dc301742f8bc22c3f7e,
  0x541b4508479600258ba3680f1ec000503f08c6801e370c05d0be2f0882039143511528882b0df7e0841ed1f0f1e8781307b703180541b21060797458d41c3df9fb096682662285142584c0006801e37,
  0x20c867687b0280e339ce23863d1473058dc1fc730006801e37084200c05d0be2f12a613dc8e0007a1333fe7c1808c5d848e80fc6801e3705083548300be2f088203914398b7e078785102b0dc2170318,
  0x1a0078dc301742f8bc22080e4084e80ac14e9552511438884ccff9f1cf0e21063122311904a46c8b3dc76b0966050001333fe7c180503f08c6801e370c05d0be2f0882039143511520ac430dce81ea12,
  0xb8733409351cc7bb7e12800133a3bac0a021bd0081906c26108c41cc00009c90080000b79bcc4c000410af7b090030fc681742f0c2378bc1e080220877ed16151a484dab180500a3c9bd128000fc23,
  0x3f0c0231742f01c688bf7e8dc1e1e022084201a4e40af6a050f2d17111939f1e73f18059818157000a2907b54a703dc23002609590d1ec00d1b113c873000410af7b0904abac29e8c738789d07853,
  0x416af1f800dec410fc3000c5d0bc241a22fdf8348dc21078201a4e40af6a0507302b18180827001b03c841847a7885908dfb9811e42cdb450d7214883f161d347b1f8831ec00e5768b8c83001b94e87b,
  0xc5d0bf7b090688bf7e0d2370841e080693902bda8141cc0ac6060209c006c37055e52106108c4a03c18e7f3fd1c7be955251143e88f79d22236d14b0ac46ad6b502d62a07ece0d05607b000e822074,
  0x3de748891425951b09ab5aed22a07ece0d0560410037b1042b1287bbac291301d114020279f73018df9ee02400e8c4f206eb09c45d1dcccfc450004a104030fc680c07b0240be7f470707b000410fc30,
  0x13000180071748242dfbeaba9a38455f84aa48a7114007ed1e3a17d5ce8b2488522105c987c5804a003a947baa47e8ea7d7d11400180071748206c688dc210bc308bc37055e50d0203936ae955251143,
  0x174e81904818c6076448000090ac030fc68174070bc3010e378bdbc078200877e0dc341a4e4da8141cc0a70318210601848208c5906c15794417ee60ea51e47d0b3811435e5d1154b2148d22498a544a,
  0x9811000380e70e0e400044500981100011bd01100006e7c18dc4560581c093a703746c0d5f3e02e1705dc64bd1c82611220c4f9a1f00006056070240bc308dc1e0806d2f7110d0351d4671907b0001c,
  0x7024e9c0dd0b4657cf8170bd0a84d19c83000ecdb1258b4870b8500004ce9c094b806e7f711ec110c427254110004c01b9f0637115ba70252e090481ec160707c02011067461442e77b1918c39711d2,
  0x1906f20c000444c01b9f0637115ba70252e090481ec1607050067461442e77b1918c39151c415000133a70252e01b9fdc47b060560582414019d182e12083021d20782adb2271505400006e7c18dc456,
  0x158111b4af7e9250edf50440013006e7c18dc456e9c094b8241207b07011150312542c20c19d18f81442e19de408b13db22789072044000b033e7c18158241207b058ec21f6c89c2e2287a779e418f12,
  0x60152d79fe133f8905d0488217860798540001204316048000461e07b6c275c00aeeb0a44f04c810244c1241b3e05d89e2c1be1915000131f10604c003797d04c0000913006dc7a7e7c244b81807016,
  0x17c6a764640002bbac280a44f04c8109c267bf7e7581807141d1cbdcfc5e06d5fc0c5c1780020413120160ade51183ec4b7c1bc631905e0002b046eb0a02913c13204b47021e2741edb054df83d7b9f5,
  0x89223174641481271dd01ea4719b0a1c0841a89054d475588aa7a9c484bc9005e000e95c2882280015008045d70639fcfc0a0aeeb0a44f04c810260f1301e1276c25f47c1ca906d52c146489c2522000,
  0x7b8088782ae8dcc0e0080005e01b9f07018e9f710444f04c81bac9d09c26020bd0355fc0c5c034000444f04c81bacb40ac290a05402808179d70639fcfc88df83d1b5f5db0972d4a9e1265548ceeb3a2,
  0x15492144a22695014000fc031f9240152959ecc0140000c681643f01e370bc5d0c22f088210801edf8693902bda814976601cce008cf711409000090212ee9c0a1500800011bac5e01b71e7c18035d7,
  0x380dd36c8da4a9c2614c3f5262268c2465d214090000800c3f0bc5d0c0071a22f8dc220842007b7e1a4e40af6a050f2c38231cc3710dc0c601b05459105e51fdfb983a94791f42ce036d142365d02498,
  0xc0071a22f8dc220842007b7e1a4e40af6a050f2c38591cc0e0ddce08c09e955251143338f79d22236ec26ad6bb48a61fb3834158028000c05d0bc071a22f3ca3708345c44e87ee60ea51eea91fead0b,
  0x214745855db6011000080143f00c6801e370bc5d0c22f088210801edf8693902bda8141cc0e0ddce3cb0e3a3a55494450face88f79d222034a21f8b93f5261b28c03400b0ac44e00d0000800c3f0bc5d,
  0xc0071a22f8dc220842007b7e1a4e40af6a050f2c38231cc430639f1e73f167470287f035fb983a9eabab42ce03750da494b5325d04411001fb47ba93a0112169522411001fbea91e5f573a828b48c92,
  0x3cb0e1e82301411848580247f035fb983a947baaeace03750da494b5329c9748921405000030fc2f1743001c688be37088210801edf8693902bda8143cb0e08c090295233a73024000200500c3f0bc5d,
  0x8422df8e41a76a05005d148415c633c8902095217cf100c000fc2f00c5d0c0071a22fdfa370881e0167c1e01cc3f9fcfc05000080fc031a0078dc2f174308bc220842007b7e1a4e40af6a0507310ce8,
  0x231461f6584b10c831600340000c06e7c18dc456090ec809250280001c0900008098440edc201c0000c06e7c18dc456093a71ec161403321e022c02620c050002b00c3f1a05d01ce80bc308de2f07820,
  0x7383ce9f128dc2006405d14848508021a3d1ccd56f00b3904b46cdc3e9fb07b18eafaaea40f474e1da8e818c6215cf7a4902034112810ba42593ed6d60a88050001d8934acf94f5b4b18110036a3a057,
  0x7ec1ec63abeaba903d1d3876a3a1020341142c214a5683e52708db74dede264ca03400da2b708c00699015ac21001fbea4e815c8c03658a70fb3f699034000202f1743000f7109006e7c1815a2f0d442,
  0xf214c48862023d1ccdc46d1d3e8143440d5254f96107491295b167b2c0d00008050033442f17430dc42401b9f060568bc35109ce0f3a7c4a37080190174521214200868f473355bc02ce412d1b370fa,
  0x3542002dd0034000201900c06e7c18dc456093a70240a0be371080d1b435e81ce19c7a0f212c488602400020e817419015bc00c06e7c18dc456093a70bc308dcd510a2f0800b39035d140f7388415c4b,
  0x9051e9dbd15848785de18f460b8160c9f508022c380a00001deaec004000200301b9f063711582406405024af034ec02b6c494ed0e82d0c5ce8b44d0240002419015bc00c06e7c18dc456093a70be37,
  0xe9dbd01b9f05b71093460b80109c7c0701815b0702c51121e1778630c9f50e4070bdd2eb0ce2f55f157a254ba5994f801437d2313520e6a092a4217f5ed46556898ffad2c805000080240301b9f06371,
  0x637109051e9dbd15848785de18f460b8160c9f50e41cd8f650df6489d488847102c000200a02403e9dbd01b9f05b71093460b8010715f060564240709cbd1540563a2a4a38d014000200a25ca902403,
  0xb227c4c720040002c0d02403dc424e9f461340adb1bd01b9f070181590963a2a4a38d02c000200900c06e7c18dc424147a76f456121e177863d182e058327d5cec383a034000200adb0050240301b9f,
  0xd180d00003020017bc2207e020d7a35537b0d87f6f1d60580b0000504c0a00005204090000113c0500001bac030000800c06dc7a7e7c2406056027466f4510b83212016779e17d40118c3902805db00b,
  0x8a909e3528044000280900c080040fdb0278b4077bc470d61d5537b0d87f6f1d605811000010280500c09020077bc27274200880b05c191470e18e311880d0a42b8f77117de103c000040ae8d540383e,
  0xfa2318c077bc36758280dc130441905c5127477184b3019cc0440000c010240a0441905c5103f6c09e2d01def274470d61dc3d540377103b3f0d86b6f79f12013000030240fdb02701c11808c40a02b,
  0x7580e7f85103448c38041680400004c2404000030040901c2703f6c0442b7ca2a4278d4a007000010280900c0fdb0278b4077bc370d83e04413044000046b01b717301300005028030240103f6c09e2d,
  0x35cce8f3f0d202134538ac7a1c86e03c00004030200a024070a44c06c19010972a552db37bdc47f6f049700c20580ee7f3fc1464096270340000c0101c09028080a029078201b42202e1e0dba305c19,
  0x71c0f0000700c010240a04429e8c340d9cc0333f03c4c01028174f82081a17e0271c531e80f0000100c0a0240703c360a44c0136cdef71124f81762c89e191bc11000030040a020090d804db0280a419,
  0x7b8171fc150639f031c00380d0f404db0280a6278907ae1c5b351d83344630852c39d091c110000301c010280f7b9ef0102900ba333453353870080000c0101c090136c0a436045cccfc0c03e270947a,
  0xf5bce8b3f54a650a4a41486413b051e8708b81318c6a2109054d475590f22a720510d04c00a7a9548414000030040a01c02dec0f7b8176f018e7c0c010972a4287646504c0000c010200901c02dec0f,
  0x13a261e8110000101c080280900b7b03dee05c7f05418e7c0c7000e7bc0425ca954b6c04e4714e2d1e8647801300001020070140900c0a1742803c1200b7b7b8171fc150639f031c00380425ca9eb00d,
  0x33bac148901c06654d475588aa7a9c484bc9000500010c5c100000101c0a024080080f7b818e7f3f7bc04db00d0f4118b4a41340d0000100c0a01c1104c020340f7b818e7c0c010972a552db02814866,
  0xe7f3f03002dec0d016271e86e16c71760461270782c0e0080002801020050240700c0d00b7b03dee05dbc010972a7a21fc18e7c0ccfdef54a650a029174f8208120401d17c601004d1944c71de629063,
  0x240f0201e0801f0880b7fba30641c1202c144bd7870e1d40600004dc40f00004e9c0e0000c01c017b80d000060600c00005e7c060000401805000020ac0400003004070200a024290a004db00f7b818,
  0x40d0e0010000300402550010000303c01015cc01000010030b0030000401807008098a80400006db007000060138d0100001c044a00400004424040000c00807005f001c000340700406038030280c,
  0x4]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2.refute 10 10 1023 63 1203 78 0x7000000148000000000000000000000000000000634800000052000000148000000520000000000000000000000000000000000000000000000000000000001480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001953000000000000534f700000019400000352000000d4800001bd200000634800000000000000000000000001b0be576000000000000014000040000007ab6100040006446a00020200000000000f0705358e000000eb80a486000000080480a3204ead008040100004ead00000000000485ff0000208800060000000081000000af40638dfff4ed9842808db220e7dfb9ffb0393000dfffdedddf8ffff72e10100005ffbfef9000000fff3fb9ff5b9180003de9ff5f938000ea5601acfc0000ca5601acfc00000010001c4a700007972b0087be40007120d084295e00061f4f5aef9ff8000000008618798000000008618798020004e08798798323e0212500000006020ad250000000a0e0a9852000030e3e0eda720000305c00020618000004400020658800009c001690798004cdc0c06ced98004c00011c088f000000101081001000060a89c0185604fefadfb177cc817fffffffffffcffffffffffffeff60953380000150846048c700012a _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2.cert (by decide +kernel) a hF hC
