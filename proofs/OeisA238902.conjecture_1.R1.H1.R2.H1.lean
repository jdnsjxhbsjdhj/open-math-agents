import OMAReductions.R_OeisA238902_conjecture_1_R1_H1_R2

/-!
# The fourteen outstanding iterated prime counts through 25000

Credit: @para1lel. The witnesses occur in Zhi-Wei Sun's table
https://oeis.org/A239884/a239884.txt, as noted in the parent reduction.
The proof continues @Eloitor's certified sieve in PR #263289, using its
`later_mask`, `count_bits` and `counts` (see also its credits to @Dolcruz and
Neal Patel). The two counts advance together in order of increasing argument.
Their respective starting points are entries 2719 and 1637 in the old table.
-/

namespace IteratedSieve
open OMA.R_OeisA238902_conjecture_1_R1_H1_R2

-- Count bits in one window [a,b). The 16 columns each contain fewer than
-- 65535 bits, so their sums are determined by reduction modulo 65535.
private def window (D a b : ℕ) : ℕ :=
  let small := (List.range' 2 254).foldl (fun (B d : ℕ) =>
    let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
    B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
  let ds := (List.range D).filter (fun p => small.testBit p)
  let S := b-a
  let B := ds.foldl (fun (B d : ℕ) =>
    let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (a%d)
    B ^^^ (B &&& M)) (2^S-1)
  let x := B % 2^S
  let mask := ((2^16)^(S/16+1) - 1) / (2^16 - 1)
  ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum

private theorem window_eq {D a b : ℕ} (hd : D ≤ 65536) (hD : D ≤ a) (ha : 2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ D*D) (hlen : b ≤ a+1000000) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + window D a b := by
  have bits := later_mask (S := b-a) hD ha (by omega) hd
  have h := count_bits bits a b le_rfl hab (by omega) (by omega)
  simp only [Nat.sub_self, Nat.shiftRight_zero] at h
  exact h

-- Give the kernel a separate closed calculation for each window. This
-- keeps the intermediate masks local even across the gap of 19 million.
private def advance (D a b x y : ℕ) : Bool :=
  decide (D ≤ 65536 ∧ D ≤ a+1 ∧ 2 ≤ a+1 ∧ a ≤ b ∧ b+1 ≤ D*D ∧ b ≤ a+1000000 ∧
    y = x + window D (a+1) (b+1))

private inductive Chain (D : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | nil {a x} : Chain D a x []
  | cons {a x b y rest} : advance D a b x y = true → Chain D b y rest →
      Chain D a x ((b,y)::rest)

private theorem chain_sound {D a x : ℕ} {rows : List (ℕ × ℕ)} (h : Chain D a x rows)
    (hx : Nat.primeCounting a = x) : ∀ t ∈ rows, Nat.primeCounting t.1 = t.2 := by
  induction h with
  | nil => simp
  | @cons a x b y rest h₁ _ ih =>
    obtain ⟨hd,hD,ha,hab,hb,hlen,hy⟩ := of_decide_eq_true h₁
    have h : Nat.primeCounting b = y := by
      change Nat.count Nat.Prime (a+1) = x at hx
      change Nat.count Nat.Prime (b+1) = y
      rw [window_eq hd hD ha (by omega) hb (by omega), hx, ← hy]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h
    · exact ih h t ht

-- Endpoints interspersed with checkpoints so no gap exceeds one million.
private def upper : List (ℕ × ℕ) :=
  [(100811930, 5805389), (101639244, 5850430), (101639307, 5850433), (102008019, 5870419),
   (103008019, 5924718), (103449597, 5948686), (104194224, 5989047), (105194224, 6043240),
   (105316284, 6049805), (106316284, 6103885), (107316284, 6158033), (108316284, 6212145),
   (109316284, 6266278), (110316284, 6320336), (111316284, 6374209), (112316284, 6428224),
   (112524984, 6439413), (113524984, 6493402), (114524984, 6547097), (115524984, 6600915),
   (116524984, 6654882), (117524984, 6708624), (118524984, 6762489), (119524984, 6816068),
   (120524984, 6869827), (121524984, 6923541), (122524984, 6977092), (123524984, 7030859),
   (123994906, 7056187), (124405008, 7078256), (125405008, 7131888), (126405008, 7185539),
   (126462829, 7188678), (127462829, 7242223), (128462829, 7295752), (129462829, 7349494),
   (130462829, 7402859), (131462829, 7456495), (132462829, 7509903), (133462829, 7563359),
   (134462829, 7616731), (135462829, 7670199), (136462829, 7723491), (137462829, 7776921),
   (138462829, 7830147), (139462829, 7883505), (140462829, 7936795), (141462829, 7989991),
   (142462829, 8043439), (143462829, 8096813), (144462829, 8150152), (145462829, 8203169),
   (145761720, 8219103), (146761720, 8272351), (147761720, 8325570), (148761720, 8378718),
   (149353621, 8410124), (150353621, 8463191), (150723234, 8482726), (151723234, 8535760),
   (152723234, 8588756), (153723234, 8641841), (154723234, 8694936), (155723234, 8747954),
   (156723234, 8801015), (157723234, 8853973), (158058460, 8871757)]

private def lower : List (ℕ × ℕ) :=
  [(5850430, 403225), (5850433, 403225), (5870419, 404496), (5948686, 409600),
   (5989047, 412164), (6049805, 416025), (6439413, 440896), (7056187, 480249),
   (7078256, 481636), (7188678, 488601), (8188678, 551608), (8219103, 553536),
   (8410124, 565504), (8482726, 570025), (8871757, 594441)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
private theorem high : Chain 12573 99811930 5751208 upper := by
  unfold upper
  iterate 67
    apply Chain.cons
    · decide +kernel
  exact Chain.nil

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
private theorem low : Chain 3001 5751208 396900 lower := by
  unfold lower
  iterate 15
    apply Chain.cons
    · decide +kernel
  exact Chain.nil

private theorem hit {a j : ℕ} (ok : upper.any (fun p => decide (p.1 = a ∧ (p.2,j*j) ∈ lower)) = true) :
    Nat.primeCounting (Nat.primeCounting a) = j*j := by
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp ok
  obtain ⟨rfl, hm⟩ := of_decide_eq_true h
  rw [chain_sound high (counts 2719 (by decide)) p hp]
  exact chain_sound low (counts 1637 (by decide)) _ hm

end IteratedSieve

open IteratedSieve OMA.R_OeisA238902_conjecture_1_R1_H1_R2 in
theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R1_H1_R2.H1 := by
  intro t ht
  apply hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel
