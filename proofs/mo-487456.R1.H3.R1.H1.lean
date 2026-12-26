import OMAReductions.R_mo_487456_R1_H3_R1
-- Credit: @nobody519

open OMA.S_mo_487456
open OMA.R_mo_487456_R1_H3_R1

namespace TripleClosure

-- The loop gives a distributive Steiner quasigroup, with product the square of xy.
structure Plane (L : Type) where
  op : L → L → L
  comm : ∀ x y, op x y = op y x
  idem : ∀ x, op x x = x
  cancel : ∀ x y, op x (op x y) = y
  dist : ∀ x y z, op (op x y) (op x z) = op x (op y z)

variable {L : Type}

def plane [ml : MoufangLoop L] (comm : ∀ x y : L, x * y = y * x)
    (cube : ∀ x : L, (x * x) * x = 1) : Plane L := by
  have inv (x y : L) : (x * x) * (x * y) = y :=
    mul_inv_cancel_left_of_mul_eq_one (cube x) y
  have alt (x y : L) : x * (x * y) = (x * x) * y := by
    apply (ml.rightBijective x).1
    change (x * (x * y)) * x = ((x * x) * y) * x
    rw [← ml.moufang, comm y x, inv, comm _ x]
    exact (inv_mul_cancel_left_of_mul_eq_one comm (cube x) y).symm
  have law (x y z : L) : (x * y) * (x * z) = (x * x) * (y * z) := by
    rw [comm x z, ml.moufang, comm _ x, alt]
  let s (x : L) := x * x
  have ss (x : L) : s (s x) = x := inv x x
  have sm (x y : L) : s (x * y) = s x * s y := law x y y
  refine ⟨fun x y => s (x * y), fun x y => congrArg s (comm x y), ss, ?_, ?_⟩
  · intro x y
    rw [sm, ss, inv]
  · intro x y z
    rw [← sm, ss, law, sm (x) (s _), ss]

variable (P : Plane L) {x y z a b c d : L}

lemma Plane.swap (h : P.op x y = z) : P.op y x = z := (P.comm y x).trans h
lemma Plane.turn (h : P.op x y = z) : P.op x z = y := h ▸ P.cancel x y

-- Three sides of a triangle and one more incidence determine a new line.
lemma Plane.forward (i : P.op x y = a) (j : P.op x z = b) (k : P.op y z = c)
    (l : P.op x c = d) : P.op a b = d := by
  rw [← i, ← j, P.dist, k, l]

lemma Plane.backward (i : P.op x y = a) (j : P.op x z = b) (k : P.op y z = c)
    (l : P.op a b = d) : P.op x c = d := by
  rw [← k, ← P.dist, i, j, l]

def Stable (S : Set L) (u : L) := ∀ v ∈ S, P.op u v ∈ S

lemma extend {S : Set L} (hu : Stable P S x) (hv : Stable P S y) :
    Stable P S (P.op x y) := by
  intro v h
  have e := hu _ (hv _ (hu _ h))
  rwa [← P.dist, P.cancel] at e

def Rows (S : Set L) (u : L) (xs : List L) := ∀ v ∈ xs, P.op u v ∈ S

lemma Plane.step {S : Set L} {xs : List L} (h : P.op x y = z) (m : z ∈ S)
    (rest : Rows P S x xs) : Rows P S x (y :: xs) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | ht
  · rwa [h]
  exact rest v ht

lemma Plane.doneRows {S : Set L} (u : L) : Rows P S u [] := by
  intro v h
  cases h

def Spans (p0 p1 p3 p9 : L) :=
  ∀ S : Set L, p0 ∈ S → p1 ∈ S → p3 ∈ S → p9 ∈ S →
    (∀ u v, u ∈ S → v ∈ S → P.op u v ∈ S) → S = Set.univ

-- It suffices to check the four generator rows, since stable translations
-- are closed under the operation by distributivity and cancellation.
lemma cover {p0 p1 p3 p9 : L} (gen : Spans P p0 p1 p3 p9)
    (xs : List L) (len : xs.length = 81)
    (m0 : p0 ∈ xs) (m1 : p1 ∈ xs) (m3 : p3 ∈ xs) (m9 : p9 ∈ xs)
    (r0 : Rows P {x | x ∈ xs} p0 xs) (r1 : Rows P {x | x ∈ xs} p1 xs)
    (r3 : Rows P {x | x ∈ xs} p3 xs) (r9 : Rows P {x | x ∈ xs} p9 xs) :
    Nonempty (L ↪ Fin 81) := by
  let S : Set L := {x | x ∈ xs}
  have allRows : {x | Stable P S x} = Set.univ :=
    gen _ r0 r1 r3 r9 (fun _ _ => extend P)
  have full : S = Set.univ := gen S m0 m1 m3 m9 (by
    intro u v _ hv
    have hu : u ∈ {x | Stable P S x} := by rw [allRows]; trivial
    exact hu v hv)
  have surj : Function.Surjective xs.get := by
    intro x
    have hx : x ∈ S := by rw [full]; trivial
    exact List.mem_iff_get.mp hx
  exact ⟨(Function.Embedding.ofSurjective xs.get surj).trans (Fin.castLEEmb len.le)⟩

-- Incidence certificate. The labels need not denote distinct points.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma bound (p0 p1 p3 p9 : L) (gen : Spans P p0 p1 p3 p9) :
    Nonempty (L ↪ Fin 81) := by
  let p2 := P.op p0 p1
  have h0 : P.op p0 p1 = p2 := rfl
  let p6 := P.op p0 p3
  have h1 : P.op p0 p3 = p6 := rfl
  let p18 := P.op p0 p9
  have h2 : P.op p0 p9 = p18 := rfl
  let p8 := P.op p1 p3
  have h3 : P.op p1 p3 = p8 := rfl
  let p4 := P.op p0 p8
  have h4 : P.op p0 p8 = p4 := rfl
  let p20 := P.op p1 p9
  have h5 : P.op p1 p9 = p20 := rfl
  let p10 := P.op p0 p20
  have h6 : P.op p0 p20 = p10 := rfl
  let p5 := P.op p1 p6
  have h7 : P.op p1 p6 = p5 := rfl
  let p7 := P.op p0 p5
  have h8 : P.op p0 p5 = p7 := rfl
  let p11 := P.op p1 p18
  have h9 : P.op p1 p18 = p11 := rfl
  let p19 := P.op p0 p11
  have h10 : P.op p0 p11 = p19 := rfl
  let p24 := P.op p3 p9
  have h11 : P.op p3 p9 = p24 := rfl
  let p12 := P.op p0 p24
  have h12 : P.op p0 p24 = p12 := rfl
  let p14 := P.op p1 p24
  have h13 : P.op p1 p24 = p14 := rfl
  let p25 := P.op p0 p14
  have h14 : P.op p0 p14 = p25 := rfl
  let p26 := P.op p1 p12
  have h15 : P.op p1 p12 = p26 := rfl
  let p13 := P.op p0 p26
  have h16 : P.op p0 p26 = p13 := rfl
  let p15 := P.op p3 p18
  have h17 : P.op p3 p18 = p15 := rfl
  let p21 := P.op p0 p15
  have h18 : P.op p0 p15 = p21 := rfl
  let p23 := P.op p1 p15
  have h19 : P.op p1 p15 = p23 := rfl
  let p16 := P.op p0 p23
  have h20 : P.op p0 p23 = p16 := rfl
  let p17 := P.op p1 p21
  have h21 : P.op p1 p21 = p17 := rfl
  let p22 := P.op p0 p17
  have h22 : P.op p0 p17 = p22 := rfl
  let p43 := P.op p3 p20
  have h23 : P.op p3 p20 = p43 := rfl
  let p77 := P.op p0 p43
  have h24 : P.op p0 p43 = p77 := rfl
  let p76 := P.op p1 p43
  have h25 : P.op p1 p43 = p76 := rfl
  let p44 := P.op p0 p76
  have h26 : P.op p0 p76 = p44 := rfl
  let p42 := P.op p1 p77
  have h27 : P.op p1 p77 = p42 := rfl
  let p75 := P.op p0 p42
  have h28 : P.op p0 p42 = p75 := rfl
  let p53 := P.op p3 p10
  have h29 : P.op p3 p10 = p53 := rfl
  let p67 := P.op p0 p53
  have h30 : P.op p0 p53 = p67 := rfl
  let p66 := P.op p1 p53
  have h31 : P.op p1 p53 = p66 := rfl
  let p51 := P.op p0 p66
  have h32 : P.op p0 p66 = p51 := rfl
  let p52 := P.op p1 p67
  have h33 : P.op p1 p67 = p52 := rfl
  let p68 := P.op p0 p52
  have h34 : P.op p0 p52 = p68 := rfl
  let p79 := P.op p3 p11
  have h35 : P.op p3 p11 = p79 := rfl
  let p41 := P.op p0 p79
  have h36 : P.op p0 p79 = p41 := rfl
  let p40 := P.op p1 p79
  have h37 : P.op p1 p79 = p40 := rfl
  let p80 := P.op p0 p40
  have h38 : P.op p0 p40 = p80 := rfl
  let p78 := P.op p1 p41
  have h39 : P.op p1 p41 = p78 := rfl
  let p39 := P.op p0 p78
  have h40 : P.op p0 p78 = p39 := rfl
  let p71 := P.op p3 p19
  have h41 : P.op p3 p19 = p71 := rfl
  let p49 := P.op p0 p71
  have h42 : P.op p0 p71 = p49 := rfl
  let p48 := P.op p1 p71
  have h43 : P.op p1 p71 = p48 := rfl
  let p69 := P.op p0 p48
  have h44 : P.op p0 p48 = p69 := rfl
  let p70 := P.op p1 p49
  have h45 : P.op p1 p49 = p70 := rfl
  let p50 := P.op p0 p70
  have h46 : P.op p0 p70 = p50 := rfl
  let p65 := P.op p3 p25
  have h47 : P.op p3 p25 = p65 := rfl
  let p46 := P.op p0 p65
  have h48 : P.op p0 p65 = p46 := rfl
  let p45 := P.op p1 p65
  have h49 : P.op p1 p65 = p45 := rfl
  let p63 := P.op p0 p45
  have h50 : P.op p0 p45 = p63 := rfl
  let p64 := P.op p1 p46
  have h51 : P.op p1 p46 = p64 := rfl
  let p47 := P.op p0 p64
  have h52 : P.op p0 p64 = p47 := rfl
  let p37 := P.op p3 p26
  have h53 : P.op p3 p26 = p37 := rfl
  let p74 := P.op p0 p37
  have h54 : P.op p0 p37 = p74 := rfl
  let p73 := P.op p1 p37
  have h55 : P.op p1 p37 = p73 := rfl
  let p38 := P.op p0 p73
  have h56 : P.op p0 p73 = p38 := rfl
  let p36 := P.op p1 p74
  have h57 : P.op p1 p74 = p36 := rfl
  let p72 := P.op p0 p36
  have h58 : P.op p0 p36 = p72 := rfl
  let p32 := P.op p9 p25
  have h59 : P.op p9 p25 = p32 := rfl
  let p61 := P.op p0 p32
  have h60 : P.op p0 p32 = p61 := rfl
  let p60 := P.op p1 p32
  have h61 : P.op p1 p32 = p60 := rfl
  let p30 := P.op p0 p60
  have h62 : P.op p0 p60 = p30 := rfl
  let p31 := P.op p1 p61
  have h63 : P.op p1 p61 = p31 := rfl
  let p62 := P.op p0 p31
  have h64 : P.op p0 p31 = p62 := rfl
  let p58 := P.op p3 p32
  have h65 : P.op p3 p32 = p58 := rfl
  let p35 := P.op p0 p58
  have h66 : P.op p0 p58 = p35 := rfl
  let p34 := P.op p1 p58
  have h67 : P.op p1 p58 = p34 := rfl
  let p59 := P.op p0 p34
  have h68 : P.op p0 p34 = p59 := rfl
  let p57 := P.op p1 p35
  have h69 : P.op p1 p35 = p57 := rfl
  let p33 := P.op p0 p57
  have h70 : P.op p0 p57 = p33 := rfl
  let p29 := P.op p3 p61
  have h71 : P.op p3 p61 = p29 := rfl
  let p55 := P.op p0 p29
  have h72 : P.op p0 p29 = p55 := rfl
  let p54 := P.op p1 p29
  have h73 : P.op p1 p29 = p54 := rfl
  let p27 := P.op p0 p54
  have h74 : P.op p0 p54 = p27 := rfl
  let p28 := P.op p1 p55
  have h75 : P.op p1 p55 = p28 := rfl
  let p56 := P.op p0 p28
  have h76 : P.op p0 p28 = p56 := rfl
  have h77 : P.op p2 p6 = p4 := P.forward h0 h1 h3 h4
  have h78 : P.op p2 p18 = p10 := P.forward h0 h2 h5 h6
  have h80 : P.op p2 p3 = p7 := P.forward h0 (P.turn h1) h7 h8
  have h81 : P.op p2 p9 = p19 := P.forward h0 (P.turn h2) h9 h10
  have h82 : P.op p2 p12 = p25 := P.forward h0 h12 h13 h14
  have h83 : P.op p2 p24 = p13 := P.forward h0 (P.turn h12) h15 h16
  have h84 : P.op p2 p21 = p16 := P.forward h0 h18 h19 h20
  have h85 : P.op p2 p15 = p22 := P.forward h0 (P.turn h18) h21 h22
  have h86 : P.op p2 p77 = p44 := P.forward h0 h24 h25 h26
  have h87 : P.op p2 p43 = p75 := P.forward h0 (P.turn h24) h27 h28
  have h88 : P.op p2 p67 = p51 := P.forward h0 h30 h31 h32
  have h89 : P.op p2 p53 = p68 := P.forward h0 (P.turn h30) h33 h34
  have h90 : P.op p2 p41 = p80 := P.forward h0 h36 h37 h38
  have h91 : P.op p2 p79 = p39 := P.forward h0 (P.turn h36) h39 h40
  have h92 : P.op p2 p49 = p69 := P.forward h0 h42 h43 h44
  have h93 : P.op p2 p71 = p50 := P.forward h0 (P.turn h42) h45 h46
  have h94 : P.op p2 p46 = p63 := P.forward h0 h48 h49 h50
  have h95 : P.op p2 p65 = p47 := P.forward h0 (P.turn h48) h51 h52
  have h96 : P.op p2 p74 = p38 := P.forward h0 h54 h55 h56
  have h97 : P.op p2 p37 = p72 := P.forward h0 (P.turn h54) h57 h58
  have h98 : P.op p2 p61 = p30 := P.forward h0 h60 h61 h62
  have h99 : P.op p2 p32 = p62 := P.forward h0 (P.turn h60) h63 h64
  have h100 : P.op p2 p35 = p59 := P.forward h0 h66 h67 h68
  have h101 : P.op p2 p58 = p33 := P.forward h0 (P.turn h66) h69 h70
  have h102 : P.op p2 p55 = p27 := P.forward h0 h72 h73 h74
  have h103 : P.op p2 p29 = p56 := P.forward h0 (P.turn h72) h75 h76
  have h104 : P.op p6 p18 = p12 := P.forward h1 h2 h11 h12
  have h105 : P.op p6 p9 = p21 := P.forward h1 (P.turn h2) h17 h18
  have h106 : P.op p6 p10 = p77 := P.forward h1 h6 h23 h24
  have h107 : P.op p6 p20 = p67 := P.forward h1 (P.turn h6) h29 h30
  have h108 : P.op p6 p19 = p41 := P.forward h1 h10 h35 h36
  have h109 : P.op p6 p11 = p49 := P.forward h1 (P.turn h10) h41 h42
  have h110 : P.op p6 p14 = p46 := P.forward h1 (P.turn h14) h47 h48
  have h111 : P.op p6 p13 = p74 := P.forward h1 h16 h53 h54
  have h112 : P.op p6 p61 = p35 := P.forward h1 h60 h65 h66
  have h113 : P.op p6 p32 = p55 := P.forward h1 (P.turn h60) h71 h72
  have h114 : P.op p18 p14 = p61 := P.forward h2 (P.turn h14) h59 h60
  have h116 : P.op p2 p8 = p5 := P.forward (P.swap h0) h3 h1 h7
  have h117 : P.op p2 p20 = p11 := P.forward (P.swap h0) h5 h2 h9
  have h119 : P.op p1 p4 = p7 := P.backward (P.swap h0) (P.turn h3) h4 h80
  have h120 : P.op p1 p10 = p19 := P.backward (P.swap h0) (P.turn h5) h6 h81
  have h121 : P.op p2 p14 = p26 := P.forward (P.swap h0) h13 h12 h15
  have h122 : P.op p1 p25 = p13 := P.backward (P.swap h0) (P.turn h13) h14 h83
  have h123 : P.op p2 p23 = p17 := P.forward (P.swap h0) h19 h18 h21
  have h124 : P.op p1 p16 = p22 := P.backward (P.swap h0) (P.turn h19) h20 h85
  have h125 : P.op p2 p76 = p42 := P.forward (P.swap h0) h25 h24 h27
  have h126 : P.op p1 p44 = p75 := P.backward (P.swap h0) (P.turn h25) h26 h87
  have h127 : P.op p2 p66 = p52 := P.forward (P.swap h0) h31 h30 h33
  have h128 : P.op p1 p51 = p68 := P.backward (P.swap h0) (P.turn h31) h32 h89
  have h129 : P.op p2 p40 = p78 := P.forward (P.swap h0) h37 h36 h39
  have h130 : P.op p1 p80 = p39 := P.backward (P.swap h0) (P.turn h37) h38 h91
  have h131 : P.op p2 p48 = p70 := P.forward (P.swap h0) h43 h42 h45
  have h132 : P.op p1 p69 = p50 := P.backward (P.swap h0) (P.turn h43) h44 h93
  have h133 : P.op p2 p45 = p64 := P.forward (P.swap h0) h49 h48 h51
  have h134 : P.op p1 p63 = p47 := P.backward (P.swap h0) (P.turn h49) h50 h95
  have h135 : P.op p2 p73 = p36 := P.forward (P.swap h0) h55 h54 h57
  have h136 : P.op p1 p38 = p72 := P.backward (P.swap h0) (P.turn h55) h56 h97
  have h138 : P.op p1 p30 = p62 := P.backward (P.swap h0) (P.turn h61) h62 h99
  have h139 : P.op p2 p34 = p57 := P.forward (P.swap h0) h67 h66 h69
  have h140 : P.op p1 p59 = p33 := P.backward (P.swap h0) (P.turn h67) h68 h101
  have h142 : P.op p1 p27 = p56 := P.backward (P.swap h0) (P.turn h73) h74 h103
  have h145 : P.op p8 p9 = p76 := P.forward h3 (P.turn h5) h23 h25
  have h146 : P.op p8 p19 = p66 := P.forward h3 h120 h29 h31
  have h147 : P.op p8 p18 = p40 := P.forward h3 (P.turn h9) h35 h37
  have h148 : P.op p8 p10 = p48 := P.forward h3 (P.turn h120) h41 h43
  have h149 : P.op p8 p13 = p45 := P.forward h3 h122 h47 h49
  have h150 : P.op p8 p12 = p73 := P.forward h3 (P.turn h15) h53 h55
  have h151 : P.op p8 p60 = p34 := P.forward h3 h61 h65 h67
  have h152 : P.op p8 p31 = p54 := P.forward h3 h63 h71 h73
  have h153 : P.op p20 p5 = p17 := P.forward h5 h7 (P.swap h105) h21
  have h154 : P.op p20 p13 = p60 := P.forward h5 h122 h59 h61
  have h155 : P.op p5 p11 = p26 := P.forward h7 h9 h104 h15
  have h156 : P.op p5 p9 = p52 := P.forward h7 (P.turn h5) h107 h33
  have h158 : P.op p5 p18 = p70 := P.forward h7 (P.turn h9) h109 h45
  have h160 : P.op p5 p24 = p64 := P.forward h7 (P.turn h13) h110 h51
  have h162 : P.op p5 p60 = p28 := P.forward h7 h61 h113 h75
  have h164 : P.op p11 p24 = p31 := P.forward h9 (P.turn h13) h114 h63
  have h166 : P.op p6 p8 = p7 := P.forward (P.swap h1) (P.swap h3) h0 (P.swap h80)
  have h167 : P.op p6 p24 = p15 := P.forward (P.swap h1) h11 h2 h17
  have h169 : P.op p3 p4 = p5 := P.backward (P.swap h1) (P.turn (P.swap h3)) h4 (P.swap h7)
  have h172 : P.op p3 p12 = p21 := P.backward (P.swap h1) (P.turn h11) h12 h105
  have h173 : P.op p3 p77 = p67 := P.backward (P.swap h1) (P.turn h23) h24 h107
  have h174 : P.op p3 p41 = p49 := P.backward (P.swap h1) (P.turn h35) h36 h109
  have h176 : P.op p3 p35 = p55 := P.backward (P.swap h1) (P.turn h65) h66 h113
  have h179 : P.op p8 p15 = p79 := P.forward (P.swap h3) h17 h9 h35
  have h180 : P.op p8 p53 = p71 := P.forward (P.swap h3) h29 h120 h41
  have h181 : P.op p3 p14 = p76 := P.backward (P.swap h3) (P.turn h11) h13 h145
  have h182 : P.op p8 p21 = p37 := P.forward (P.swap h3) h172 h15 h53
  have h183 : P.op p3 p23 = p40 := P.backward (P.swap h3) (P.turn h17) h19 h147
  have h184 : P.op p3 p17 = p73 := P.backward (P.swap h3) (P.turn h172) h21 h150
  have h185 : P.op p3 p66 = p48 := P.backward (P.swap h3) (P.turn h29) h31 h148
  have h187 : P.op p24 p7 = p71 := P.forward h11 (P.swap h80) (P.swap h81) h41
  have h188 : P.op p24 p65 = p58 := P.forward h11 h47 h59 h65
  have h190 : P.op p7 p15 = p53 := P.forward (P.swap h80) h17 h78 h29
  have h191 : P.op p7 p43 = p79 := P.forward (P.swap h80) h23 h117 h35
  have h192 : P.op p7 p21 = p65 := P.forward (P.swap h80) h172 h82 h47
  have h193 : P.op p7 p76 = p37 := P.forward (P.swap h80) h181 h121 h53
  have h194 : P.op p7 p40 = p73 := P.forward (P.swap h80) h183 h123 h184
  have h195 : P.op p3 p46 = p44 := P.backward (P.turn (P.swap h1)) h181 h110 h26
  have h196 : P.op p15 p76 = p29 := P.forward h17 h181 h114 h71
  have h197 : P.op p43 p4 = p73 := P.forward h23 (P.turn h169) h153 h184
  have h198 : P.op p4 p79 = p37 := P.forward (P.turn h169) h35 h155 h53
  have h199 : P.op p76 p6 = p65 := P.forward h181 (P.swap h1) (P.swap h14) h47
  have h200 : P.op p67 p7 = p46 := P.forward h173 (P.swap h80) (P.swap h86) (P.turn h195)
  have h201 : P.op p25 p6 = p44 := P.forward (P.turn h47) (P.swap h1) (P.swap h48) h195
  have h203 : P.op p18 p20 = p19 := P.forward (P.swap h2) (P.swap h5) h0 (P.swap h81)
  have h206 : P.op p9 p10 = p11 := P.backward (P.swap h2) (P.turn (P.swap h5)) h6 (P.swap h9)
  have h207 : P.op p9 p12 = p15 := P.backward (P.swap h2) (P.turn (P.swap h11)) h12 (P.swap h17)
  have h208 : P.op p9 p44 = p40 := P.backward (P.swap h2) (P.turn (P.swap h145)) h26 (P.swap h147)
  have h209 : P.op p9 p68 = p70 := P.backward (P.swap h2) (P.turn (P.swap h156)) h34 (P.swap h158)
  have h212 : P.op p20 p21 = p52 := P.forward (P.swap h5) (P.swap h105) h7 (P.swap h156)
  have h213 : P.op p9 p14 = p43 := P.backward (P.swap h5) (P.turn (P.swap h11)) h13 (P.swap h23)
  have h214 : P.op p9 p17 = p67 := P.backward (P.swap h5) (P.turn (P.swap h105)) h21 (P.swap h107)
  have h216 : P.op p9 p53 = p31 := P.backward (P.swap h11) h206 h29 (P.swap h164)
  have h217 : P.op p9 p71 = p13 := P.backward (P.swap h11) (P.turn (P.swap h81)) h41 (P.swap h83)
  have h220 : P.op p19 p15 = p32 := P.forward (P.swap h81) h207 h82 h59
  have h221 : P.op p9 p16 = p41 := P.backward (P.swap h81) (P.turn (P.swap h105)) h84 (P.swap h108)
  have h222 : P.op p9 p42 = p66 := P.backward (P.swap h81) (P.turn (P.swap h145)) h125 (P.swap h146)
  have h225 : P.op p21 p32 = p40 := P.forward (P.swap h105) h59 (P.swap h201) h208
  have h227 : P.op p9 p65 = p37 := P.backward (P.swap h105) (P.turn (P.swap h145)) (P.swap h199) (P.swap h182)
  have h228 : P.op p9 p61 = p77 := P.backward (P.turn (P.swap h2)) h213 h114 h24
  have h230 : P.op p9 p73 = p29 := P.backward (P.swap h145) h207 h150 (P.swap h196)
  have h231 : P.op p76 p31 = p13 := P.forward (P.swap h145) h216 h180 h217
  have h232 : P.op p9 p60 = p48 := P.backward (P.turn (P.swap h5)) (P.turn h217) h154 h43
  have h233 : P.op p11 p21 = p61 := P.forward h206 (P.swap h105) (P.swap h106) (P.turn h228)
  have h234 : P.op p11 p76 = p60 := P.forward h206 (P.swap h145) (P.swap h148) (P.turn h232)
  have h235 : P.op p9 p58 = p26 := P.backward (P.turn (P.swap h11)) h227 h188 (P.turn h53)
  have h238 : P.op p43 p19 = p58 := P.forward h213 (P.swap h81) (P.swap h121) (P.turn h235)
  have h240 : P.op p32 p24 = p37 := P.forward h59 (P.swap h11) (P.swap h47) h227
  have h243 : P.op p58 p52 = p10 := P.forward (P.turn h235) (P.swap h156) (P.swap (P.turn h155)) (P.turn h206)
  have h245 : P.op p61 p20 = p66 := P.forward (P.turn h228) (P.swap h5) (P.swap h27) h222
  have h247 : P.op p61 p19 = p40 := P.forward (P.turn h228) (P.swap h81) (P.swap h86) h208
  have h248 : P.op p31 p18 = p17 := P.forward h216 (P.swap h2) (P.swap h30) (P.turn h214)
  have h252 : P.op p65 p20 = p29 := P.forward (P.turn h227) (P.swap h5) (P.swap h55) h230
  have h254 : P.op p25 p20 = p48 := P.forward (P.turn h59) (P.swap h5) (P.swap h61) h232
  have h255 : P.op p25 p24 = p26 := P.forward (P.turn h59) (P.swap h11) (P.swap h65) h235
  have h263 : P.op p7 p18 = p68 := P.forward h80 (P.turn h78) h29 h89
  have h265 : P.op p7 p9 = p50 := P.forward h80 (P.turn h81) h41 h93
  have h272 : P.op p7 p44 = p51 := P.forward h80 h86 h173 h88
  have h280 : P.op p19 p25 = p22 := P.forward h81 h82 h207 h85
  have h284 : P.op p19 p24 = p50 := P.forward h81 (P.turn h83) (P.turn h217) h93
  have h289 : P.op p19 p47 = p72 := P.forward h81 h95 h227 h97
  have h294 : P.op p4 p18 = p44 := P.forward h77 (P.turn h78) h106 h86
  have h295 : P.op p4 p20 = p69 := P.forward h77 (P.turn h117) h109 h92
  have h296 : P.op p4 p9 = p80 := P.forward h77 (P.turn h81) h108 h90
  have h298 : P.op p4 p26 = p63 := P.forward h77 h121 h110 h94
  have h304 : P.op p4 p62 = p27 := P.forward h77 h99 h113 h102
  have h305 : P.op p4 p30 = p59 := P.forward h77 h98 h112 h100
  have h317 : P.op p5 p22 = p39 := P.forward h116 h85 h179 h91
  have h318 : P.op p5 p16 = p72 := P.forward h116 h84 h182 h97
  have h320 : P.op p6 p75 = p36 := P.forward (P.turn h77) h87 (P.swap h197) h135
  have h321 : P.op p6 p39 = p72 := P.forward (P.turn h77) h91 h198 h97
  have h324 : P.op p11 p12 = p70 := P.forward h117 (P.turn h82) (P.swap h254) h131
  have h326 : P.op p11 p16 = p66 := P.forward h117 h84 h212 (P.turn h127)
  have h328 : P.op p11 p52 = p30 := P.forward h117 h127 (P.turn (P.swap h245)) h98
  have h330 : P.op p11 p47 = p56 := P.forward h117 h95 (P.swap h252) h103
  have h331 : P.op p18 p66 = p33 := P.forward (P.turn h78) (P.turn h127) (P.swap (P.turn (P.swap h243))) h101
  have h332 : P.op p3 p13 = p50 := P.forward (P.turn h80) h83 (P.swap h187) h93
  have h333 : P.op p3 p22 = p68 := P.forward (P.turn h80) h85 h190 h89
  have h334 : P.op p3 p16 = p47 := P.forward (P.turn h80) h84 h192 h95
  have h335 : P.op p3 p75 = p39 := P.forward (P.turn h80) h87 h191 h91
  have h336 : P.op p3 p42 = p72 := P.forward (P.turn h80) h125 h193 h97
  have h337 : P.op p3 p51 = p63 := P.forward (P.turn h80) h88 (P.swap h200) h94
  have h338 : P.op p3 p78 = p36 := P.forward (P.turn h80) h129 h194 h135
  have h340 : P.op p9 p22 = p62 := P.forward (P.turn h81) h85 h220 h99
  have h341 : P.op p9 p75 = p33 := P.forward (P.turn h81) h87 (P.swap h238) h101
  have h342 : P.op p9 p78 = p30 := P.forward (P.turn h81) h129 (P.turn (P.swap h247)) h98
  have h344 : P.op p13 p12 = p14 := P.forward h83 (P.turn h82) (P.swap h255) (P.turn h121)
  have h349 : P.op p13 p72 = p62 := P.forward h83 h97 (P.turn (P.swap h240)) h99
  have h357 : P.op p6 p42 = p78 := P.backward (P.swap (P.turn h1)) h320 (P.turn h28) (P.turn h338)
  have h358 : P.op p6 p37 = p50 := P.backward (P.swap (P.turn h1)) (P.turn h111) (P.turn h54) h332
  have h363 : P.op p6 p26 = p70 := P.backward (P.swap h7) (P.turn h104) h15 h158
  have h365 : P.op p6 p23 = p64 := P.backward (P.swap h7) (P.turn h167) h19 h160
  have h366 : P.op p6 p17 = p52 := P.backward (P.swap h7) (P.turn h105) h21 h156
  have h368 : P.op p6 p80 = p16 := P.backward (P.swap h7) h321 (P.turn h130) (P.turn h318)
  have h370 : P.op p6 p38 = p22 := P.backward (P.swap h7) (P.turn h321) (P.turn h136) (P.turn h317)
  have h371 : P.op p6 p40 = p47 := P.backward (P.swap (P.turn (P.swap h1))) h365 h183 h52
  have h383 : P.op p4 p15 = p74 := P.forward (P.swap h77) h167 h83 h111
  have h388 : P.op p6 p51 = p69 := P.backward (P.swap h77) (P.turn h107) h88 h295
  have h390 : P.op p6 p48 = p63 := P.backward (P.swap h77) (P.turn h363) (P.turn h131) h298
  have h402 : P.op p67 p44 = p63 := P.forward h107 (P.swap h201) (P.swap h254) h390
  have h417 : P.op p8 p25 = p69 := P.forward (P.turn h166) (P.turn (P.swap h201)) h272 h388
  have h421 : P.op p49 p18 = p26 := P.forward h109 (P.turn h104) h324 (P.turn h363)
  have h423 : P.op p49 p9 = p35 := P.forward h109 (P.turn h105) h233 h112
  have h426 : P.op p41 p15 = p37 := P.forward h108 h167 h284 (P.turn h358)
  have h427 : P.op p41 p44 = p38 := P.forward h108 (P.swap h201) h280 (P.turn h370)
  have h441 : P.op p15 p50 = p55 := P.forward h167 h358 (P.turn (P.swap h240)) h113
  have h442 : P.op p18 p46 = p74 := P.forward (P.turn h104) h110 (P.turn (P.swap h344)) h111
  have h444 : P.op p70 p3 = p74 := P.forward h363 (P.swap (P.turn h1)) (P.swap h16) h111
  have h447 : P.op p9 p47 = p55 := P.forward (P.turn h105) h371 (P.turn h225) h113
  have h448 : P.op p64 p3 = p80 := P.forward h365 (P.swap (P.turn h1)) (P.swap h20) (P.turn h368)
  have h451 : P.op p52 p3 = p38 := P.forward h366 (P.swap (P.turn h1)) (P.swap h22) (P.turn h370)
  have h457 : P.op p6 p66 = p45 := P.backward h390 (P.swap (P.turn (P.swap h1))) (P.swap (P.turn h185)) (P.swap (P.turn h50))
  have h463 : P.op p35 p67 = p45 := P.forward h112 h107 h245 h457
  have h464 : P.op p18 p13 = p35 := P.backward (P.swap (P.turn h2)) (P.turn (P.swap h421)) h16 (P.swap h423)
  have h465 : P.op p18 p22 = p53 := P.backward (P.swap (P.turn h2)) (P.turn (P.swap h248)) h22 (P.turn h216)
  have h466 : P.op p18 p76 = p80 := P.backward (P.swap (P.turn h2)) (P.turn (P.swap h294)) (P.turn h26) (P.swap h296)
  have h467 : P.op p18 p67 = p62 := P.backward (P.swap (P.turn h2)) (P.turn h465) h30 h340
  have h468 : P.op p18 p51 = p75 := P.backward (P.swap (P.turn h2)) h331 h32 (P.turn h341)
  have h469 : P.op p18 p52 = p50 := P.backward (P.swap (P.turn h2)) (P.turn (P.swap h263)) (P.turn h34) (P.swap h265)
  have h470 : P.op p18 p57 = p42 := P.backward (P.swap (P.turn h2)) (P.turn h331) (P.turn h70) (P.turn h222)
  have h473 : P.op p18 p23 = p79 := P.backward (P.swap h9) (P.turn (P.swap h17)) h19 (P.swap h35)
  have h476 : P.op p18 p39 = p60 := P.backward (P.swap h9) (P.turn h466) h130 h234
  have h477 : P.op p18 p69 = p30 := P.backward (P.swap h9) (P.turn h469) (P.turn h132) h328
  have h481 : P.op p18 p59 = p16 := P.backward (P.swap h9) (P.turn h331) (P.turn h140) (P.turn h326)
  have h482 : P.op p15 p61 = p80 := P.forward (P.swap h17) h114 h181 h466
  have h485 : P.op p18 p38 = p55 := P.backward (P.swap h17) h469 (P.swap h451) h441
  have h486 : P.op p18 p64 = p29 := P.backward (P.swap h17) (P.turn h466) (P.turn (P.swap h448)) h196
  have h490 : P.op p18 p41 = p34 := P.backward (P.swap (P.turn (P.swap h2))) (P.turn h481) h221 (P.turn h68)
  have h491 : P.op p18 p48 = p78 := P.backward (P.swap (P.turn (P.swap h2))) (P.turn h476) h232 (P.turn h40)
  have h492 : P.op p18 p73 = p47 := P.backward (P.swap (P.turn (P.swap h2))) (P.turn h486) (P.turn h230) h52
  have h500 : P.op p10 p46 = p55 := P.forward (P.swap h78) (P.turn h442) h96 h485
  have h510 : P.op p12 p57 = p48 := P.forward (P.swap h104) (P.turn h470) h357 (P.turn h491)
  have h538 : P.op p18 p27 = p63 := P.backward (P.swap h294) (P.turn h467) h304 (P.swap h402)
  have h568 : P.op p18 p56 = p37 := P.backward (P.turn (P.swap h9)) (P.turn h492) h330 (P.turn h55)
  have h589 : P.op p18 p72 = p45 := P.backward h464 (P.turn h467) (P.turn h349) h463
  have h590 : P.op p3 p34 = p56 := P.forward (P.turn (P.swap h17)) h490 (P.swap h426) (P.turn h568)
  have h595 : P.op p79 p9 = p59 := P.forward h473 (P.swap (P.turn h2)) (P.swap h20) (P.turn h481)
  have h609 : P.op p4 p34 = p55 := P.forward (P.turn (P.swap h294)) h490 (P.swap h427) h485
  have h610 : P.op p57 p9 = p51 := P.forward (P.turn h470) (P.swap (P.turn h2)) (P.swap h28) (P.turn h468)
  have h623 : P.op p23 p9 = p34 := P.forward (P.turn h473) (P.swap (P.turn h2)) (P.swap h36) h490
  have h640 : P.op p72 p9 = p27 := P.forward (P.turn h589) (P.swap (P.turn h2)) (P.swap h50) (P.turn h538)
  have h641 : P.op p72 p10 = p29 := P.forward (P.turn h589) (P.swap h78) (P.swap h133) h486
  have h644 : P.op p73 p20 = p45 := P.forward (P.turn h492) (P.turn h203) (P.swap h289) h589
  have h645 : P.op p56 p9 = p46 := P.forward (P.turn h568) (P.swap (P.turn h2)) (P.swap h54) (P.turn h442)
  have h651 : P.op p39 p9 = p69 := P.forward (P.turn h476) (P.swap (P.turn h2)) (P.swap h62) (P.turn h477)
  have h657 : P.op p64 p9 = p38 := P.forward (P.turn h486) (P.swap (P.turn h2)) (P.swap h72) (P.turn h485)
  have h665 : P.op p8 p30 = p55 := P.backward (P.swap h4) h151 h62 h609
  have h666 : P.op p8 p29 = p59 := P.backward (P.swap h4) (P.turn h665) (P.turn h72) h305
  have h667 : P.op p3 p69 = p45 := P.forward (P.swap (P.turn h3)) h417 h122 h149
  have h668 : P.op p8 p32 = p56 := P.backward (P.swap (P.turn h3)) h151 (P.turn h61) h590
  have h669 : P.op p8 p62 = p35 := P.backward (P.swap (P.turn h3)) h665 h138 (P.turn h176)
  have h670 : P.op p8 p33 = p61 := P.backward (P.swap (P.turn h3)) (P.turn h666) h140 (P.turn h71)
  have h671 : P.op p3 p59 = p31 := P.forward (P.swap (P.turn h3)) h666 h73 (P.turn h152)
  have h672 : P.op p8 p27 = p58 := P.backward (P.swap (P.turn h3)) (P.turn h668) (P.turn h142) h65
  have h693 : P.op p8 p57 = p28 := P.backward (P.swap h116) (P.turn h151) h139 h162
  have h794 : P.op p73 p10 = p28 := P.forward h150 (P.turn h148) (P.turn h510) h693
  have h813 : P.op p45 p9 = p54 := P.forward h149 (P.turn h145) (P.swap (P.turn h231)) h152
  have h874 : P.op p33 p3 = p54 := P.forward (P.turn h670) (P.swap (P.turn h3)) (P.swap h63) h152
  have h877 : P.op p27 p3 = p60 := P.forward (P.turn h672) (P.swap (P.turn h3)) (P.swap h67) (P.turn h151)
  have h878 : P.op p62 p3 = p28 := P.forward (P.turn h669) (P.swap (P.turn h3)) (P.swap h69) h693
  have h882 : P.op p28 p4 = p61 := P.forward h693 (P.swap h4) (P.swap h70) h670
  have h884 : P.op p30 p3 = p57 := P.forward (P.turn h665) (P.swap (P.turn h3)) (P.swap h75) (P.turn h693)
  have h974 : P.op p74 p9 = p28 := P.forward h383 (P.turn h296) (P.turn h482) (P.turn (P.swap h882))
  have h1038 : P.op p20 p46 = p72 := P.backward (P.swap h6) (P.swap h252) h48 (P.turn (P.swap h641))
  have h1039 : P.op p20 p63 = p28 := P.backward (P.swap h6) (P.turn (P.swap h644)) h50 (P.swap h794)
  have h1042 : P.op p20 p36 = p55 := P.backward (P.swap h6) (P.turn h1038) (P.turn h58) h500
  have h1045 : P.op p9 p36 = p63 := P.forward (P.swap (P.turn h5)) (P.turn h1042) h75 (P.turn h1039)
  let xs := [p0, p1, p3, p9, p2, p6, p18, p8, p4, p20, p10, p5, p7, p11, p19, p24, p12, p14, p25, p26, p13, p15, p21, p23, p16, p17, p22, p43, p77, p76, p44, p42, p75, p53, p67, p66, p51, p52, p68, p79, p41, p40, p80, p78, p39, p71, p49, p48, p69, p70, p50, p65, p46, p45, p63, p64, p47, p37, p74, p73, p38, p36, p72, p32, p61, p60, p30, p31, p62, p58, p35, p34, p59, p57, p33, p29, p55, p54, p27, p28, p56]
  let S : Set L := {x | x ∈ xs}
  have m0 : p0 ∈ S := List.mem_iff_get.mpr ⟨⟨0, by change 0 < 81; decide⟩, rfl⟩
  have m1 : p1 ∈ S := List.mem_iff_get.mpr ⟨⟨1, by change 1 < 81; decide⟩, rfl⟩
  have m3 : p3 ∈ S := List.mem_iff_get.mpr ⟨⟨2, by change 2 < 81; decide⟩, rfl⟩
  have m9 : p9 ∈ S := List.mem_iff_get.mpr ⟨⟨3, by change 3 < 81; decide⟩, rfl⟩
  have m2 : p2 ∈ S := List.mem_iff_get.mpr ⟨⟨4, by change 4 < 81; decide⟩, rfl⟩
  have m6 : p6 ∈ S := List.mem_iff_get.mpr ⟨⟨5, by change 5 < 81; decide⟩, rfl⟩
  have m18 : p18 ∈ S := List.mem_iff_get.mpr ⟨⟨6, by change 6 < 81; decide⟩, rfl⟩
  have m8 : p8 ∈ S := List.mem_iff_get.mpr ⟨⟨7, by change 7 < 81; decide⟩, rfl⟩
  have m4 : p4 ∈ S := List.mem_iff_get.mpr ⟨⟨8, by change 8 < 81; decide⟩, rfl⟩
  have m20 : p20 ∈ S := List.mem_iff_get.mpr ⟨⟨9, by change 9 < 81; decide⟩, rfl⟩
  have m10 : p10 ∈ S := List.mem_iff_get.mpr ⟨⟨10, by change 10 < 81; decide⟩, rfl⟩
  have m5 : p5 ∈ S := List.mem_iff_get.mpr ⟨⟨11, by change 11 < 81; decide⟩, rfl⟩
  have m7 : p7 ∈ S := List.mem_iff_get.mpr ⟨⟨12, by change 12 < 81; decide⟩, rfl⟩
  have m11 : p11 ∈ S := List.mem_iff_get.mpr ⟨⟨13, by change 13 < 81; decide⟩, rfl⟩
  have m19 : p19 ∈ S := List.mem_iff_get.mpr ⟨⟨14, by change 14 < 81; decide⟩, rfl⟩
  have m24 : p24 ∈ S := List.mem_iff_get.mpr ⟨⟨15, by change 15 < 81; decide⟩, rfl⟩
  have m12 : p12 ∈ S := List.mem_iff_get.mpr ⟨⟨16, by change 16 < 81; decide⟩, rfl⟩
  have m14 : p14 ∈ S := List.mem_iff_get.mpr ⟨⟨17, by change 17 < 81; decide⟩, rfl⟩
  have m25 : p25 ∈ S := List.mem_iff_get.mpr ⟨⟨18, by change 18 < 81; decide⟩, rfl⟩
  have m26 : p26 ∈ S := List.mem_iff_get.mpr ⟨⟨19, by change 19 < 81; decide⟩, rfl⟩
  have m13 : p13 ∈ S := List.mem_iff_get.mpr ⟨⟨20, by change 20 < 81; decide⟩, rfl⟩
  have m15 : p15 ∈ S := List.mem_iff_get.mpr ⟨⟨21, by change 21 < 81; decide⟩, rfl⟩
  have m21 : p21 ∈ S := List.mem_iff_get.mpr ⟨⟨22, by change 22 < 81; decide⟩, rfl⟩
  have m23 : p23 ∈ S := List.mem_iff_get.mpr ⟨⟨23, by change 23 < 81; decide⟩, rfl⟩
  have m16 : p16 ∈ S := List.mem_iff_get.mpr ⟨⟨24, by change 24 < 81; decide⟩, rfl⟩
  have m17 : p17 ∈ S := List.mem_iff_get.mpr ⟨⟨25, by change 25 < 81; decide⟩, rfl⟩
  have m22 : p22 ∈ S := List.mem_iff_get.mpr ⟨⟨26, by change 26 < 81; decide⟩, rfl⟩
  have m43 : p43 ∈ S := List.mem_iff_get.mpr ⟨⟨27, by change 27 < 81; decide⟩, rfl⟩
  have m77 : p77 ∈ S := List.mem_iff_get.mpr ⟨⟨28, by change 28 < 81; decide⟩, rfl⟩
  have m76 : p76 ∈ S := List.mem_iff_get.mpr ⟨⟨29, by change 29 < 81; decide⟩, rfl⟩
  have m44 : p44 ∈ S := List.mem_iff_get.mpr ⟨⟨30, by change 30 < 81; decide⟩, rfl⟩
  have m42 : p42 ∈ S := List.mem_iff_get.mpr ⟨⟨31, by change 31 < 81; decide⟩, rfl⟩
  have m75 : p75 ∈ S := List.mem_iff_get.mpr ⟨⟨32, by change 32 < 81; decide⟩, rfl⟩
  have m53 : p53 ∈ S := List.mem_iff_get.mpr ⟨⟨33, by change 33 < 81; decide⟩, rfl⟩
  have m67 : p67 ∈ S := List.mem_iff_get.mpr ⟨⟨34, by change 34 < 81; decide⟩, rfl⟩
  have m66 : p66 ∈ S := List.mem_iff_get.mpr ⟨⟨35, by change 35 < 81; decide⟩, rfl⟩
  have m51 : p51 ∈ S := List.mem_iff_get.mpr ⟨⟨36, by change 36 < 81; decide⟩, rfl⟩
  have m52 : p52 ∈ S := List.mem_iff_get.mpr ⟨⟨37, by change 37 < 81; decide⟩, rfl⟩
  have m68 : p68 ∈ S := List.mem_iff_get.mpr ⟨⟨38, by change 38 < 81; decide⟩, rfl⟩
  have m79 : p79 ∈ S := List.mem_iff_get.mpr ⟨⟨39, by change 39 < 81; decide⟩, rfl⟩
  have m41 : p41 ∈ S := List.mem_iff_get.mpr ⟨⟨40, by change 40 < 81; decide⟩, rfl⟩
  have m40 : p40 ∈ S := List.mem_iff_get.mpr ⟨⟨41, by change 41 < 81; decide⟩, rfl⟩
  have m80 : p80 ∈ S := List.mem_iff_get.mpr ⟨⟨42, by change 42 < 81; decide⟩, rfl⟩
  have m78 : p78 ∈ S := List.mem_iff_get.mpr ⟨⟨43, by change 43 < 81; decide⟩, rfl⟩
  have m39 : p39 ∈ S := List.mem_iff_get.mpr ⟨⟨44, by change 44 < 81; decide⟩, rfl⟩
  have m71 : p71 ∈ S := List.mem_iff_get.mpr ⟨⟨45, by change 45 < 81; decide⟩, rfl⟩
  have m49 : p49 ∈ S := List.mem_iff_get.mpr ⟨⟨46, by change 46 < 81; decide⟩, rfl⟩
  have m48 : p48 ∈ S := List.mem_iff_get.mpr ⟨⟨47, by change 47 < 81; decide⟩, rfl⟩
  have m69 : p69 ∈ S := List.mem_iff_get.mpr ⟨⟨48, by change 48 < 81; decide⟩, rfl⟩
  have m70 : p70 ∈ S := List.mem_iff_get.mpr ⟨⟨49, by change 49 < 81; decide⟩, rfl⟩
  have m50 : p50 ∈ S := List.mem_iff_get.mpr ⟨⟨50, by change 50 < 81; decide⟩, rfl⟩
  have m65 : p65 ∈ S := List.mem_iff_get.mpr ⟨⟨51, by change 51 < 81; decide⟩, rfl⟩
  have m46 : p46 ∈ S := List.mem_iff_get.mpr ⟨⟨52, by change 52 < 81; decide⟩, rfl⟩
  have m45 : p45 ∈ S := List.mem_iff_get.mpr ⟨⟨53, by change 53 < 81; decide⟩, rfl⟩
  have m63 : p63 ∈ S := List.mem_iff_get.mpr ⟨⟨54, by change 54 < 81; decide⟩, rfl⟩
  have m64 : p64 ∈ S := List.mem_iff_get.mpr ⟨⟨55, by change 55 < 81; decide⟩, rfl⟩
  have m47 : p47 ∈ S := List.mem_iff_get.mpr ⟨⟨56, by change 56 < 81; decide⟩, rfl⟩
  have m37 : p37 ∈ S := List.mem_iff_get.mpr ⟨⟨57, by change 57 < 81; decide⟩, rfl⟩
  have m74 : p74 ∈ S := List.mem_iff_get.mpr ⟨⟨58, by change 58 < 81; decide⟩, rfl⟩
  have m73 : p73 ∈ S := List.mem_iff_get.mpr ⟨⟨59, by change 59 < 81; decide⟩, rfl⟩
  have m38 : p38 ∈ S := List.mem_iff_get.mpr ⟨⟨60, by change 60 < 81; decide⟩, rfl⟩
  have m36 : p36 ∈ S := List.mem_iff_get.mpr ⟨⟨61, by change 61 < 81; decide⟩, rfl⟩
  have m72 : p72 ∈ S := List.mem_iff_get.mpr ⟨⟨62, by change 62 < 81; decide⟩, rfl⟩
  have m32 : p32 ∈ S := List.mem_iff_get.mpr ⟨⟨63, by change 63 < 81; decide⟩, rfl⟩
  have m61 : p61 ∈ S := List.mem_iff_get.mpr ⟨⟨64, by change 64 < 81; decide⟩, rfl⟩
  have m60 : p60 ∈ S := List.mem_iff_get.mpr ⟨⟨65, by change 65 < 81; decide⟩, rfl⟩
  have m30 : p30 ∈ S := List.mem_iff_get.mpr ⟨⟨66, by change 66 < 81; decide⟩, rfl⟩
  have m31 : p31 ∈ S := List.mem_iff_get.mpr ⟨⟨67, by change 67 < 81; decide⟩, rfl⟩
  have m62 : p62 ∈ S := List.mem_iff_get.mpr ⟨⟨68, by change 68 < 81; decide⟩, rfl⟩
  have m58 : p58 ∈ S := List.mem_iff_get.mpr ⟨⟨69, by change 69 < 81; decide⟩, rfl⟩
  have m35 : p35 ∈ S := List.mem_iff_get.mpr ⟨⟨70, by change 70 < 81; decide⟩, rfl⟩
  have m34 : p34 ∈ S := List.mem_iff_get.mpr ⟨⟨71, by change 71 < 81; decide⟩, rfl⟩
  have m59 : p59 ∈ S := List.mem_iff_get.mpr ⟨⟨72, by change 72 < 81; decide⟩, rfl⟩
  have m57 : p57 ∈ S := List.mem_iff_get.mpr ⟨⟨73, by change 73 < 81; decide⟩, rfl⟩
  have m33 : p33 ∈ S := List.mem_iff_get.mpr ⟨⟨74, by change 74 < 81; decide⟩, rfl⟩
  have m29 : p29 ∈ S := List.mem_iff_get.mpr ⟨⟨75, by change 75 < 81; decide⟩, rfl⟩
  have m55 : p55 ∈ S := List.mem_iff_get.mpr ⟨⟨76, by change 76 < 81; decide⟩, rfl⟩
  have m54 : p54 ∈ S := List.mem_iff_get.mpr ⟨⟨77, by change 77 < 81; decide⟩, rfl⟩
  have m27 : p27 ∈ S := List.mem_iff_get.mpr ⟨⟨78, by change 78 < 81; decide⟩, rfl⟩
  have m28 : p28 ∈ S := List.mem_iff_get.mpr ⟨⟨79, by change 79 < 81; decide⟩, rfl⟩
  have m56 : p56 ∈ S := List.mem_iff_get.mpr ⟨⟨80, by change 80 < 81; decide⟩, rfl⟩
  have r0 : Rows P S p0 xs :=
    P.step (P.idem p0) m0 <|
    P.step h0 m2 <|
    P.step h1 m6 <|
    P.step h2 m18 <|
    P.step (P.turn h0) m1 <|
    P.step (P.turn h1) m3 <|
    P.step (P.turn h2) m9 <|
    P.step h4 m4 <|
    P.step (P.turn h4) m8 <|
    P.step h6 m10 <|
    P.step (P.turn h6) m20 <|
    P.step h8 m7 <|
    P.step (P.turn h8) m5 <|
    P.step h10 m19 <|
    P.step (P.turn h10) m11 <|
    P.step h12 m12 <|
    P.step (P.turn h12) m24 <|
    P.step h14 m25 <|
    P.step (P.turn h14) m14 <|
    P.step h16 m13 <|
    P.step (P.turn h16) m26 <|
    P.step h18 m21 <|
    P.step (P.turn h18) m15 <|
    P.step h20 m16 <|
    P.step (P.turn h20) m23 <|
    P.step h22 m22 <|
    P.step (P.turn h22) m17 <|
    P.step h24 m77 <|
    P.step (P.turn h24) m43 <|
    P.step h26 m44 <|
    P.step (P.turn h26) m76 <|
    P.step h28 m75 <|
    P.step (P.turn h28) m42 <|
    P.step h30 m67 <|
    P.step (P.turn h30) m53 <|
    P.step h32 m51 <|
    P.step (P.turn h32) m66 <|
    P.step h34 m68 <|
    P.step (P.turn h34) m52 <|
    P.step h36 m41 <|
    P.step (P.turn h36) m79 <|
    P.step h38 m80 <|
    P.step (P.turn h38) m40 <|
    P.step h40 m39 <|
    P.step (P.turn h40) m78 <|
    P.step h42 m49 <|
    P.step (P.turn h42) m71 <|
    P.step h44 m69 <|
    P.step (P.turn h44) m48 <|
    P.step h46 m50 <|
    P.step (P.turn h46) m70 <|
    P.step h48 m46 <|
    P.step (P.turn h48) m65 <|
    P.step h50 m63 <|
    P.step (P.turn h50) m45 <|
    P.step h52 m47 <|
    P.step (P.turn h52) m64 <|
    P.step h54 m74 <|
    P.step (P.turn h54) m37 <|
    P.step h56 m38 <|
    P.step (P.turn h56) m73 <|
    P.step h58 m72 <|
    P.step (P.turn h58) m36 <|
    P.step h60 m61 <|
    P.step (P.turn h60) m32 <|
    P.step h62 m30 <|
    P.step (P.turn h62) m60 <|
    P.step h64 m62 <|
    P.step (P.turn h64) m31 <|
    P.step h66 m35 <|
    P.step (P.turn h66) m58 <|
    P.step h68 m59 <|
    P.step (P.turn h68) m34 <|
    P.step h70 m33 <|
    P.step (P.turn h70) m57 <|
    P.step h72 m55 <|
    P.step (P.turn h72) m29 <|
    P.step h74 m27 <|
    P.step (P.turn h74) m54 <|
    P.step h76 m56 <|
    P.step (P.turn h76) m28 <|
    P.doneRows _
  have r1 : Rows P S p1 xs :=
    P.step (P.swap h0) m2 <|
    P.step (P.idem p1) m1 <|
    P.step h3 m8 <|
    P.step h5 m20 <|
    P.step (P.turn (P.swap h0)) m0 <|
    P.step h7 m5 <|
    P.step h9 m11 <|
    P.step (P.turn h3) m3 <|
    P.step h119 m7 <|
    P.step (P.turn h5) m9 <|
    P.step h120 m19 <|
    P.step (P.turn h7) m6 <|
    P.step (P.turn h119) m4 <|
    P.step (P.turn h9) m18 <|
    P.step (P.turn h120) m10 <|
    P.step h13 m14 <|
    P.step h15 m26 <|
    P.step (P.turn h13) m24 <|
    P.step h122 m13 <|
    P.step (P.turn h15) m12 <|
    P.step (P.turn h122) m25 <|
    P.step h19 m23 <|
    P.step h21 m17 <|
    P.step (P.turn h19) m15 <|
    P.step h124 m22 <|
    P.step (P.turn h21) m21 <|
    P.step (P.turn h124) m16 <|
    P.step h25 m76 <|
    P.step h27 m42 <|
    P.step (P.turn h25) m43 <|
    P.step h126 m75 <|
    P.step (P.turn h27) m77 <|
    P.step (P.turn h126) m44 <|
    P.step h31 m66 <|
    P.step h33 m52 <|
    P.step (P.turn h31) m53 <|
    P.step h128 m68 <|
    P.step (P.turn h33) m67 <|
    P.step (P.turn h128) m51 <|
    P.step h37 m40 <|
    P.step h39 m78 <|
    P.step (P.turn h37) m79 <|
    P.step h130 m39 <|
    P.step (P.turn h39) m41 <|
    P.step (P.turn h130) m80 <|
    P.step h43 m48 <|
    P.step h45 m70 <|
    P.step (P.turn h43) m71 <|
    P.step h132 m50 <|
    P.step (P.turn h45) m49 <|
    P.step (P.turn h132) m69 <|
    P.step h49 m45 <|
    P.step h51 m64 <|
    P.step (P.turn h49) m65 <|
    P.step h134 m47 <|
    P.step (P.turn h51) m46 <|
    P.step (P.turn h134) m63 <|
    P.step h55 m73 <|
    P.step h57 m36 <|
    P.step (P.turn h55) m37 <|
    P.step h136 m72 <|
    P.step (P.turn h57) m74 <|
    P.step (P.turn h136) m38 <|
    P.step h61 m60 <|
    P.step h63 m31 <|
    P.step (P.turn h61) m32 <|
    P.step h138 m62 <|
    P.step (P.turn h63) m61 <|
    P.step (P.turn h138) m30 <|
    P.step h67 m34 <|
    P.step h69 m57 <|
    P.step (P.turn h67) m58 <|
    P.step h140 m33 <|
    P.step (P.turn h69) m35 <|
    P.step (P.turn h140) m59 <|
    P.step h73 m54 <|
    P.step h75 m28 <|
    P.step (P.turn h73) m29 <|
    P.step h142 m56 <|
    P.step (P.turn h75) m55 <|
    P.step (P.turn h142) m27 <|
    P.doneRows _
  have r3 : Rows P S p3 xs :=
    P.step (P.swap h1) m6 <|
    P.step (P.swap h3) m8 <|
    P.step (P.idem p3) m3 <|
    P.step h11 m24 <|
    P.step (P.swap h80) m7 <|
    P.step (P.turn (P.swap h1)) m0 <|
    P.step h17 m15 <|
    P.step (P.turn (P.swap h3)) m1 <|
    P.step h169 m5 <|
    P.step h23 m43 <|
    P.step h29 m53 <|
    P.step (P.turn h169) m4 <|
    P.step (P.turn (P.swap h80)) m2 <|
    P.step h35 m79 <|
    P.step h41 m71 <|
    P.step (P.turn h11) m9 <|
    P.step h172 m21 <|
    P.step h181 m76 <|
    P.step h47 m65 <|
    P.step h53 m37 <|
    P.step h332 m50 <|
    P.step (P.turn h17) m18 <|
    P.step (P.turn h172) m12 <|
    P.step h183 m40 <|
    P.step h334 m47 <|
    P.step h184 m73 <|
    P.step h333 m68 <|
    P.step (P.turn h23) m20 <|
    P.step h173 m67 <|
    P.step (P.turn h181) m14 <|
    P.step (P.turn h195) m46 <|
    P.step h336 m72 <|
    P.step h335 m39 <|
    P.step (P.turn h29) m10 <|
    P.step (P.turn h173) m77 <|
    P.step h185 m48 <|
    P.step h337 m63 <|
    P.step (P.swap h451) m38 <|
    P.step (P.turn h333) m22 <|
    P.step (P.turn h35) m11 <|
    P.step h174 m49 <|
    P.step (P.turn h183) m23 <|
    P.step (P.turn (P.swap h448)) m64 <|
    P.step h338 m36 <|
    P.step (P.turn h335) m75 <|
    P.step (P.turn h41) m19 <|
    P.step (P.turn h174) m41 <|
    P.step (P.turn h185) m66 <|
    P.step h667 m45 <|
    P.step (P.swap h444) m74 <|
    P.step (P.turn h332) m13 <|
    P.step (P.turn h47) m25 <|
    P.step h195 m44 <|
    P.step (P.turn h667) m69 <|
    P.step (P.turn h337) m51 <|
    P.step (P.swap h448) m80 <|
    P.step (P.turn h334) m16 <|
    P.step (P.turn h53) m26 <|
    P.step (P.turn (P.swap h444)) m70 <|
    P.step (P.turn h184) m17 <|
    P.step (P.turn (P.swap h451)) m52 <|
    P.step (P.turn h338) m78 <|
    P.step (P.turn h336) m42 <|
    P.step h65 m58 <|
    P.step h71 m29 <|
    P.step (P.turn (P.swap h877)) m27 <|
    P.step (P.swap h884) m57 <|
    P.step (P.turn h671) m59 <|
    P.step (P.swap h878) m28 <|
    P.step (P.turn h65) m32 <|
    P.step h176 m55 <|
    P.step h590 m56 <|
    P.step h671 m31 <|
    P.step (P.turn (P.swap h884)) m30 <|
    P.step (P.swap h874) m54 <|
    P.step (P.turn h71) m61 <|
    P.step (P.turn h176) m35 <|
    P.step (P.turn (P.swap h874)) m33 <|
    P.step (P.swap h877) m60 <|
    P.step (P.turn (P.swap h878)) m62 <|
    P.step (P.turn h590) m34 <|
    P.doneRows _
  have r9 : Rows P S p9 xs :=
    P.step (P.swap h2) m18 <|
    P.step (P.swap h5) m20 <|
    P.step (P.swap h11) m24 <|
    P.step (P.idem p9) m9 <|
    P.step (P.swap h81) m19 <|
    P.step (P.swap h105) m21 <|
    P.step (P.turn (P.swap h2)) m0 <|
    P.step (P.swap h145) m76 <|
    P.step (P.swap h296) m80 <|
    P.step (P.turn (P.swap h5)) m1 <|
    P.step h206 m11 <|
    P.step (P.swap h156) m52 <|
    P.step (P.swap h265) m50 <|
    P.step (P.turn h206) m10 <|
    P.step (P.turn (P.swap h81)) m2 <|
    P.step (P.turn (P.swap h11)) m3 <|
    P.step h207 m15 <|
    P.step h213 m43 <|
    P.step h59 m32 <|
    P.step (P.turn h235) m58 <|
    P.step (P.turn h217) m71 <|
    P.step (P.turn h207) m12 <|
    P.step (P.turn (P.swap h105)) m6 <|
    P.step (P.swap h623) m34 <|
    P.step h221 m41 <|
    P.step h214 m67 <|
    P.step h340 m62 <|
    P.step (P.turn h213) m14 <|
    P.step (P.turn h228) m61 <|
    P.step (P.turn (P.swap h145)) m8 <|
    P.step h208 m40 <|
    P.step h222 m66 <|
    P.step h341 m33 <|
    P.step h216 m31 <|
    P.step (P.turn h214) m17 <|
    P.step (P.turn h222) m42 <|
    P.step (P.turn (P.swap h610)) m57 <|
    P.step (P.turn (P.swap h156)) m5 <|
    P.step h209 m70 <|
    P.step (P.swap h595) m59 <|
    P.step (P.turn h221) m16 <|
    P.step (P.turn h208) m44 <|
    P.step (P.turn (P.swap h296)) m4 <|
    P.step h342 m30 <|
    P.step (P.swap h651) m69 <|
    P.step h217 m13 <|
    P.step (P.swap h423) m35 <|
    P.step (P.turn h232) m60 <|
    P.step (P.turn (P.swap h651)) m39 <|
    P.step (P.turn h209) m68 <|
    P.step (P.turn (P.swap h265)) m7 <|
    P.step h227 m37 <|
    P.step (P.turn (P.swap h645)) m56 <|
    P.step (P.swap h813) m54 <|
    P.step (P.turn h1045) m36 <|
    P.step (P.swap h657) m38 <|
    P.step h447 m55 <|
    P.step (P.turn h227) m65 <|
    P.step (P.swap h974) m28 <|
    P.step h230 m29 <|
    P.step (P.turn (P.swap h657)) m64 <|
    P.step h1045 m63 <|
    P.step (P.swap h640) m27 <|
    P.step (P.turn h59) m25 <|
    P.step h228 m77 <|
    P.step h232 m48 <|
    P.step (P.turn h342) m78 <|
    P.step (P.turn h216) m53 <|
    P.step (P.turn h340) m22 <|
    P.step h235 m26 <|
    P.step (P.turn (P.swap h423)) m49 <|
    P.step (P.turn (P.swap h623)) m23 <|
    P.step (P.turn (P.swap h595)) m79 <|
    P.step (P.swap h610) m51 <|
    P.step (P.turn h341) m75 <|
    P.step (P.turn h230) m73 <|
    P.step (P.turn h447) m47 <|
    P.step (P.turn (P.swap h813)) m45 <|
    P.step (P.turn (P.swap h640)) m72 <|
    P.step (P.turn (P.swap h974)) m74 <|
    P.step (P.swap h645) m46 <|
    P.doneRows _
  exact cover P gen xs rfl m0 m1 m3 m9 r0 r1 r3 r9

end TripleClosure

open TripleClosure

theorem OMA.solution : OMA.R_mo_487456_R1_H3_R1.H1 := by
  refine ⟨81, ?_⟩
  intro L ml adm _ comm cube
  obtain ⟨a, b, c, gen⟩ := adm.1
  let P := plane comm cube
  apply bound P 1 a b c
  intro S e ha hb hc closed
  have mul (x y : L) (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
    have h := closed 1 (P.op x y) e (closed x y hx hy)
    change (1 * ((x * y) * (x * y))) * (1 * ((x * y) * (x * y))) ∈ S at h
    rw [one_mul, mul_inv_cancel_left_of_mul_eq_one (cube (x * y)) (x * y)] at h
    exact h
  apply gen S e ha hb hc mul
  · intro x y z hx hz h
    have m := mul _ _ (mul x x hx hx) hz
    rwa [← h, mul_inv_cancel_left_of_mul_eq_one (cube x)] at m
  · intro x y z hy hz h
    have m := mul _ _ (mul y y hy hy) hz
    rwa [← h, comm x y, mul_inv_cancel_left_of_mul_eq_one (cube y)] at m
