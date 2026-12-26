import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-
The exponent of 3 is 9 and the exponent of 7 is one. Split the large
searches by the next prime or its exponent. Each remaining subtree is checked
by the kernel using Maurizio Parton's reduction (with Codex, building on
the coordinate lemmas of #15985). The final prime occurs at least twice.
-/

open OddWeirdNineSevenPrimeSplitArithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  -- The reduction's state type is private. Its two constructors select a
  -- search starting at p, or a power of p with exponent at least e.
  let scan (n s p r : ℕ) := @automatic_sound 1500 (by left; exact n; exact s; exact p; exact r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (by right; exact n; exact s; exact p; exact e; exact r)
  have h1 := scan 25765047 51017472 19 2 (by decide +kernel)
  have h2 := power 438005799 870131328 149 1 1 (by decide +kernel)
  have h3 := power 438005799 870131328 151 1 1 (by decide +kernel)
  have h4 := power 438005799 870131328 157 1 1 (by decide +kernel)
  have h5 := power 438005799 870131328 163 1 1 (by decide +kernel)
  have h6 := power 438005799 870131328 167 1 1 (by decide +kernel)
  have h7 := power 438005799 870131328 173 1 1 (by decide +kernel)
  have h8 := scan 438005799 870131328 175 2 (by decide +kernel)
  have h9 := split_prime (n := 438005799) (s := 870131328) (p := 173) (r := 1) (by decide) h8 (fun _ => h7)
  have h10 := split_prime (n := 438005799) (s := 870131328) (p := 171) (r := 1) (by decide) h9 (fun hp => False.elim ((by decide : ¬ Nat.Prime 171) hp))
  have h11 := split_prime (n := 438005799) (s := 870131328) (p := 169) (r := 1) (by decide) h10 (fun hp => False.elim ((by decide : ¬ Nat.Prime 169) hp))
  have h12 := split_prime (n := 438005799) (s := 870131328) (p := 167) (r := 1) (by decide) h11 (fun _ => h6)
  have h13 := split_prime (n := 438005799) (s := 870131328) (p := 165) (r := 1) (by decide) h12 (fun hp => False.elim ((by decide : ¬ Nat.Prime 165) hp))
  have h14 := split_prime (n := 438005799) (s := 870131328) (p := 163) (r := 1) (by decide) h13 (fun _ => h5)
  have h15 := split_prime (n := 438005799) (s := 870131328) (p := 161) (r := 1) (by decide) h14 (fun hp => False.elim ((by decide : ¬ Nat.Prime 161) hp))
  have h16 := split_prime (n := 438005799) (s := 870131328) (p := 159) (r := 1) (by decide) h15 (fun hp => False.elim ((by decide : ¬ Nat.Prime 159) hp))
  have h17 := split_prime (n := 438005799) (s := 870131328) (p := 157) (r := 1) (by decide) h16 (fun _ => h4)
  have h18 := split_prime (n := 438005799) (s := 870131328) (p := 155) (r := 1) (by decide) h17 (fun hp => False.elim ((by decide : ¬ Nat.Prime 155) hp))
  have h19 := split_prime (n := 438005799) (s := 870131328) (p := 153) (r := 1) (by decide) h18 (fun hp => False.elim ((by decide : ¬ Nat.Prime 153) hp))
  have h20 := split_prime (n := 438005799) (s := 870131328) (p := 151) (r := 1) (by decide) h19 (fun _ => h3)
  have h21 := split_prime (n := 438005799) (s := 870131328) (p := 149) (r := 1) (by decide) h20 (fun _ => h2)
  have h22 := split_jump (n := 438005799) (s := 870131328) (p := 19) (B := 147) (r := 1) (by decide) (by decide) h21
  have h23 := power 1515591 2834304 17 3 2 (by decide +kernel)
  have h24 := split_power (n := 1515591) (s := 2834304) (p := 17) (e := 2) (r := 2) h22 h23
  have h25 := split_power (n := 1515591) (s := 2834304) (p := 17) (e := 1) (r := 2) h1 h24
  have h26 := scan 28796229 56686080 21 2 (by decide +kernel)
  have h27 := power 1515591 2834304 19 2 2 (by decide +kernel)
  have h28 := split_power (n := 1515591) (s := 2834304) (p := 19) (e := 1) (r := 2) h26 h27
  have h29 := power 1515591 2834304 23 1 2 (by decide +kernel)
  have h30 := power 1515591 2834304 29 1 2 (by decide +kernel)
  have h31 := scan 1515591 2834304 31 3 (by decide +kernel)
  have h32 := split_prime (n := 1515591) (s := 2834304) (p := 29) (r := 2) (by decide) h31 (fun _ => h30)
  have h33 := split_prime (n := 1515591) (s := 2834304) (p := 27) (r := 2) (by decide) h32 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h34 := split_prime (n := 1515591) (s := 2834304) (p := 25) (r := 2) (by decide) h33 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h35 := split_prime (n := 1515591) (s := 2834304) (p := 23) (r := 2) (by decide) h34 (fun _ => h29)
  have h36 := split_prime (n := 1515591) (s := 2834304) (p := 21) (r := 2) (by decide) h35 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h37 := split_prime (n := 1515591) (s := 2834304) (p := 19) (r := 2) (by decide) h36 (fun _ => h28)
  have h38 := split_prime (n := 1515591) (s := 2834304) (p := 17) (r := 2) (by decide) h37 (fun _ => h25)
  have h39 := split_prime (n := 1515591) (s := 2834304) (p := 15) (r := 2) (by decide) h38 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h40 := split_jump (n := 1515591) (s := 2834304) (p := 13) (B := 13) (r := 2) (by decide) (by decide) h39
  have h41 := power 137781 236192 11 2 3 (by decide +kernel)
  have h42 := split_power (n := 137781) (s := 236192) (p := 11) (e := 1) (r := 3) h40 h41
  have h43 := scan 30449601 59520384 19 2 (by decide +kernel)
  have h44 := power 1791153 3306688 17 2 2 (by decide +kernel)
  have h45 := split_power (n := 1791153) (s := 3306688) (p := 17) (e := 1) (r := 2) h43 h44
  have h46 := scan 34031907 66133760 21 2 (by decide +kernel)
  have h47 := power 1791153 3306688 19 2 2 (by decide +kernel)
  have h48 := split_power (n := 1791153) (s := 3306688) (p := 19) (e := 1) (r := 2) h46 h47
  have h49 := power 1791153 3306688 23 1 2 (by decide +kernel)
  have h50 := scan 1791153 3306688 25 3 (by decide +kernel)
  have h51 := split_prime (n := 1791153) (s := 3306688) (p := 23) (r := 2) (by decide) h50 (fun _ => h49)
  have h52 := split_prime (n := 1791153) (s := 3306688) (p := 21) (r := 2) (by decide) h51 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h53 := split_prime (n := 1791153) (s := 3306688) (p := 19) (r := 2) (by decide) h52 (fun _ => h48)
  have h54 := split_prime (n := 1791153) (s := 3306688) (p := 17) (r := 2) (by decide) h53 (fun _ => h45)
  have h55 := split_prime (n := 1791153) (s := 3306688) (p := 15) (r := 2) (by decide) h54 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h56 := scan 395844813 778016448 19 2 (by decide +kernel)
  have h57 := power 23284989 43223136 17 2 2 (by decide +kernel)
  have h58 := split_power (n := 23284989) (s := 43223136) (p := 17) (e := 1) (r := 2) h56 h57
  have h59 := power 23284989 43223136 19 1 2 (by decide +kernel)
  have h60 := power 23284989 43223136 23 1 2 (by decide +kernel)
  have h61 := scan 23284989 43223136 25 3 (by decide +kernel)
  have h62 := split_prime (n := 23284989) (s := 43223136) (p := 23) (r := 2) (by decide) h61 (fun _ => h60)
  have h63 := split_prime (n := 23284989) (s := 43223136) (p := 21) (r := 2) (by decide) h62 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h64 := split_prime (n := 23284989) (s := 43223136) (p := 19) (r := 2) (by decide) h63 (fun _ => h59)
  have h65 := split_prime (n := 23284989) (s := 43223136) (p := 17) (r := 2) (by decide) h64 (fun _ => h58)
  have h66 := split_prime (n := 23284989) (s := 43223136) (p := 15) (r := 2) (by decide) h65 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h67 := power 302704857 562136960 17 1 2 (by decide +kernel)
  have h68 := power 302704857 562136960 19 1 2 (by decide +kernel)
  have h69 := scan 302704857 562136960 21 3 (by decide +kernel)
  have h70 := split_prime (n := 302704857) (s := 562136960) (p := 19) (r := 2) (by decide) h69 (fun _ => h68)
  have h71 := split_prime (n := 302704857) (s := 562136960) (p := 17) (r := 2) (by decide) h70 (fun _ => h67)
  have h72 := split_prime (n := 302704857) (s := 562136960) (p := 15) (r := 2) (by decide) h71 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h73 := power 3935163141 7308016672 17 1 2 (by decide +kernel)
  have h74 := scan 3935163141 7308016672 19 3 (by decide +kernel)
  have h75 := split_prime (n := 3935163141) (s := 7308016672) (p := 17) (r := 2) (by decide) h74 (fun _ => h73)
  have h76 := split_prime (n := 3935163141) (s := 7308016672) (p := 15) (r := 2) (by decide) h75 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h77 := power 137781 236192 13 5 3 (by decide +kernel)
  have h78 := split_power (n := 137781) (s := 236192) (p := 13) (e := 4) (r := 3) h76 h77
  have h79 := split_power (n := 137781) (s := 236192) (p := 13) (e := 3) (r := 3) h72 h78
  have h80 := split_power (n := 137781) (s := 236192) (p := 13) (e := 2) (r := 3) h66 h79
  have h81 := split_power (n := 137781) (s := 236192) (p := 13) (e := 1) (r := 3) h55 h80
  have h82 := power 2342277 4251456 19 1 2 (by decide +kernel)
  have h83 := scan 2342277 4251456 21 3 (by decide +kernel)
  have h84 := split_prime (n := 2342277) (s := 4251456) (p := 19) (r := 2) (by decide) h83 (fun _ => h82)
  have h85 := scan 39818709 72510944 19 3 (by decide +kernel)
  have h86 := power 137781 236192 17 3 3 (by decide +kernel)
  have h87 := split_power (n := 137781) (s := 236192) (p := 17) (e := 2) (r := 3) h85 h86
  have h88 := split_power (n := 137781) (s := 236192) (p := 17) (e := 1) (r := 3) h84 h87
  have h89 := scan 137781 236192 19 4 (by decide +kernel)
  have h90 := split_prime (n := 137781) (s := 236192) (p := 17) (r := 3) (by decide) h89 (fun _ => h88)
  have h91 := split_prime (n := 137781) (s := 236192) (p := 15) (r := 3) (by decide) h90 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h92 := split_prime (n := 137781) (s := 236192) (p := 13) (r := 3) (by decide) h91 (fun _ => h81)
  have h93 := split_prime (n := 137781) (s := 236192) (p := 11) (r := 3) (by decide) h92 (fun _ => h42)
  have h94 := split_prime (n := 137781) (s := 236192) (p := 9) (r := 3) (by decide) h93 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  exact h94
