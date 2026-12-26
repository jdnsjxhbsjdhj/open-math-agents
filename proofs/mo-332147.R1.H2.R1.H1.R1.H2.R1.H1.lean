import OMAReductions.R_mo_332147_R1_H2_R1_H1_R1_H2_R1

-- Credit: @vavo

private def witness (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ jacobiSym (-(n : ℤ)) p = -1

set_option maxHeartbeats 2000000 in
private theorem block8 (n : ℕ) (lo : 8 ≤ n) (hi : n ≤ 30) : witness n := by
  interval_cases n
  · exact ⟨13, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block31 (n : ℕ) (lo : 31 ≤ n) (hi : n ≤ 53) : witness n := by
  interval_cases n
  · exact ⟨37, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨53, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨43, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨53, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨43, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨43, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨53, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨53, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨53, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨53, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨73, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block54 (n : ℕ) (lo : 54 ≤ n) (hi : n ≤ 76) : witness n := by
  interval_cases n
  · exact ⟨61, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨71, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨83, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨73, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨73, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨73, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨83, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨83, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨97, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨89, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨83, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block77 (n : ℕ) (lo : 77 ≤ n) (hi : n ≤ 99) : witness n := by
  interval_cases n
  · exact ⟨83, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨83, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨103, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨97, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨83, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨89, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨89, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨97, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨107, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨89, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨97, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨127, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨97, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨97, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨109, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨109, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨103, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block100 (n : ℕ) (lo : 100 ≤ n) (hi : n ≤ 122) : witness n := by
  interval_cases n
  · exact ⟨103, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨107, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨107, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨109, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨127, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨107, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨137, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨109, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨113, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨113, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨137, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨127, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨127, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨137, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨127, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨139, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨157, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨127, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨127, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨127, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block123 (n : ℕ) (lo : 123 ≤ n) (hi : n ≤ 145) : witness n := by
  interval_cases n
  · exact ⟨131, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨127, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨149, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨137, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨149, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨167, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨137, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨137, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨157, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨137, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨149, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨139, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨139, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨149, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨149, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨163, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨149, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨157, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨163, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨151, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨151, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block146 (n : ℕ) (lo : 146 ≤ n) (hi : n ≤ 168) : witness n := by
  interval_cases n
  · exact ⟨149, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨149, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨151, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨157, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨157, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨157, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨157, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨173, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨167, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨157, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨163, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨167, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨163, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨181, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨163, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨163, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨167, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨181, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨181, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨173, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨173, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨193, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨173, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block169 (n : ℕ) (lo : 169 ≤ n) (hi : n ≤ 191) : witness n := by
  interval_cases n
  · exact ⟨179, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨173, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨173, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨179, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨179, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨181, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨181, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨193, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨179, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨193, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨181, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨191, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨223, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨193, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨193, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨191, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨197, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨197, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨199, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨193, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨197, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨229, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block192 (n : ℕ) (lo : 192 ≤ n) (hi : n ≤ 214) : witness n := by
  interval_cases n
  · exact ⟨197, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨199, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨197, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨197, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨199, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨223, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨229, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨211, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨223, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨211, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨223, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨211, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨211, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨229, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨211, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨211, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨223, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨223, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨223, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨223, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block215 (n : ℕ) (lo : 215 ≤ n) (hi : n ≤ 237) : witness n := by
  interval_cases n
  · exact ⟨241, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨229, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨223, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨223, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨223, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨229, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨241, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨239, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨229, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨233, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨257, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨233, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨277, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨239, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨251, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨241, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨263, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨269, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨251, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block238 (n : ℕ) (lo : 238 ≤ n) (hi : n ≤ 260) : witness n := by
  interval_cases n
  · exact ⟨257, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨277, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨251, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨251, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨263, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨251, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨263, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨251, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨277, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨257, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨263, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨251, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨257, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨257, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨257, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨263, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨257, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨281, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨263, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨269, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨263, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨269, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨277, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block261 (n : ℕ) (lo : 261 ≤ n) (hi : n ≤ 283) : witness n := by
  interval_cases n
  · exact ⟨269, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨269, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨277, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨283, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨271, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨269, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨269, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨271, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨277, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨281, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨277, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨277, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨293, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨293, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨277, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨281, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨313, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨283, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨283, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨293, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨313, by norm_num, by decide, by decide, by norm_num⟩
set_option maxHeartbeats 2000000 in
private theorem block284 (n : ℕ) (lo : 284 ≤ n) (hi : n ≤ 306) : witness n := by
  interval_cases n
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨293, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨293, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨293, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨293, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨293, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨311, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨313, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨317, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨313, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨311, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨353, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨313, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by decide, by norm_num⟩
  · exact ⟨313, by norm_num, by decide, by decide, by norm_num⟩

theorem OMA.solution : OMA.R_mo_332147_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi hn
  by_cases h8 : n ≤ 30
  · exact block8 n (by omega) h8
  by_cases h31 : n ≤ 53
  · exact block31 n (by omega) h31
  by_cases h54 : n ≤ 76
  · exact block54 n (by omega) h54
  by_cases h77 : n ≤ 99
  · exact block77 n (by omega) h77
  by_cases h100 : n ≤ 122
  · exact block100 n (by omega) h100
  by_cases h123 : n ≤ 145
  · exact block123 n (by omega) h123
  by_cases h146 : n ≤ 168
  · exact block146 n (by omega) h146
  by_cases h169 : n ≤ 191
  · exact block169 n (by omega) h169
  by_cases h192 : n ≤ 214
  · exact block192 n (by omega) h192
  by_cases h215 : n ≤ 237
  · exact block215 n (by omega) h215
  by_cases h238 : n ≤ 260
  · exact block238 n (by omega) h238
  by_cases h261 : n ≤ 283
  · exact block261 n (by omega) h261
  exact block284 n (by omega) hi
