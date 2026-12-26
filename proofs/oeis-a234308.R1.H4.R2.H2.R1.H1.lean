import OMAReductions.R_oeis_a234308_R1_H4_R2_H2_R1
import Mathlib

namespace OMA.R_oeis_a234308_R1_H4_R2_H2_R1

open ArithmeticFunction

private theorem exists_81 :
    ∃ k x : ℕ, 0 < k ∧ k < 81 ∧ sigma 1 k * Nat.totient (81 - k) + 1 = x ^ 2 :=
  ⟨7, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_82 :
    ∃ k x : ℕ, 0 < k ∧ k < 82 ∧ sigma 1 k * Nat.totient (82 - k) + 1 = x ^ 2 :=
  ⟨4, 13, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_83 :
    ∃ k x : ℕ, 0 < k ∧ k < 83 ∧ sigma 1 k * Nat.totient (83 - k) + 1 = x ^ 2 :=
  ⟨7, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_84 :
    ∃ k x : ℕ, 0 < k ∧ k < 84 ∧ sigma 1 k * Nat.totient (84 - k) + 1 = x ^ 2 :=
  ⟨2, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_85 :
    ∃ k x : ℕ, 0 < k ∧ k < 85 ∧ sigma 1 k * Nat.totient (85 - k) + 1 = x ^ 2 :=
  ⟨1, 5, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_86 :
    ∃ k x : ℕ, 0 < k ∧ k < 86 ∧ sigma 1 k * Nat.totient (86 - k) + 1 = x ^ 2 :=
  ⟨7, 25, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_87 :
    ∃ k x : ℕ, 0 < k ∧ k < 87 ∧ sigma 1 k * Nat.totient (87 - k) + 1 = x ^ 2 :=
  ⟨28, 57, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_88 :
    ∃ k x : ℕ, 0 < k ∧ k < 88 ∧ sigma 1 k * Nat.totient (88 - k) + 1 = x ^ 2 :=
  ⟨4, 13, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_89 :
    ∃ k x : ℕ, 0 < k ∧ k < 89 ∧ sigma 1 k * Nat.totient (89 - k) + 1 = x ^ 2 :=
  ⟨2, 13, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_90 :
    ∃ k x : ℕ, 0 < k ∧ k < 90 ∧ sigma 1 k * Nat.totient (90 - k) + 1 = x ^ 2 :=
  ⟨2, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_91 :
    ∃ k x : ℕ, 0 < k ∧ k < 91 ∧ sigma 1 k * Nat.totient (91 - k) + 1 = x ^ 2 :=
  ⟨1, 5, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_92 :
    ∃ k x : ℕ, 0 < k ∧ k < 92 ∧ sigma 1 k * Nat.totient (92 - k) + 1 = x ^ 2 :=
  ⟨8, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_93 :
    ∃ k x : ℕ, 0 < k ∧ k < 93 ∧ sigma 1 k * Nat.totient (93 - k) + 1 = x ^ 2 :=
  ⟨8, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_94 :
    ∃ k x : ℕ, 0 < k ∧ k < 94 ∧ sigma 1 k * Nat.totient (94 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_95 :
    ∃ k x : ℕ, 0 < k ∧ k < 95 ∧ sigma 1 k * Nat.totient (95 - k) + 1 = x ^ 2 :=
  ⟨8, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_96 :
    ∃ k x : ℕ, 0 < k ∧ k < 96 ∧ sigma 1 k * Nat.totient (96 - k) + 1 = x ^ 2 :=
  ⟨6, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_97 :
    ∃ k x : ℕ, 0 < k ∧ k < 97 ∧ sigma 1 k * Nat.totient (97 - k) + 1 = x ^ 2 :=
  ⟨15, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_98 :
    ∃ k x : ℕ, 0 < k ∧ k < 98 ∧ sigma 1 k * Nat.totient (98 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_99 :
    ∃ k x : ℕ, 0 < k ∧ k < 99 ∧ sigma 1 k * Nat.totient (99 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_100 :
    ∃ k x : ℕ, 0 < k ∧ k < 100 ∧ sigma 1 k * Nat.totient (100 - k) + 1 = x ^ 2 :=
  ⟨4, 15, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_101 :
    ∃ k x : ℕ, 0 < k ∧ k < 101 ∧ sigma 1 k * Nat.totient (101 - k) + 1 = x ^ 2 :=
  ⟨3, 13, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_102 :
    ∃ k x : ℕ, 0 < k ∧ k < 102 ∧ sigma 1 k * Nat.totient (102 - k) + 1 = x ^ 2 :=
  ⟨2, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_103 :
    ∃ k x : ℕ, 0 < k ∧ k < 103 ∧ sigma 1 k * Nat.totient (103 - k) + 1 = x ^ 2 :=
  ⟨11, 23, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_104 :
    ∃ k x : ℕ, 0 < k ∧ k < 104 ∧ sigma 1 k * Nat.totient (104 - k) + 1 = x ^ 2 :=
  ⟨5, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_105 :
    ∃ k x : ℕ, 0 < k ∧ k < 105 ∧ sigma 1 k * Nat.totient (105 - k) + 1 = x ^ 2 :=
  ⟨1, 7, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_106 :
    ∃ k x : ℕ, 0 < k ∧ k < 106 ∧ sigma 1 k * Nat.totient (106 - k) + 1 = x ^ 2 :=
  ⟨1, 7, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_107 :
    ∃ k x : ℕ, 0 < k ∧ k < 107 ∧ sigma 1 k * Nat.totient (107 - k) + 1 = x ^ 2 :=
  ⟨41, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_108 :
    ∃ k x : ℕ, 0 < k ∧ k < 108 ∧ sigma 1 k * Nat.totient (108 - k) + 1 = x ^ 2 :=
  ⟨20, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_109 :
    ∃ k x : ℕ, 0 < k ∧ k < 109 ∧ sigma 1 k * Nat.totient (109 - k) + 1 = x ^ 2 :=
  ⟨5, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_110 :
    ∃ k x : ℕ, 0 < k ∧ k < 110 ∧ sigma 1 k * Nat.totient (110 - k) + 1 = x ^ 2 :=
  ⟨5, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_111 :
    ∃ k x : ℕ, 0 < k ∧ k < 111 ∧ sigma 1 k * Nat.totient (111 - k) + 1 = x ^ 2 :=
  ⟨12, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_112 :
    ∃ k x : ℕ, 0 < k ∧ k < 112 ∧ sigma 1 k * Nat.totient (112 - k) + 1 = x ^ 2 :=
  ⟨2, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_113 :
    ∃ k x : ℕ, 0 < k ∧ k < 113 ∧ sigma 1 k * Nat.totient (113 - k) + 1 = x ^ 2 :=
  ⟨1, 7, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_114 :
    ∃ k x : ℕ, 0 < k ∧ k < 114 ∧ sigma 1 k * Nat.totient (114 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_115 :
    ∃ k x : ℕ, 0 < k ∧ k < 115 ∧ sigma 1 k * Nat.totient (115 - k) + 1 = x ^ 2 :=
  ⟨7, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_116 :
    ∃ k x : ℕ, 0 < k ∧ k < 116 ∧ sigma 1 k * Nat.totient (116 - k) + 1 = x ^ 2 :=
  ⟨15, 49, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_117 :
    ∃ k x : ℕ, 0 < k ∧ k < 117 ∧ sigma 1 k * Nat.totient (117 - k) + 1 = x ^ 2 :=
  ⟨5, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_118 :
    ∃ k x : ℕ, 0 < k ∧ k < 118 ∧ sigma 1 k * Nat.totient (118 - k) + 1 = x ^ 2 :=
  ⟨2, 13, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_119 :
    ∃ k x : ℕ, 0 < k ∧ k < 119 ∧ sigma 1 k * Nat.totient (119 - k) + 1 = x ^ 2 :=
  ⟨3, 15, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_120 :
    ∃ k x : ℕ, 0 < k ∧ k < 120 ∧ sigma 1 k * Nat.totient (120 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_121 :
    ∃ k x : ℕ, 0 < k ∧ k < 121 ∧ sigma 1 k * Nat.totient (121 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_122 :
    ∃ k x : ℕ, 0 < k ∧ k < 122 ∧ sigma 1 k * Nat.totient (122 - k) + 1 = x ^ 2 :=
  ⟨33, 65, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_123 :
    ∃ k x : ℕ, 0 < k ∧ k < 123 ∧ sigma 1 k * Nat.totient (123 - k) + 1 = x ^ 2 :=
  ⟨19, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_124 :
    ∃ k x : ℕ, 0 < k ∧ k < 124 ∧ sigma 1 k * Nat.totient (124 - k) + 1 = x ^ 2 :=
  ⟨1, 9, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_125 :
    ∃ k x : ℕ, 0 < k ∧ k < 125 ∧ sigma 1 k * Nat.totient (125 - k) + 1 = x ^ 2 :=
  ⟨9, 27, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_126 :
    ∃ k x : ℕ, 0 < k ∧ k < 126 ∧ sigma 1 k * Nat.totient (126 - k) + 1 = x ^ 2 :=
  ⟨26, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_127 :
    ∃ k x : ℕ, 0 < k ∧ k < 127 ∧ sigma 1 k * Nat.totient (127 - k) + 1 = x ^ 2 :=
  ⟨5, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_128 :
    ∃ k x : ℕ, 0 < k ∧ k < 128 ∧ sigma 1 k * Nat.totient (128 - k) + 1 = x ^ 2 :=
  ⟨30, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_129 :
    ∃ k x : ℕ, 0 < k ∧ k < 129 ∧ sigma 1 k * Nat.totient (129 - k) + 1 = x ^ 2 :=
  ⟨5, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_130 :
    ∃ k x : ℕ, 0 < k ∧ k < 130 ∧ sigma 1 k * Nat.totient (130 - k) + 1 = x ^ 2 :=
  ⟨20, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_131 :
    ∃ k x : ℕ, 0 < k ∧ k < 131 ∧ sigma 1 k * Nat.totient (131 - k) + 1 = x ^ 2 :=
  ⟨1, 7, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_132 :
    ∃ k x : ℕ, 0 < k ∧ k < 132 ∧ sigma 1 k * Nat.totient (132 - k) + 1 = x ^ 2 :=
  ⟨41, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_133 :
    ∃ k x : ℕ, 0 < k ∧ k < 133 ∧ sigma 1 k * Nat.totient (133 - k) + 1 = x ^ 2 :=
  ⟨7, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_134 :
    ∃ k x : ℕ, 0 < k ∧ k < 134 ∧ sigma 1 k * Nat.totient (134 - k) + 1 = x ^ 2 :=
  ⟨2, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_135 :
    ∃ k x : ℕ, 0 < k ∧ k < 135 ∧ sigma 1 k * Nat.totient (135 - k) + 1 = x ^ 2 :=
  ⟨5, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_136 :
    ∃ k x : ℕ, 0 < k ∧ k < 136 ∧ sigma 1 k * Nat.totient (136 - k) + 1 = x ^ 2 :=
  ⟨8, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_137 :
    ∃ k x : ℕ, 0 < k ∧ k < 137 ∧ sigma 1 k * Nat.totient (137 - k) + 1 = x ^ 2 :=
  ⟨13, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_138 :
    ∃ k x : ℕ, 0 < k ∧ k < 138 ∧ sigma 1 k * Nat.totient (138 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_139 :
    ∃ k x : ℕ, 0 < k ∧ k < 139 ∧ sigma 1 k * Nat.totient (139 - k) + 1 = x ^ 2 :=
  ⟨9, 25, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_140 :
    ∃ k x : ℕ, 0 < k ∧ k < 140 ∧ sigma 1 k * Nat.totient (140 - k) + 1 = x ^ 2 :=
  ⟨15, 49, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_141 :
    ∃ k x : ℕ, 0 < k ∧ k < 141 ∧ sigma 1 k * Nat.totient (141 - k) + 1 = x ^ 2 :=
  ⟨1, 7, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_142 :
    ∃ k x : ℕ, 0 < k ∧ k < 142 ∧ sigma 1 k * Nat.totient (142 - k) + 1 = x ^ 2 :=
  ⟨15, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_143 :
    ∃ k x : ℕ, 0 < k ∧ k < 143 ∧ sigma 1 k * Nat.totient (143 - k) + 1 = x ^ 2 :=
  ⟨26, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_144 :
    ∃ k x : ℕ, 0 < k ∧ k < 144 ∧ sigma 1 k * Nat.totient (144 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_145 :
    ∃ k x : ℕ, 0 < k ∧ k < 145 ∧ sigma 1 k * Nat.totient (145 - k) + 1 = x ^ 2 :=
  ⟨1, 7, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_146 :
    ∃ k x : ℕ, 0 < k ∧ k < 146 ∧ sigma 1 k * Nat.totient (146 - k) + 1 = x ^ 2 :=
  ⟨12, 43, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_147 :
    ∃ k x : ℕ, 0 < k ∧ k < 147 ∧ sigma 1 k * Nat.totient (147 - k) + 1 = x ^ 2 :=
  ⟨4, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_148 :
    ∃ k x : ℕ, 0 < k ∧ k < 148 ∧ sigma 1 k * Nat.totient (148 - k) + 1 = x ^ 2 :=
  ⟨6, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_149 :
    ∃ k x : ℕ, 0 < k ∧ k < 149 ∧ sigma 1 k * Nat.totient (149 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_150 :
    ∃ k x : ℕ, 0 < k ∧ k < 150 ∧ sigma 1 k * Nat.totient (150 - k) + 1 = x ^ 2 :=
  ⟨7, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_151 :
    ∃ k x : ℕ, 0 < k ∧ k < 151 ∧ sigma 1 k * Nat.totient (151 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_152 :
    ∃ k x : ℕ, 0 < k ∧ k < 152 ∧ sigma 1 k * Nat.totient (152 - k) + 1 = x ^ 2 :=
  ⟨2, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_153 :
    ∃ k x : ℕ, 0 < k ∧ k < 153 ∧ sigma 1 k * Nat.totient (153 - k) + 1 = x ^ 2 :=
  ⟨8, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_154 :
    ∃ k x : ℕ, 0 < k ∧ k < 154 ∧ sigma 1 k * Nat.totient (154 - k) + 1 = x ^ 2 :=
  ⟨27, 71, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_155 :
    ∃ k x : ℕ, 0 < k ∧ k < 155 ∧ sigma 1 k * Nat.totient (155 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_156 :
    ∃ k x : ℕ, 0 < k ∧ k < 156 ∧ sigma 1 k * Nat.totient (156 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_157 :
    ∃ k x : ℕ, 0 < k ∧ k < 157 ∧ sigma 1 k * Nat.totient (157 - k) + 1 = x ^ 2 :=
  ⟨1, 7, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_158 :
    ∃ k x : ℕ, 0 < k ∧ k < 158 ∧ sigma 1 k * Nat.totient (158 - k) + 1 = x ^ 2 :=
  ⟨20, 43, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_159 :
    ∃ k x : ℕ, 0 < k ∧ k < 159 ∧ sigma 1 k * Nat.totient (159 - k) + 1 = x ^ 2 :=
  ⟨4, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_160 :
    ∃ k x : ℕ, 0 < k ∧ k < 160 ∧ sigma 1 k * Nat.totient (160 - k) + 1 = x ^ 2 :=
  ⟨3, 25, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_161 :
    ∃ k x : ℕ, 0 < k ∧ k < 161 ∧ sigma 1 k * Nat.totient (161 - k) + 1 = x ^ 2 :=
  ⟨5, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_162 :
    ∃ k x : ℕ, 0 < k ∧ k < 162 ∧ sigma 1 k * Nat.totient (162 - k) + 1 = x ^ 2 :=
  ⟨7, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_163 :
    ∃ k x : ℕ, 0 < k ∧ k < 163 ∧ sigma 1 k * Nat.totient (163 - k) + 1 = x ^ 2 :=
  ⟨4, 27, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_164 :
    ∃ k x : ℕ, 0 < k ∧ k < 164 ∧ sigma 1 k * Nat.totient (164 - k) + 1 = x ^ 2 :=
  ⟨3, 23, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_165 :
    ∃ k x : ℕ, 0 < k ∧ k < 165 ∧ sigma 1 k * Nat.totient (165 - k) + 1 = x ^ 2 :=
  ⟨1, 9, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_166 :
    ∃ k x : ℕ, 0 < k ∧ k < 166 ∧ sigma 1 k * Nat.totient (166 - k) + 1 = x ^ 2 :=
  ⟨1, 9, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_167 :
    ∃ k x : ℕ, 0 < k ∧ k < 167 ∧ sigma 1 k * Nat.totient (167 - k) + 1 = x ^ 2 :=
  ⟨10, 53, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_168 :
    ∃ k x : ℕ, 0 < k ∧ k < 168 ∧ sigma 1 k * Nat.totient (168 - k) + 1 = x ^ 2 :=
  ⟨8, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_169 :
    ∃ k x : ℕ, 0 < k ∧ k < 169 ∧ sigma 1 k * Nat.totient (169 - k) + 1 = x ^ 2 :=
  ⟨1, 7, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_170 :
    ∃ k x : ℕ, 0 < k ∧ k < 170 ∧ sigma 1 k * Nat.totient (170 - k) + 1 = x ^ 2 :=
  ⟨6, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_171 :
    ∃ k x : ℕ, 0 < k ∧ k < 171 ∧ sigma 1 k * Nat.totient (171 - k) + 1 = x ^ 2 :=
  ⟨6, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_172 :
    ∃ k x : ℕ, 0 < k ∧ k < 172 ∧ sigma 1 k * Nat.totient (172 - k) + 1 = x ^ 2 :=
  ⟨3, 25, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_173 :
    ∃ k x : ℕ, 0 < k ∧ k < 173 ∧ sigma 1 k * Nat.totient (173 - k) + 1 = x ^ 2 :=
  ⟨5, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_174 :
    ∃ k x : ℕ, 0 < k ∧ k < 174 ∧ sigma 1 k * Nat.totient (174 - k) + 1 = x ^ 2 :=
  ⟨13, 43, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_175 :
    ∃ k x : ℕ, 0 < k ∧ k < 175 ∧ sigma 1 k * Nat.totient (175 - k) + 1 = x ^ 2 :=
  ⟨11, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_176 :
    ∃ k x : ℕ, 0 < k ∧ k < 176 ∧ sigma 1 k * Nat.totient (176 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_177 :
    ∃ k x : ℕ, 0 < k ∧ k < 177 ∧ sigma 1 k * Nat.totient (177 - k) + 1 = x ^ 2 :=
  ⟨1, 9, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_178 :
    ∃ k x : ℕ, 0 < k ∧ k < 178 ∧ sigma 1 k * Nat.totient (178 - k) + 1 = x ^ 2 :=
  ⟨8, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_179 :
    ∃ k x : ℕ, 0 < k ∧ k < 179 ∧ sigma 1 k * Nat.totient (179 - k) + 1 = x ^ 2 :=
  ⟨4, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_180 :
    ∃ k x : ℕ, 0 < k ∧ k < 180 ∧ sigma 1 k * Nat.totient (180 - k) + 1 = x ^ 2 :=
  ⟨22, 53, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_181 :
    ∃ k x : ℕ, 0 < k ∧ k < 181 ∧ sigma 1 k * Nat.totient (181 - k) + 1 = x ^ 2 :=
  ⟨1, 7, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_182 :
    ∃ k x : ℕ, 0 < k ∧ k < 182 ∧ sigma 1 k * Nat.totient (182 - k) + 1 = x ^ 2 :=
  ⟨6, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_183 :
    ∃ k x : ℕ, 0 < k ∧ k < 183 ∧ sigma 1 k * Nat.totient (183 - k) + 1 = x ^ 2 :=
  ⟨5, 23, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_184 :
    ∃ k x : ℕ, 0 < k ∧ k < 184 ∧ sigma 1 k * Nat.totient (184 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_185 :
    ∃ k x : ℕ, 0 < k ∧ k < 185 ∧ sigma 1 k * Nat.totient (185 - k) + 1 = x ^ 2 :=
  ⟨2, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_186 :
    ∃ k x : ℕ, 0 < k ∧ k < 186 ∧ sigma 1 k * Nat.totient (186 - k) + 1 = x ^ 2 :=
  ⟨17, 53, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_187 :
    ∃ k x : ℕ, 0 < k ∧ k < 187 ∧ sigma 1 k * Nat.totient (187 - k) + 1 = x ^ 2 :=
  ⟨4, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_188 :
    ∃ k x : ℕ, 0 < k ∧ k < 188 ∧ sigma 1 k * Nat.totient (188 - k) + 1 = x ^ 2 :=
  ⟨13, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_189 :
    ∃ k x : ℕ, 0 < k ∧ k < 189 ∧ sigma 1 k * Nat.totient (189 - k) + 1 = x ^ 2 :=
  ⟨5, 23, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_190 :
    ∃ k x : ℕ, 0 < k ∧ k < 190 ∧ sigma 1 k * Nat.totient (190 - k) + 1 = x ^ 2 :=
  ⟨7, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_191 :
    ∃ k x : ℕ, 0 < k ∧ k < 191 ∧ sigma 1 k * Nat.totient (191 - k) + 1 = x ^ 2 :=
  ⟨5, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_192 :
    ∃ k x : ℕ, 0 < k ∧ k < 192 ∧ sigma 1 k * Nat.totient (192 - k) + 1 = x ^ 2 :=
  ⟨5, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_193 :
    ∃ k x : ℕ, 0 < k ∧ k < 193 ∧ sigma 1 k * Nat.totient (193 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_194 :
    ∃ k x : ℕ, 0 < k ∧ k < 194 ∧ sigma 1 k * Nat.totient (194 - k) + 1 = x ^ 2 :=
  ⟨19, 49, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_195 :
    ∃ k x : ℕ, 0 < k ∧ k < 195 ∧ sigma 1 k * Nat.totient (195 - k) + 1 = x ^ 2 :=
  ⟨8, 49, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_196 :
    ∃ k x : ℕ, 0 < k ∧ k < 196 ∧ sigma 1 k * Nat.totient (196 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_197 :
    ∃ k x : ℕ, 0 < k ∧ k < 197 ∧ sigma 1 k * Nat.totient (197 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_198 :
    ∃ k x : ℕ, 0 < k ∧ k < 198 ∧ sigma 1 k * Nat.totient (198 - k) + 1 = x ^ 2 :=
  ⟨7, 39, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_199 :
    ∃ k x : ℕ, 0 < k ∧ k < 199 ∧ sigma 1 k * Nat.totient (199 - k) + 1 = x ^ 2 :=
  ⟨13, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_200 :
    ∃ k x : ℕ, 0 < k ∧ k < 200 ∧ sigma 1 k * Nat.totient (200 - k) + 1 = x ^ 2 :=
  ⟨8, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_201 :
    ∃ k x : ℕ, 0 < k ∧ k < 201 ∧ sigma 1 k * Nat.totient (201 - k) + 1 = x ^ 2 :=
  ⟨1, 9, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_202 :
    ∃ k x : ℕ, 0 < k ∧ k < 202 ∧ sigma 1 k * Nat.totient (202 - k) + 1 = x ^ 2 :=
  ⟨14, 47, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_203 :
    ∃ k x : ℕ, 0 < k ∧ k < 203 ∧ sigma 1 k * Nat.totient (203 - k) + 1 = x ^ 2 :=
  ⟨5, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_204 :
    ∃ k x : ℕ, 0 < k ∧ k < 204 ∧ sigma 1 k * Nat.totient (204 - k) + 1 = x ^ 2 :=
  ⟨1, 13, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_205 :
    ∃ k x : ℕ, 0 < k ∧ k < 205 ∧ sigma 1 k * Nat.totient (205 - k) + 1 = x ^ 2 :=
  ⟨18, 79, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_206 :
    ∃ k x : ℕ, 0 < k ∧ k < 206 ∧ sigma 1 k * Nat.totient (206 - k) + 1 = x ^ 2 :=
  ⟨6, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_207 :
    ∃ k x : ℕ, 0 < k ∧ k < 207 ∧ sigma 1 k * Nat.totient (207 - k) + 1 = x ^ 2 :=
  ⟨69, 65, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_208 :
    ∃ k x : ℕ, 0 < k ∧ k < 208 ∧ sigma 1 k * Nat.totient (208 - k) + 1 = x ^ 2 :=
  ⟨18, 53, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_209 :
    ∃ k x : ℕ, 0 < k ∧ k < 209 ∧ sigma 1 k * Nat.totient (209 - k) + 1 = x ^ 2 :=
  ⟨26, 71, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_210 :
    ∃ k x : ℕ, 0 < k ∧ k < 210 ∧ sigma 1 k * Nat.totient (210 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_211 :
    ∃ k x : ℕ, 0 < k ∧ k < 211 ∧ sigma 1 k * Nat.totient (211 - k) + 1 = x ^ 2 :=
  ⟨1, 7, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_212 :
    ∃ k x : ℕ, 0 < k ∧ k < 212 ∧ sigma 1 k * Nat.totient (212 - k) + 1 = x ^ 2 :=
  ⟨6, 35, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_213 :
    ∃ k x : ℕ, 0 < k ∧ k < 213 ∧ sigma 1 k * Nat.totient (213 - k) + 1 = x ^ 2 :=
  ⟨8, 49, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_214 :
    ∃ k x : ℕ, 0 < k ∧ k < 214 ∧ sigma 1 k * Nat.totient (214 - k) + 1 = x ^ 2 :=
  ⟨3, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_215 :
    ∃ k x : ℕ, 0 < k ∧ k < 215 ∧ sigma 1 k * Nat.totient (215 - k) + 1 = x ^ 2 :=
  ⟨5, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_216 :
    ∃ k x : ℕ, 0 < k ∧ k < 216 ∧ sigma 1 k * Nat.totient (216 - k) + 1 = x ^ 2 :=
  ⟨1, 13, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_217 :
    ∃ k x : ℕ, 0 < k ∧ k < 217 ∧ sigma 1 k * Nat.totient (217 - k) + 1 = x ^ 2 :=
  ⟨5, 25, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_218 :
    ∃ k x : ℕ, 0 < k ∧ k < 218 ∧ sigma 1 k * Nat.totient (218 - k) + 1 = x ^ 2 :=
  ⟨5, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_219 :
    ∃ k x : ℕ, 0 < k ∧ k < 219 ∧ sigma 1 k * Nat.totient (219 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_220 :
    ∃ k x : ℕ, 0 < k ∧ k < 220 ∧ sigma 1 k * Nat.totient (220 - k) + 1 = x ^ 2 :=
  ⟨13, 43, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_221 :
    ∃ k x : ℕ, 0 < k ∧ k < 221 ∧ sigma 1 k * Nat.totient (221 - k) + 1 = x ^ 2 :=
  ⟨1, 9, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_222 :
    ∃ k x : ℕ, 0 < k ∧ k < 222 ∧ sigma 1 k * Nat.totient (222 - k) + 1 = x ^ 2 :=
  ⟨21, 65, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_223 :
    ∃ k x : ℕ, 0 < k ∧ k < 223 ∧ sigma 1 k * Nat.totient (223 - k) + 1 = x ^ 2 :=
  ⟨18, 79, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_224 :
    ∃ k x : ℕ, 0 < k ∧ k < 224 ∧ sigma 1 k * Nat.totient (224 - k) + 1 = x ^ 2 :=
  ⟨11, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_225 :
    ∃ k x : ℕ, 0 < k ∧ k < 225 ∧ sigma 1 k * Nat.totient (225 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_226 :
    ∃ k x : ℕ, 0 < k ∧ k < 226 ∧ sigma 1 k * Nat.totient (226 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_227 :
    ∃ k x : ℕ, 0 < k ∧ k < 227 ∧ sigma 1 k * Nat.totient (227 - k) + 1 = x ^ 2 :=
  ⟨2, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_228 :
    ∃ k x : ℕ, 0 < k ∧ k < 228 ∧ sigma 1 k * Nat.totient (228 - k) + 1 = x ^ 2 :=
  ⟨21, 65, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_229 :
    ∃ k x : ℕ, 0 < k ∧ k < 229 ∧ sigma 1 k * Nat.totient (229 - k) + 1 = x ^ 2 :=
  ⟨4, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_230 :
    ∃ k x : ℕ, 0 < k ∧ k < 230 ∧ sigma 1 k * Nat.totient (230 - k) + 1 = x ^ 2 :=
  ⟨12, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_231 :
    ∃ k x : ℕ, 0 < k ∧ k < 231 ∧ sigma 1 k * Nat.totient (231 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_232 :
    ∃ k x : ℕ, 0 < k ∧ k < 232 ∧ sigma 1 k * Nat.totient (232 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_233 :
    ∃ k x : ℕ, 0 < k ∧ k < 233 ∧ sigma 1 k * Nat.totient (233 - k) + 1 = x ^ 2 :=
  ⟨2, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_234 :
    ∃ k x : ℕ, 0 < k ∧ k < 234 ∧ sigma 1 k * Nat.totient (234 - k) + 1 = x ^ 2 :=
  ⟨5, 37, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_235 :
    ∃ k x : ℕ, 0 < k ∧ k < 235 ∧ sigma 1 k * Nat.totient (235 - k) + 1 = x ^ 2 :=
  ⟨4, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_236 :
    ∃ k x : ℕ, 0 < k ∧ k < 236 ∧ sigma 1 k * Nat.totient (236 - k) + 1 = x ^ 2 :=
  ⟨20, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_237 :
    ∃ k x : ℕ, 0 < k ∧ k < 237 ∧ sigma 1 k * Nat.totient (237 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_238 :
    ∃ k x : ℕ, 0 < k ∧ k < 238 ∧ sigma 1 k * Nat.totient (238 - k) + 1 = x ^ 2 :=
  ⟨7, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_239 :
    ∃ k x : ℕ, 0 < k ∧ k < 239 ∧ sigma 1 k * Nat.totient (239 - k) + 1 = x ^ 2 :=
  ⟨38, 89, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_240 :
    ∃ k x : ℕ, 0 < k ∧ k < 240 ∧ sigma 1 k * Nat.totient (240 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_241 :
    ∃ k x : ℕ, 0 < k ∧ k < 241 ∧ sigma 1 k * Nat.totient (241 - k) + 1 = x ^ 2 :=
  ⟨6, 47, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_242 :
    ∃ k x : ℕ, 0 < k ∧ k < 242 ∧ sigma 1 k * Nat.totient (242 - k) + 1 = x ^ 2 :=
  ⟨20, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_243 :
    ∃ k x : ℕ, 0 < k ∧ k < 243 ∧ sigma 1 k * Nat.totient (243 - k) + 1 = x ^ 2 :=
  ⟨28, 97, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_244 :
    ∃ k x : ℕ, 0 < k ∧ k < 244 ∧ sigma 1 k * Nat.totient (244 - k) + 1 = x ^ 2 :=
  ⟨3, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_245 :
    ∃ k x : ℕ, 0 < k ∧ k < 245 ∧ sigma 1 k * Nat.totient (245 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_246 :
    ∃ k x : ℕ, 0 < k ∧ k < 246 ∧ sigma 1 k * Nat.totient (246 - k) + 1 = x ^ 2 :=
  ⟨1, 13, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_247 :
    ∃ k x : ℕ, 0 < k ∧ k < 247 ∧ sigma 1 k * Nat.totient (247 - k) + 1 = x ^ 2 :=
  ⟨1, 9, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_248 :
    ∃ k x : ℕ, 0 < k ∧ k < 248 ∧ sigma 1 k * Nat.totient (248 - k) + 1 = x ^ 2 :=
  ⟨4, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_249 :
    ∃ k x : ℕ, 0 < k ∧ k < 249 ∧ sigma 1 k * Nat.totient (249 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_250 :
    ∃ k x : ℕ, 0 < k ∧ k < 250 ∧ sigma 1 k * Nat.totient (250 - k) + 1 = x ^ 2 :=
  ⟨2, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_251 :
    ∃ k x : ℕ, 0 < k ∧ k < 251 ∧ sigma 1 k * Nat.totient (251 - k) + 1 = x ^ 2 :=
  ⟨7, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_252 :
    ∃ k x : ℕ, 0 < k ∧ k < 252 ∧ sigma 1 k * Nat.totient (252 - k) + 1 = x ^ 2 :=
  ⟨4, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_253 :
    ∃ k x : ℕ, 0 < k ∧ k < 253 ∧ sigma 1 k * Nat.totient (253 - k) + 1 = x ^ 2 :=
  ⟨50, 125, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_254 :
    ∃ k x : ℕ, 0 < k ∧ k < 254 ∧ sigma 1 k * Nat.totient (254 - k) + 1 = x ^ 2 :=
  ⟨17, 53, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_255 :
    ∃ k x : ℕ, 0 < k ∧ k < 255 ∧ sigma 1 k * Nat.totient (255 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_256 :
    ∃ k x : ℕ, 0 < k ∧ k < 256 ∧ sigma 1 k * Nat.totient (256 - k) + 1 = x ^ 2 :=
  ⟨9, 53, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_257 :
    ∃ k x : ℕ, 0 < k ∧ k < 257 ∧ sigma 1 k * Nat.totient (257 - k) + 1 = x ^ 2 :=
  ⟨11, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_258 :
    ∃ k x : ℕ, 0 < k ∧ k < 258 ∧ sigma 1 k * Nat.totient (258 - k) + 1 = x ^ 2 :=
  ⟨19, 69, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_259 :
    ∃ k x : ℕ, 0 < k ∧ k < 259 ∧ sigma 1 k * Nat.totient (259 - k) + 1 = x ^ 2 :=
  ⟨58, 109, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_260 :
    ∃ k x : ℕ, 0 < k ∧ k < 260 ∧ sigma 1 k * Nat.totient (260 - k) + 1 = x ^ 2 :=
  ⟨13, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_261 :
    ∃ k x : ℕ, 0 < k ∧ k < 261 ∧ sigma 1 k * Nat.totient (261 - k) + 1 = x ^ 2 :=
  ⟨13, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_262 :
    ∃ k x : ℕ, 0 < k ∧ k < 262 ∧ sigma 1 k * Nat.totient (262 - k) + 1 = x ^ 2 :=
  ⟨1, 13, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_263 :
    ∃ k x : ℕ, 0 < k ∧ k < 263 ∧ sigma 1 k * Nat.totient (263 - k) + 1 = x ^ 2 :=
  ⟨19, 49, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_264 :
    ∃ k x : ℕ, 0 < k ∧ k < 264 ∧ sigma 1 k * Nat.totient (264 - k) + 1 = x ^ 2 :=
  ⟨14, 49, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_265 :
    ∃ k x : ℕ, 0 < k ∧ k < 265 ∧ sigma 1 k * Nat.totient (265 - k) + 1 = x ^ 2 :=
  ⟨1, 9, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_266 :
    ∃ k x : ℕ, 0 < k ∧ k < 266 ∧ sigma 1 k * Nat.totient (266 - k) + 1 = x ^ 2 :=
  ⟨41, 71, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_267 :
    ∃ k x : ℕ, 0 < k ∧ k < 267 ∧ sigma 1 k * Nat.totient (267 - k) + 1 = x ^ 2 :=
  ⟨2, 25, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_268 :
    ∃ k x : ℕ, 0 < k ∧ k < 268 ∧ sigma 1 k * Nat.totient (268 - k) + 1 = x ^ 2 :=
  ⟨9, 53, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_269 :
    ∃ k x : ℕ, 0 < k ∧ k < 269 ∧ sigma 1 k * Nat.totient (269 - k) + 1 = x ^ 2 :=
  ⟨2, 23, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_270 :
    ∃ k x : ℕ, 0 < k ∧ k < 270 ∧ sigma 1 k * Nat.totient (270 - k) + 1 = x ^ 2 :=
  ⟨6, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_271 :
    ∃ k x : ℕ, 0 < k ∧ k < 271 ∧ sigma 1 k * Nat.totient (271 - k) + 1 = x ^ 2 :=
  ⟨3, 23, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_272 :
    ∃ k x : ℕ, 0 < k ∧ k < 272 ∧ sigma 1 k * Nat.totient (272 - k) + 1 = x ^ 2 :=
  ⟨13, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_273 :
    ∃ k x : ℕ, 0 < k ∧ k < 273 ∧ sigma 1 k * Nat.totient (273 - k) + 1 = x ^ 2 :=
  ⟨3, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_274 :
    ∃ k x : ℕ, 0 < k ∧ k < 274 ∧ sigma 1 k * Nat.totient (274 - k) + 1 = x ^ 2 :=
  ⟨26, 71, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_275 :
    ∃ k x : ℕ, 0 < k ∧ k < 275 ∧ sigma 1 k * Nat.totient (275 - k) + 1 = x ^ 2 :=
  ⟨11, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_276 :
    ∃ k x : ℕ, 0 < k ∧ k < 276 ∧ sigma 1 k * Nat.totient (276 - k) + 1 = x ^ 2 :=
  ⟨27, 81, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_277 :
    ∃ k x : ℕ, 0 < k ∧ k < 277 ∧ sigma 1 k * Nat.totient (277 - k) + 1 = x ^ 2 :=
  ⟨19, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_278 :
    ∃ k x : ℕ, 0 < k ∧ k < 278 ∧ sigma 1 k * Nat.totient (278 - k) + 1 = x ^ 2 :=
  ⟨12, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_279 :
    ∃ k x : ℕ, 0 < k ∧ k < 279 ∧ sigma 1 k * Nat.totient (279 - k) + 1 = x ^ 2 :=
  ⟨70, 161, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_280 :
    ∃ k x : ℕ, 0 < k ∧ k < 280 ∧ sigma 1 k * Nat.totient (280 - k) + 1 = x ^ 2 :=
  ⟨22, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_281 :
    ∃ k x : ℕ, 0 < k ∧ k < 281 ∧ sigma 1 k * Nat.totient (281 - k) + 1 = x ^ 2 :=
  ⟨5, 23, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_282 :
    ∃ k x : ℕ, 0 < k ∧ k < 282 ∧ sigma 1 k * Nat.totient (282 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_283 :
    ∃ k x : ℕ, 0 < k ∧ k < 283 ∧ sigma 1 k * Nat.totient (283 - k) + 1 = x ^ 2 :=
  ⟨2, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_284 :
    ∃ k x : ℕ, 0 < k ∧ k < 284 ∧ sigma 1 k * Nat.totient (284 - k) + 1 = x ^ 2 :=
  ⟨7, 47, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_285 :
    ∃ k x : ℕ, 0 < k ∧ k < 285 ∧ sigma 1 k * Nat.totient (285 - k) + 1 = x ^ 2 :=
  ⟨41, 71, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_286 :
    ∃ k x : ℕ, 0 < k ∧ k < 286 ∧ sigma 1 k * Nat.totient (286 - k) + 1 = x ^ 2 :=
  ⟨5, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_287 :
    ∃ k x : ℕ, 0 < k ∧ k < 287 ∧ sigma 1 k * Nat.totient (287 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_288 :
    ∃ k x : ℕ, 0 < k ∧ k < 288 ∧ sigma 1 k * Nat.totient (288 - k) + 1 = x ^ 2 :=
  ⟨2, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_289 :
    ∃ k x : ℕ, 0 < k ∧ k < 289 ∧ sigma 1 k * Nat.totient (289 - k) + 1 = x ^ 2 :=
  ⟨5, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_290 :
    ∃ k x : ℕ, 0 < k ∧ k < 290 ∧ sigma 1 k * Nat.totient (290 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_291 :
    ∃ k x : ℕ, 0 < k ∧ k < 291 ∧ sigma 1 k * Nat.totient (291 - k) + 1 = x ^ 2 :=
  ⟨4, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_292 :
    ∃ k x : ℕ, 0 < k ∧ k < 292 ∧ sigma 1 k * Nat.totient (292 - k) + 1 = x ^ 2 :=
  ⟨3, 33, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_293 :
    ∃ k x : ℕ, 0 < k ∧ k < 293 ∧ sigma 1 k * Nat.totient (293 - k) + 1 = x ^ 2 :=
  ⟨7, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_294 :
    ∃ k x : ℕ, 0 < k ∧ k < 294 ∧ sigma 1 k * Nat.totient (294 - k) + 1 = x ^ 2 :=
  ⟨29, 79, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_295 :
    ∃ k x : ℕ, 0 < k ∧ k < 295 ∧ sigma 1 k * Nat.totient (295 - k) + 1 = x ^ 2 :=
  ⟨11, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_296 :
    ∃ k x : ℕ, 0 < k ∧ k < 296 ∧ sigma 1 k * Nat.totient (296 - k) + 1 = x ^ 2 :=
  ⟨14, 47, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_297 :
    ∃ k x : ℕ, 0 < k ∧ k < 297 ∧ sigma 1 k * Nat.totient (297 - k) + 1 = x ^ 2 :=
  ⟨15, 47, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_298 :
    ∃ k x : ℕ, 0 < k ∧ k < 298 ∧ sigma 1 k * Nat.totient (298 - k) + 1 = x ^ 2 :=
  ⟨8, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_299 :
    ∃ k x : ℕ, 0 < k ∧ k < 299 ∧ sigma 1 k * Nat.totient (299 - k) + 1 = x ^ 2 :=
  ⟨13, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_300 :
    ∃ k x : ℕ, 0 < k ∧ k < 300 ∧ sigma 1 k * Nat.totient (300 - k) + 1 = x ^ 2 :=
  ⟨39, 97, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_301 :
    ∃ k x : ℕ, 0 < k ∧ k < 301 ∧ sigma 1 k * Nat.totient (301 - k) + 1 = x ^ 2 :=
  ⟨1, 9, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_302 :
    ∃ k x : ℕ, 0 < k ∧ k < 302 ∧ sigma 1 k * Nat.totient (302 - k) + 1 = x ^ 2 :=
  ⟨16, 61, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_303 :
    ∃ k x : ℕ, 0 < k ∧ k < 303 ∧ sigma 1 k * Nat.totient (303 - k) + 1 = x ^ 2 :=
  ⟨4, 43, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_304 :
    ∃ k x : ℕ, 0 < k ∧ k < 304 ∧ sigma 1 k * Nat.totient (304 - k) + 1 = x ^ 2 :=
  ⟨21, 95, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_305 :
    ∃ k x : ℕ, 0 < k ∧ k < 305 ∧ sigma 1 k * Nat.totient (305 - k) + 1 = x ^ 2 :=
  ⟨19, 49, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_306 :
    ∃ k x : ℕ, 0 < k ∧ k < 306 ∧ sigma 1 k * Nat.totient (306 - k) + 1 = x ^ 2 :=
  ⟨6, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_307 :
    ∃ k x : ℕ, 0 < k ∧ k < 307 ∧ sigma 1 k * Nat.totient (307 - k) + 1 = x ^ 2 :=
  ⟨6, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_308 :
    ∃ k x : ℕ, 0 < k ∧ k < 308 ∧ sigma 1 k * Nat.totient (308 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_309 :
    ∃ k x : ℕ, 0 < k ∧ k < 309 ∧ sigma 1 k * Nat.totient (309 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_310 :
    ∃ k x : ℕ, 0 < k ∧ k < 310 ∧ sigma 1 k * Nat.totient (310 - k) + 1 = x ^ 2 :=
  ⟨2, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_311 :
    ∃ k x : ℕ, 0 < k ∧ k < 311 ∧ sigma 1 k * Nat.totient (311 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_312 :
    ∃ k x : ℕ, 0 < k ∧ k < 312 ∧ sigma 1 k * Nat.totient (312 - k) + 1 = x ^ 2 :=
  ⟨2, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_313 :
    ∃ k x : ℕ, 0 < k ∧ k < 313 ∧ sigma 1 k * Nat.totient (313 - k) + 1 = x ^ 2 :=
  ⟨19, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_314 :
    ∃ k x : ℕ, 0 < k ∧ k < 314 ∧ sigma 1 k * Nat.totient (314 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_315 :
    ∃ k x : ℕ, 0 < k ∧ k < 315 ∧ sigma 1 k * Nat.totient (315 - k) + 1 = x ^ 2 :=
  ⟨7, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_316 :
    ∃ k x : ℕ, 0 < k ∧ k < 316 ∧ sigma 1 k * Nat.totient (316 - k) + 1 = x ^ 2 :=
  ⟨22, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_317 :
    ∃ k x : ℕ, 0 < k ∧ k < 317 ∧ sigma 1 k * Nat.totient (317 - k) + 1 = x ^ 2 :=
  ⟨3, 25, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_318 :
    ∃ k x : ℕ, 0 < k ∧ k < 318 ∧ sigma 1 k * Nat.totient (318 - k) + 1 = x ^ 2 :=
  ⟨24, 71, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_319 :
    ∃ k x : ℕ, 0 < k ∧ k < 319 ∧ sigma 1 k * Nat.totient (319 - k) + 1 = x ^ 2 :=
  ⟨3, 25, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_320 :
    ∃ k x : ℕ, 0 < k ∧ k < 320 ∧ sigma 1 k * Nat.totient (320 - k) + 1 = x ^ 2 :=
  ⟨19, 71, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_321 :
    ∃ k x : ℕ, 0 < k ∧ k < 321 ∧ sigma 1 k * Nat.totient (321 - k) + 1 = x ^ 2 :=
  ⟨2, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_322 :
    ∃ k x : ℕ, 0 < k ∧ k < 322 ∧ sigma 1 k * Nat.totient (322 - k) + 1 = x ^ 2 :=
  ⟨4, 27, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_323 :
    ∃ k x : ℕ, 0 < k ∧ k < 323 ∧ sigma 1 k * Nat.totient (323 - k) + 1 = x ^ 2 :=
  ⟨5, 25, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_324 :
    ∃ k x : ℕ, 0 < k ∧ k < 324 ∧ sigma 1 k * Nat.totient (324 - k) + 1 = x ^ 2 :=
  ⟨1, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_325 :
    ∃ k x : ℕ, 0 < k ∧ k < 325 ∧ sigma 1 k * Nat.totient (325 - k) + 1 = x ^ 2 :=
  ⟨3, 23, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_326 :
    ∃ k x : ℕ, 0 < k ∧ k < 326 ∧ sigma 1 k * Nat.totient (326 - k) + 1 = x ^ 2 :=
  ⟨10, 53, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_327 :
    ∃ k x : ℕ, 0 < k ∧ k < 327 ∧ sigma 1 k * Nat.totient (327 - k) + 1 = x ^ 2 :=
  ⟨19, 49, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_328 :
    ∃ k x : ℕ, 0 < k ∧ k < 328 ∧ sigma 1 k * Nat.totient (328 - k) + 1 = x ^ 2 :=
  ⟨3, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_329 :
    ∃ k x : ℕ, 0 < k ∧ k < 329 ∧ sigma 1 k * Nat.totient (329 - k) + 1 = x ^ 2 :=
  ⟨4, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_330 :
    ∃ k x : ℕ, 0 < k ∧ k < 330 ∧ sigma 1 k * Nat.totient (330 - k) + 1 = x ^ 2 :=
  ⟨20, 71, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_331 :
    ∃ k x : ℕ, 0 < k ∧ k < 331 ∧ sigma 1 k * Nat.totient (331 - k) + 1 = x ^ 2 :=
  ⟨1, 9, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_332 :
    ∃ k x : ℕ, 0 < k ∧ k < 332 ∧ sigma 1 k * Nat.totient (332 - k) + 1 = x ^ 2 :=
  ⟨19, 79, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_333 :
    ∃ k x : ℕ, 0 < k ∧ k < 333 ∧ sigma 1 k * Nat.totient (333 - k) + 1 = x ^ 2 :=
  ⟨5, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_334 :
    ∃ k x : ℕ, 0 < k ∧ k < 334 ∧ sigma 1 k * Nat.totient (334 - k) + 1 = x ^ 2 :=
  ⟨26, 71, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_335 :
    ∃ k x : ℕ, 0 < k ∧ k < 335 ∧ sigma 1 k * Nat.totient (335 - k) + 1 = x ^ 2 :=
  ⟨13, 43, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_336 :
    ∃ k x : ℕ, 0 < k ∧ k < 336 ∧ sigma 1 k * Nat.totient (336 - k) + 1 = x ^ 2 :=
  ⟨6, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_337 :
    ∃ k x : ℕ, 0 < k ∧ k < 337 ∧ sigma 1 k * Nat.totient (337 - k) + 1 = x ^ 2 :=
  ⟨59, 91, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_338 :
    ∃ k x : ℕ, 0 < k ∧ k < 338 ∧ sigma 1 k * Nat.totient (338 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_339 :
    ∃ k x : ℕ, 0 < k ∧ k < 339 ∧ sigma 1 k * Nat.totient (339 - k) + 1 = x ^ 2 :=
  ⟨4, 43, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_340 :
    ∃ k x : ℕ, 0 < k ∧ k < 340 ∧ sigma 1 k * Nat.totient (340 - k) + 1 = x ^ 2 :=
  ⟨1, 15, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_341 :
    ∃ k x : ℕ, 0 < k ∧ k < 341 ∧ sigma 1 k * Nat.totient (341 - k) + 1 = x ^ 2 :=
  ⟨3, 25, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_342 :
    ∃ k x : ℕ, 0 < k ∧ k < 342 ∧ sigma 1 k * Nat.totient (342 - k) + 1 = x ^ 2 :=
  ⟨9, 53, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_343 :
    ∃ k x : ℕ, 0 < k ∧ k < 343 ∧ sigma 1 k * Nat.totient (343 - k) + 1 = x ^ 2 :=
  ⟨21, 65, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_344 :
    ∃ k x : ℕ, 0 < k ∧ k < 344 ∧ sigma 1 k * Nat.totient (344 - k) + 1 = x ^ 2 :=
  ⟨49, 115, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_345 :
    ∃ k x : ℕ, 0 < k ∧ k < 345 ∧ sigma 1 k * Nat.totient (345 - k) + 1 = x ^ 2 :=
  ⟨1, 13, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_346 :
    ∃ k x : ℕ, 0 < k ∧ k < 346 ∧ sigma 1 k * Nat.totient (346 - k) + 1 = x ^ 2 :=
  ⟨13, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_347 :
    ∃ k x : ℕ, 0 < k ∧ k < 347 ∧ sigma 1 k * Nat.totient (347 - k) + 1 = x ^ 2 :=
  ⟨2, 23, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_348 :
    ∃ k x : ℕ, 0 < k ∧ k < 348 ∧ sigma 1 k * Nat.totient (348 - k) + 1 = x ^ 2 :=
  ⟨7, 49, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_349 :
    ∃ k x : ℕ, 0 < k ∧ k < 349 ∧ sigma 1 k * Nat.totient (349 - k) + 1 = x ^ 2 :=
  ⟨12, 97, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_350 :
    ∃ k x : ℕ, 0 < k ∧ k < 350 ∧ sigma 1 k * Nat.totient (350 - k) + 1 = x ^ 2 :=
  ⟨102, 161, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_351 :
    ∃ k x : ℕ, 0 < k ∧ k < 351 ∧ sigma 1 k * Nat.totient (351 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_352 :
    ∃ k x : ℕ, 0 < k ∧ k < 352 ∧ sigma 1 k * Nat.totient (352 - k) + 1 = x ^ 2 :=
  ⟨2, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_353 :
    ∃ k x : ℕ, 0 < k ∧ k < 353 ∧ sigma 1 k * Nat.totient (353 - k) + 1 = x ^ 2 :=
  ⟨22, 109, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_354 :
    ∃ k x : ℕ, 0 < k ∧ k < 354 ∧ sigma 1 k * Nat.totient (354 - k) + 1 = x ^ 2 :=
  ⟨4, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_355 :
    ∃ k x : ℕ, 0 < k ∧ k < 355 ∧ sigma 1 k * Nat.totient (355 - k) + 1 = x ^ 2 :=
  ⟨17, 53, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_356 :
    ∃ k x : ℕ, 0 < k ∧ k < 356 ∧ sigma 1 k * Nat.totient (356 - k) + 1 = x ^ 2 :=
  ⟨8, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_357 :
    ∃ k x : ℕ, 0 < k ∧ k < 357 ∧ sigma 1 k * Nat.totient (357 - k) + 1 = x ^ 2 :=
  ⟨2, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_358 :
    ∃ k x : ℕ, 0 < k ∧ k < 358 ∧ sigma 1 k * Nat.totient (358 - k) + 1 = x ^ 2 :=
  ⟨2, 23, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_359 :
    ∃ k x : ℕ, 0 < k ∧ k < 359 ∧ sigma 1 k * Nat.totient (359 - k) + 1 = x ^ 2 :=
  ⟨6, 65, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_360 :
    ∃ k x : ℕ, 0 < k ∧ k < 360 ∧ sigma 1 k * Nat.totient (360 - k) + 1 = x ^ 2 :=
  ⟨5, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_361 :
    ∃ k x : ℕ, 0 < k ∧ k < 361 ∧ sigma 1 k * Nat.totient (361 - k) + 1 = x ^ 2 :=
  ⟨17, 55, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_362 :
    ∃ k x : ℕ, 0 < k ∧ k < 362 ∧ sigma 1 k * Nat.totient (362 - k) + 1 = x ^ 2 :=
  ⟨2, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_363 :
    ∃ k x : ℕ, 0 < k ∧ k < 363 ∧ sigma 1 k * Nat.totient (363 - k) + 1 = x ^ 2 :=
  ⟨13, 41, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_364 :
    ∃ k x : ℕ, 0 < k ∧ k < 364 ∧ sigma 1 k * Nat.totient (364 - k) + 1 = x ^ 2 :=
  ⟨3, 37, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_365 :
    ∃ k x : ℕ, 0 < k ∧ k < 365 ∧ sigma 1 k * Nat.totient (365 - k) + 1 = x ^ 2 :=
  ⟨10, 71, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_366 :
    ∃ k x : ℕ, 0 < k ∧ k < 366 ∧ sigma 1 k * Nat.totient (366 - k) + 1 = x ^ 2 :=
  ⟨1, 17, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_367 :
    ∃ k x : ℕ, 0 < k ∧ k < 367 ∧ sigma 1 k * Nat.totient (367 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_368 :
    ∃ k x : ℕ, 0 < k ∧ k < 368 ∧ sigma 1 k * Nat.totient (368 - k) + 1 = x ^ 2 :=
  ⟨2, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_369 :
    ∃ k x : ℕ, 0 < k ∧ k < 369 ∧ sigma 1 k * Nat.totient (369 - k) + 1 = x ^ 2 :=
  ⟨19, 49, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_370 :
    ∃ k x : ℕ, 0 < k ∧ k < 370 ∧ sigma 1 k * Nat.totient (370 - k) + 1 = x ^ 2 :=
  ⟨2, 23, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_371 :
    ∃ k x : ℕ, 0 < k ∧ k < 371 ∧ sigma 1 k * Nat.totient (371 - k) + 1 = x ^ 2 :=
  ⟨15, 65, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_372 :
    ∃ k x : ℕ, 0 < k ∧ k < 372 ∧ sigma 1 k * Nat.totient (372 - k) + 1 = x ^ 2 :=
  ⟨3, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_373 :
    ∃ k x : ℕ, 0 < k ∧ k < 373 ∧ sigma 1 k * Nat.totient (373 - k) + 1 = x ^ 2 :=
  ⟨1, 11, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_374 :
    ∃ k x : ℕ, 0 < k ∧ k < 374 ∧ sigma 1 k * Nat.totient (374 - k) + 1 = x ^ 2 :=
  ⟨2, 19, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_375 :
    ∃ k x : ℕ, 0 < k ∧ k < 375 ∧ sigma 1 k * Nat.totient (375 - k) + 1 = x ^ 2 :=
  ⟨25, 61, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_376 :
    ∃ k x : ℕ, 0 < k ∧ k < 376 ∧ sigma 1 k * Nat.totient (376 - k) + 1 = x ^ 2 :=
  ⟨4, 29, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_377 :
    ∃ k x : ℕ, 0 < k ∧ k < 377 ∧ sigma 1 k * Nat.totient (377 - k) + 1 = x ^ 2 :=
  ⟨48, 185, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_378 :
    ∃ k x : ℕ, 0 < k ∧ k < 378 ∧ sigma 1 k * Nat.totient (378 - k) + 1 = x ^ 2 :=
  ⟨104, 169, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_379 :
    ∃ k x : ℕ, 0 < k ∧ k < 379 ∧ sigma 1 k * Nat.totient (379 - k) + 1 = x ^ 2 :=
  ⟨5, 31, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_380 :
    ∃ k x : ℕ, 0 < k ∧ k < 380 ∧ sigma 1 k * Nat.totient (380 - k) + 1 = x ^ 2 :=
  ⟨41, 97, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_block_81_100 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 100) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100

private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120

private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140

private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160

private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180

private theorem exists_block_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220

private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240

private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260

private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280

private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320

private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340

private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360

private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  interval_cases n
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380

private theorem exists_of_range (n : ℕ) (hn : 80 < n) (hN : n ≤ 380) :
    ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2 := by
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_81_100 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h101)
  rcases Nat.lt_or_ge n 121 with h121 | h121
  · exact exists_block_101_120 n h101 (Nat.lt_succ_iff.mp h121)
  rcases Nat.lt_or_ge n 141 with h141 | h141
  · exact exists_block_121_140 n h121 (Nat.lt_succ_iff.mp h141)
  rcases Nat.lt_or_ge n 161 with h161 | h161
  · exact exists_block_141_160 n h141 (Nat.lt_succ_iff.mp h161)
  rcases Nat.lt_or_ge n 181 with h181 | h181
  · exact exists_block_161_180 n h161 (Nat.lt_succ_iff.mp h181)
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact exists_block_181_200 n h181 (Nat.lt_succ_iff.mp h201)
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n h201 (Nat.lt_succ_iff.mp h221)
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241)
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact exists_block_241_260 n h241 (Nat.lt_succ_iff.mp h261)
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact exists_block_261_280 n h261 (Nat.lt_succ_iff.mp h281)
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact exists_block_281_300 n h281 (Nat.lt_succ_iff.mp h301)
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n h301 (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341)
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361)
  exact exists_block_361_380 n h361 hN

end OMA.R_oeis_a234308_R1_H4_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a234308_R1_H4_R2_H2_R1.H1 := by
  intro n hn hN
  exact OMA.R_oeis_a234308_R1_H4_R2_H2_R1.exists_of_range n hn hN

