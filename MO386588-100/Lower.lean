import Search
namespace MO386588
theorem lower3 : search 3 1 = false := by native_decide
theorem lower4 : search 4 1 = false := by native_decide
theorem lower5 : search 5 1 = false := by native_decide
theorem lower6 : search 6 1 = false := by native_decide
theorem lower7 : search 7 1 = false := by native_decide
theorem lower8 : search 8 1 = false := by native_decide
theorem lower9 : search 9 1 = false := by native_decide
theorem lower10 : search 10 1 = false := by native_decide
theorem lower11 : search 11 1 = false := by native_decide
theorem lower12 : search 12 2 = false := by native_decide
theorem lower13 : search 13 2 = false := by native_decide
theorem lower14 : search 14 2 = false := by native_decide
theorem lower15 : search 15 2 = false := by native_decide
theorem lower16 : search 16 2 = false := by native_decide
theorem lower17 : search 17 2 = false := by native_decide
theorem lower18 : search 18 2 = false := by native_decide
theorem lower19 : search 19 2 = false := by native_decide
theorem lower20 : search 20 2 = false := by native_decide
theorem lower21 : search 21 2 = false := by native_decide
theorem lower22 : search 22 2 = false := by native_decide
theorem lower23 : search 23 2 = false := by native_decide
theorem lower24 : search 24 2 = false := by native_decide
theorem lower25 : search 25 2 = false := by native_decide
theorem lower26 : search 26 2 = false := by native_decide
theorem lower27 : search 27 2 = false := by native_decide
theorem lower28 : search 28 2 = false := by native_decide
theorem lower29 : search 29 2 = false := by native_decide
theorem lower30 : search 30 2 = false := by native_decide
theorem lower31 : search 31 2 = false := by native_decide
theorem lower32 : search 32 2 = false := by native_decide
theorem lower33 : search 33 2 = false := by native_decide
theorem lower34 : search 34 2 = false := by native_decide
theorem lower35 : search 35 2 = false := by native_decide
theorem lower36 : search 36 2 = false := by native_decide
theorem lower37 : search 37 2 = false := by native_decide
theorem lower38 : search 38 2 = false := by native_decide
theorem lower39 : search 39 2 = false := by native_decide
theorem lower40 : search 40 2 = false := by native_decide
theorem lower41 : search 41 2 = false := by native_decide
theorem lower42 : search 42 3 = false := by native_decide
theorem lower43 : search 43 2 = false := by native_decide
theorem lower44 : search 44 3 = false := by native_decide
theorem lower45 : search 45 3 = false := by native_decide
theorem lower46 : search 46 3 = false := by native_decide
theorem lower47 : search 47 2 = false := by native_decide
theorem lower48 : search 48 3 = false := by native_decide
theorem lower49 : search 49 3 = false := by native_decide
theorem lower50 : search 50 3 = false := by native_decide
theorem lower51 : search 51 3 = false := by native_decide
theorem lower52 : search 52 3 = false := by native_decide
theorem lower53 : search 53 3 = false := by native_decide
theorem lower54 : search 54 3 = false := by native_decide
theorem lower55 : search 55 3 = false := by native_decide
theorem lower56 : search 56 3 = false := by native_decide
theorem lower57 : search 57 3 = false := by native_decide
theorem lower58 : search 58 3 = false := by native_decide
theorem lower59 : search 59 3 = false := by native_decide
theorem lower60 : search 60 3 = false := by native_decide
theorem lower61 : search 61 3 = false := by native_decide
theorem lower62 : search 62 3 = false := by native_decide
theorem lower63 : search 63 3 = false := by native_decide
theorem lower64 : search 64 3 = false := by native_decide
theorem lower65 : search 65 3 = false := by native_decide
theorem lower66 : search 66 3 = false := by native_decide
theorem lower67 : search 67 3 = false := by native_decide
theorem lower68 : search 68 3 = false := by native_decide
theorem lower69 : search 69 3 = false := by native_decide
theorem lower70 : search 70 3 = false := by native_decide
theorem lower71 : search 71 3 = false := by native_decide
theorem lower72 : search 72 3 = false := by native_decide
theorem lower73 : search 73 3 = false := by native_decide
theorem lower74 : search 74 3 = false := by native_decide
theorem lower75 : search 75 3 = false := by native_decide
theorem lower76 : search 76 3 = false := by native_decide
theorem lower77 : search 77 3 = false := by native_decide
theorem lower78 : search 78 3 = false := by native_decide
theorem lower79 : search 79 3 = false := by native_decide
theorem lower80 : search 80 3 = false := by native_decide
theorem lower81 : search 81 3 = false := by native_decide
theorem lower82 : search 82 3 = false := by native_decide
theorem lower83 : search 83 3 = false := by native_decide
theorem lower84 : search 84 3 = false := by native_decide
theorem lower85 : search 85 3 = false := by native_decide
theorem lower86 : search 86 3 = false := by native_decide
theorem lower87 : search 87 3 = false := by native_decide
theorem lower88 : search 88 3 = false := by native_decide
theorem lower89 : search 89 3 = false := by native_decide
theorem lower90 : search 90 3 = false := by native_decide
theorem lower91 : search 91 3 = false := by native_decide
theorem lower92 : search 92 3 = false := by native_decide
theorem lower93 : search 93 3 = false := by native_decide
theorem lower94 : search 94 3 = false := by native_decide
theorem lower95 : search 95 3 = false := by native_decide
theorem lower96 : search 96 3 = false := by native_decide
theorem lower97 : search 97 3 = false := by native_decide
theorem lower98 : search 98 3 = false := by native_decide
theorem lower99 : search 99 3 = false := by native_decide
theorem lower100 : search 100 3 = false := by native_decide

theorem lowerTable (n : Nat) (lo : 3 ≤ n) (hi : n ≤ 100) : search n (value n - 1) = false := by
  by_cases h3 : n = 3
  · subst n; exact lower3
  by_cases h4 : n = 4
  · subst n; exact lower4
  by_cases h5 : n = 5
  · subst n; exact lower5
  by_cases h6 : n = 6
  · subst n; exact lower6
  by_cases h7 : n = 7
  · subst n; exact lower7
  by_cases h8 : n = 8
  · subst n; exact lower8
  by_cases h9 : n = 9
  · subst n; exact lower9
  by_cases h10 : n = 10
  · subst n; exact lower10
  by_cases h11 : n = 11
  · subst n; exact lower11
  by_cases h12 : n = 12
  · subst n; exact lower12
  by_cases h13 : n = 13
  · subst n; exact lower13
  by_cases h14 : n = 14
  · subst n; exact lower14
  by_cases h15 : n = 15
  · subst n; exact lower15
  by_cases h16 : n = 16
  · subst n; exact lower16
  by_cases h17 : n = 17
  · subst n; exact lower17
  by_cases h18 : n = 18
  · subst n; exact lower18
  by_cases h19 : n = 19
  · subst n; exact lower19
  by_cases h20 : n = 20
  · subst n; exact lower20
  by_cases h21 : n = 21
  · subst n; exact lower21
  by_cases h22 : n = 22
  · subst n; exact lower22
  by_cases h23 : n = 23
  · subst n; exact lower23
  by_cases h24 : n = 24
  · subst n; exact lower24
  by_cases h25 : n = 25
  · subst n; exact lower25
  by_cases h26 : n = 26
  · subst n; exact lower26
  by_cases h27 : n = 27
  · subst n; exact lower27
  by_cases h28 : n = 28
  · subst n; exact lower28
  by_cases h29 : n = 29
  · subst n; exact lower29
  by_cases h30 : n = 30
  · subst n; exact lower30
  by_cases h31 : n = 31
  · subst n; exact lower31
  by_cases h32 : n = 32
  · subst n; exact lower32
  by_cases h33 : n = 33
  · subst n; exact lower33
  by_cases h34 : n = 34
  · subst n; exact lower34
  by_cases h35 : n = 35
  · subst n; exact lower35
  by_cases h36 : n = 36
  · subst n; exact lower36
  by_cases h37 : n = 37
  · subst n; exact lower37
  by_cases h38 : n = 38
  · subst n; exact lower38
  by_cases h39 : n = 39
  · subst n; exact lower39
  by_cases h40 : n = 40
  · subst n; exact lower40
  by_cases h41 : n = 41
  · subst n; exact lower41
  by_cases h42 : n = 42
  · subst n; exact lower42
  by_cases h43 : n = 43
  · subst n; exact lower43
  by_cases h44 : n = 44
  · subst n; exact lower44
  by_cases h45 : n = 45
  · subst n; exact lower45
  by_cases h46 : n = 46
  · subst n; exact lower46
  by_cases h47 : n = 47
  · subst n; exact lower47
  by_cases h48 : n = 48
  · subst n; exact lower48
  by_cases h49 : n = 49
  · subst n; exact lower49
  by_cases h50 : n = 50
  · subst n; exact lower50
  by_cases h51 : n = 51
  · subst n; exact lower51
  by_cases h52 : n = 52
  · subst n; exact lower52
  by_cases h53 : n = 53
  · subst n; exact lower53
  by_cases h54 : n = 54
  · subst n; exact lower54
  by_cases h55 : n = 55
  · subst n; exact lower55
  by_cases h56 : n = 56
  · subst n; exact lower56
  by_cases h57 : n = 57
  · subst n; exact lower57
  by_cases h58 : n = 58
  · subst n; exact lower58
  by_cases h59 : n = 59
  · subst n; exact lower59
  by_cases h60 : n = 60
  · subst n; exact lower60
  by_cases h61 : n = 61
  · subst n; exact lower61
  by_cases h62 : n = 62
  · subst n; exact lower62
  by_cases h63 : n = 63
  · subst n; exact lower63
  by_cases h64 : n = 64
  · subst n; exact lower64
  by_cases h65 : n = 65
  · subst n; exact lower65
  by_cases h66 : n = 66
  · subst n; exact lower66
  by_cases h67 : n = 67
  · subst n; exact lower67
  by_cases h68 : n = 68
  · subst n; exact lower68
  by_cases h69 : n = 69
  · subst n; exact lower69
  by_cases h70 : n = 70
  · subst n; exact lower70
  by_cases h71 : n = 71
  · subst n; exact lower71
  by_cases h72 : n = 72
  · subst n; exact lower72
  by_cases h73 : n = 73
  · subst n; exact lower73
  by_cases h74 : n = 74
  · subst n; exact lower74
  by_cases h75 : n = 75
  · subst n; exact lower75
  by_cases h76 : n = 76
  · subst n; exact lower76
  by_cases h77 : n = 77
  · subst n; exact lower77
  by_cases h78 : n = 78
  · subst n; exact lower78
  by_cases h79 : n = 79
  · subst n; exact lower79
  by_cases h80 : n = 80
  · subst n; exact lower80
  by_cases h81 : n = 81
  · subst n; exact lower81
  by_cases h82 : n = 82
  · subst n; exact lower82
  by_cases h83 : n = 83
  · subst n; exact lower83
  by_cases h84 : n = 84
  · subst n; exact lower84
  by_cases h85 : n = 85
  · subst n; exact lower85
  by_cases h86 : n = 86
  · subst n; exact lower86
  by_cases h87 : n = 87
  · subst n; exact lower87
  by_cases h88 : n = 88
  · subst n; exact lower88
  by_cases h89 : n = 89
  · subst n; exact lower89
  by_cases h90 : n = 90
  · subst n; exact lower90
  by_cases h91 : n = 91
  · subst n; exact lower91
  by_cases h92 : n = 92
  · subst n; exact lower92
  by_cases h93 : n = 93
  · subst n; exact lower93
  by_cases h94 : n = 94
  · subst n; exact lower94
  by_cases h95 : n = 95
  · subst n; exact lower95
  by_cases h96 : n = 96
  · subst n; exact lower96
  by_cases h97 : n = 97
  · subst n; exact lower97
  by_cases h98 : n = 98
  · subst n; exact lower98
  by_cases h99 : n = 99
  · subst n; exact lower99
  by_cases h100 : n = 100
  · subst n; exact lower100
  omega
end MO386588
