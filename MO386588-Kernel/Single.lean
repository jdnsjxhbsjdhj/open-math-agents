import Core
namespace MO386588
set_option maxHeartbeats 8000000 in
theorem s5 : check only42 21 6 65535 1 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s24 : check only42 22 5 443 5 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s20 : check only42 22 5 765 3 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s12 : check only42 22 5 153 15 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s17 : check only42 22 5 17 9 15 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s26 : check only42 22 5 17 27 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s25 : check only42 22 5 85 27 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s22 : check only42 22 5 17 45 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s6 : check only42 21 6 33 2047 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s30 : check only42 22 5 51 9 5 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s21 : check only42 22 5 51 45 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s9 : check only42 21 6 4095 17 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s29 : check only42 22 5 85 9 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s28 : check only42 22 5 153 5 3 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s14 : check only42 21 6 8191 9 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s10 : check only42 21 6 33 17 127 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s8 : check only42 21 6 561 127 1 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s16 : check only42 21 6 33 255 9 = false := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem s15 : check only42 21 6 297 255 1 = false := by decide +kernel
theorem s4 : check only42 22 5 2047 1 1 = false := 
  fork only42 21 5 2047 1 1 s5 s6 s6
theorem s7 : check only42 22 5 17 127 1 = false := 
  fork only42 21 5 17 127 1 s8 s9 s10
theorem s3 : check only42 23 4 127 1 1 = false := 
  fork only42 22 4 127 1 1 s4 s7 s7
theorem s13 : check only42 22 5 255 9 1 = false := 
  fork only42 21 5 255 9 1 s14 s15 s16
theorem s11 : check only42 23 4 9 15 1 = false := 
  fork only42 22 4 9 15 1 s12 s13 s17
theorem s2 : check only42 24 3 15 1 1 = false := 
  fork only42 23 3 15 1 1 s3 s11 s11
theorem s19 : check only42 23 4 45 3 1 = false := 
  fork only42 22 4 45 3 1 s20 s21 s22
theorem s23 : check only42 23 4 27 5 1 = false := 
  fork only42 22 4 27 5 1 s24 s25 s26
theorem s27 : check only42 23 4 9 5 3 = false := 
  fork only42 22 4 9 5 3 s28 s29 s30
theorem s18 : check only42 24 3 5 3 1 = false := 
  fork only42 23 3 5 3 1 s19 s23 s27
theorem s1 : check only42 25 2 3 1 1 = false := 
  fork only42 24 2 3 1 1 s2 s18 s18
theorem s0 : check only42 26 1 1 1 1 = false := 
  fork only42 25 1 1 1 1 s1 s1 s1
end MO386588
