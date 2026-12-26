import OMAReductions.R_oeis_a160266_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a160266

private def reaches (m : ℕ) := ∃ k : ℕ, f^[k] m = 1

private theorem step (m u e : ℕ)
    (cert : 2^e ∣ 3*m+1 ∧ (¬ 2^(e+1) ∣ 3*m+1) ∧ (3*m+1)/2^e = u) (hu : reaches u) : reaches m := by
  have hn : 3*m+1 ≠ 0 := Nat.succ_ne_zero _
  have he : padicValNat 2 (3*m+1) = e := by
    have lo := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) hn).mp cert.1
    have hi : ¬ e+1 ≤ padicValNat 2 (3*m+1) :=
      fun h => cert.2.1 ((Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) hn).mpr h)
    omega
  have h : f m = u := by unfold f; rw [he]; exact cert.2.2
  obtain ⟨k, hk⟩ := hu
  exact ⟨k+1, by rw [Function.iterate_succ_apply, h, hk]⟩

private theorem at1 : reaches 1 := ⟨0, rfl⟩
private theorem at5 : reaches 5 := step 5 1 4 (by decide) at1
private theorem at13 : reaches 13 := step 13 5 3 (by decide) at5
private theorem at17 : reaches 17 := step 17 13 2 (by decide) at13
private theorem at11 : reaches 11 := step 11 17 1 (by decide) at17
private theorem at7 : reaches 7 := step 7 11 1 (by decide) at11
private theorem at53 : reaches 53 := step 53 5 5 (by decide) at5
private theorem at35 : reaches 35 := step 35 53 1 (by decide) at53
private theorem at23 : reaches 23 := step 23 35 1 (by decide) at35
private theorem at15 : reaches 15 := step 15 23 1 (by decide) at23
private theorem at61 : reaches 61 := step 61 23 3 (by decide) at23
private theorem at325 : reaches 325 := step 325 61 4 (by decide) at61
private theorem at433 : reaches 433 := step 433 325 2 (by decide) at325
private theorem at577 : reaches 577 := step 577 433 2 (by decide) at433
private theorem at3077 : reaches 3077 := step 3077 577 4 (by decide) at577
private theorem at2051 : reaches 2051 := step 2051 3077 1 (by decide) at3077
private theorem at1367 : reaches 1367 := step 1367 2051 1 (by decide) at2051
private theorem at911 : reaches 911 := step 911 1367 1 (by decide) at1367
private theorem at2429 : reaches 2429 := step 2429 911 3 (by decide) at911
private theorem at1619 : reaches 1619 := step 1619 2429 1 (by decide) at2429
private theorem at1079 : reaches 1079 := step 1079 1619 1 (by decide) at1619
private theorem at719 : reaches 719 := step 719 1079 1 (by decide) at1079
private theorem at479 : reaches 479 := step 479 719 1 (by decide) at719
private theorem at319 : reaches 319 := step 319 479 1 (by decide) at479
private theorem at425 : reaches 425 := step 425 319 2 (by decide) at319
private theorem at283 : reaches 283 := step 283 425 1 (by decide) at425
private theorem at377 : reaches 377 := step 377 283 2 (by decide) at283
private theorem at251 : reaches 251 := step 251 377 1 (by decide) at377
private theorem at167 : reaches 167 := step 167 251 1 (by decide) at251
private theorem at445 : reaches 445 := step 445 167 3 (by decide) at167
private theorem at593 : reaches 593 := step 593 445 2 (by decide) at445
private theorem at395 : reaches 395 := step 395 593 1 (by decide) at593
private theorem at263 : reaches 263 := step 263 395 1 (by decide) at395
private theorem at175 : reaches 175 := step 175 263 1 (by decide) at263
private theorem at233 : reaches 233 := step 233 175 2 (by decide) at175
private theorem at155 : reaches 155 := step 155 233 1 (by decide) at233
private theorem at103 : reaches 103 := step 103 155 1 (by decide) at155
private theorem at137 : reaches 137 := step 137 103 2 (by decide) at103
private theorem at91 : reaches 91 := step 91 137 1 (by decide) at137
private theorem at121 : reaches 121 := step 121 91 2 (by decide) at91
private theorem at161 : reaches 161 := step 161 121 2 (by decide) at121
private theorem at107 : reaches 107 := step 107 161 1 (by decide) at161
private theorem at71 : reaches 71 := step 71 107 1 (by decide) at107
private theorem at47 : reaches 47 := step 47 71 1 (by decide) at71
private theorem at31 : reaches 31 := step 31 47 1 (by decide) at47
private theorem at29 : reaches 29 := step 29 11 3 (by decide) at11
private theorem at19 : reaches 19 := step 19 29 1 (by decide) at29
private theorem at101 : reaches 101 := step 101 19 4 (by decide) at19
private theorem at67 : reaches 67 := step 67 101 1 (by decide) at101
private theorem at89 : reaches 89 := step 89 67 2 (by decide) at67
private theorem at59 : reaches 59 := step 59 89 1 (by decide) at89
private theorem at39 : reaches 39 := step 39 59 1 (by decide) at59
private theorem at125 : reaches 125 := step 125 47 3 (by decide) at47
private theorem at83 : reaches 83 := step 83 125 1 (by decide) at125
private theorem at55 : reaches 55 := step 55 83 1 (by decide) at83
private theorem at485 : reaches 485 := step 485 91 4 (by decide) at91
private theorem at323 : reaches 323 := step 323 485 1 (by decide) at485
private theorem at215 : reaches 215 := step 215 323 1 (by decide) at323
private theorem at143 : reaches 143 := step 143 215 1 (by decide) at215
private theorem at95 : reaches 95 := step 95 143 1 (by decide) at143
private theorem at63 : reaches 63 := step 63 95 1 (by decide) at95
private theorem at269 : reaches 269 := step 269 101 3 (by decide) at101
private theorem at179 : reaches 179 := step 179 269 1 (by decide) at269
private theorem at119 : reaches 119 := step 119 179 1 (by decide) at179
private theorem at79 : reaches 79 := step 79 119 1 (by decide) at119
private theorem at37 : reaches 37 := step 37 7 4 (by decide) at7
private theorem at197 : reaches 197 := step 197 37 4 (by decide) at37
private theorem at131 : reaches 131 := step 131 197 1 (by decide) at197
private theorem at87 : reaches 87 := step 87 131 1 (by decide) at131
private theorem at111 : reaches 111 := step 111 167 1 (by decide) at167
private theorem at77 : reaches 77 := step 77 29 3 (by decide) at29
private theorem at205 : reaches 205 := step 205 77 3 (by decide) at77
private theorem at1093 : reaches 1093 := step 1093 205 4 (by decide) at205
private theorem at1457 : reaches 1457 := step 1457 1093 2 (by decide) at1093
private theorem at971 : reaches 971 := step 971 1457 1 (by decide) at1457
private theorem at647 : reaches 647 := step 647 971 1 (by decide) at971
private theorem at431 : reaches 431 := step 431 647 1 (by decide) at647
private theorem at287 : reaches 287 := step 287 431 1 (by decide) at431
private theorem at191 : reaches 191 := step 191 287 1 (by decide) at287
private theorem at127 : reaches 127 := step 127 191 1 (by decide) at191
private theorem at49 : reaches 49 := step 49 37 2 (by decide) at37
private theorem at65 : reaches 65 := step 65 49 2 (by decide) at49
private theorem at43 : reaches 43 := step 43 65 1 (by decide) at65
private theorem at229 : reaches 229 := step 229 43 4 (by decide) at43
private theorem at305 : reaches 305 := step 305 229 2 (by decide) at229
private theorem at203 : reaches 203 := step 203 305 1 (by decide) at305
private theorem at135 : reaches 135 := step 135 203 1 (by decide) at203
private theorem at341 : reaches 341 := step 341 1 10 (by decide) at1
private theorem at227 : reaches 227 := step 227 341 1 (by decide) at341
private theorem at151 : reaches 151 := step 151 227 1 (by decide) at227
private theorem at607 : reaches 607 := step 607 911 1 (by decide) at911
private theorem at809 : reaches 809 := step 809 607 2 (by decide) at607
private theorem at539 : reaches 539 := step 539 809 1 (by decide) at809
private theorem at359 : reaches 359 := step 359 539 1 (by decide) at539
private theorem at239 : reaches 239 := step 239 359 1 (by decide) at359
private theorem at159 : reaches 159 := step 159 239 1 (by decide) at239
private theorem at413 : reaches 413 := step 413 155 3 (by decide) at155
private theorem at275 : reaches 275 := step 275 413 1 (by decide) at413
private theorem at183 : reaches 183 := step 183 275 1 (by decide) at275
private theorem at253 : reaches 253 := step 253 95 3 (by decide) at95
private theorem at337 : reaches 337 := step 337 253 2 (by decide) at253
private theorem at449 : reaches 449 := step 449 337 2 (by decide) at337
private theorem at299 : reaches 299 := step 299 449 1 (by decide) at449
private theorem at199 : reaches 199 := step 199 299 1 (by decide) at299
private theorem at701 : reaches 701 := step 701 263 3 (by decide) at263
private theorem at467 : reaches 467 := step 467 701 1 (by decide) at701
private theorem at311 : reaches 311 := step 311 467 1 (by decide) at467
private theorem at207 : reaches 207 := step 207 311 1 (by decide) at311
private theorem at1133 : reaches 1133 := step 1133 425 3 (by decide) at425
private theorem at755 : reaches 755 := step 755 1133 1 (by decide) at1133
private theorem at503 : reaches 503 := step 503 755 1 (by decide) at755
private theorem at335 : reaches 335 := step 335 503 1 (by decide) at503
private theorem at223 : reaches 223 := step 223 335 1 (by decide) at335
private theorem at661 : reaches 661 := step 661 31 6 (by decide) at31
private theorem at881 : reaches 881 := step 881 661 2 (by decide) at661
private theorem at587 : reaches 587 := step 587 881 1 (by decide) at881
private theorem at391 : reaches 391 := step 391 587 1 (by decide) at587
private theorem at521 : reaches 521 := step 521 391 2 (by decide) at391
private theorem at347 : reaches 347 := step 347 521 1 (by decide) at521
private theorem at231 : reaches 231 := step 231 347 1 (by decide) at347
private theorem at157 : reaches 157 := step 157 59 3 (by decide) at59
private theorem at209 : reaches 209 := step 209 157 2 (by decide) at157
private theorem at557 : reaches 557 := step 557 209 3 (by decide) at209
private theorem at371 : reaches 371 := step 371 557 1 (by decide) at557
private theorem at247 : reaches 247 := step 247 371 1 (by decide) at371
private theorem at4373 : reaches 4373 := step 4373 205 6 (by decide) at205
private theorem at2915 : reaches 2915 := step 2915 4373 1 (by decide) at4373
private theorem at1943 : reaches 1943 := step 1943 2915 1 (by decide) at2915
private theorem at1295 : reaches 1295 := step 1295 1943 1 (by decide) at1943
private theorem at863 : reaches 863 := step 863 1295 1 (by decide) at1295
private theorem at575 : reaches 575 := step 575 863 1 (by decide) at863
private theorem at383 : reaches 383 := step 383 575 1 (by decide) at575
private theorem at255 : reaches 255 := step 255 383 1 (by decide) at383
private theorem at917 : reaches 917 := step 917 43 6 (by decide) at43
private theorem at611 : reaches 611 := step 611 917 1 (by decide) at917
private theorem at407 : reaches 407 := step 407 611 1 (by decide) at611
private theorem at271 : reaches 271 := step 271 407 1 (by decide) at407
private theorem at629 : reaches 629 := step 629 59 5 (by decide) at59
private theorem at419 : reaches 419 := step 419 629 1 (by decide) at629
private theorem at279 : reaches 279 := step 279 419 1 (by decide) at419
private theorem at317 : reaches 317 := step 317 119 3 (by decide) at119
private theorem at211 : reaches 211 := step 211 317 1 (by decide) at317
private theorem at281 : reaches 281 := step 281 211 2 (by decide) at211
private theorem at749 : reaches 749 := step 749 281 3 (by decide) at281
private theorem at499 : reaches 499 := step 499 749 1 (by decide) at749
private theorem at665 : reaches 665 := step 665 499 2 (by decide) at499
private theorem at443 : reaches 443 := step 443 665 1 (by decide) at665
private theorem at295 : reaches 295 := step 295 443 1 (by decide) at443
private theorem at769 : reaches 769 := step 769 577 2 (by decide) at577
private theorem at1025 : reaches 1025 := step 1025 769 2 (by decide) at769
private theorem at683 : reaches 683 := step 683 1025 1 (by decide) at1025
private theorem at455 : reaches 455 := step 455 683 1 (by decide) at683
private theorem at303 : reaches 303 := step 303 455 1 (by decide) at455
private theorem at1333 : reaches 1333 := step 1333 125 5 (by decide) at125
private theorem at1777 : reaches 1777 := step 1777 1333 2 (by decide) at1333
private theorem at2369 : reaches 2369 := step 2369 1777 2 (by decide) at1777
private theorem at1579 : reaches 1579 := step 1579 2369 1 (by decide) at2369
private theorem at2105 : reaches 2105 := step 2105 1579 2 (by decide) at1579
private theorem at1403 : reaches 1403 := step 1403 2105 1 (by decide) at2105
private theorem at935 : reaches 935 := step 935 1403 1 (by decide) at1403
private theorem at623 : reaches 623 := step 623 935 1 (by decide) at935
private theorem at415 : reaches 415 := step 415 623 1 (by decide) at623
private theorem at553 : reaches 553 := step 553 415 2 (by decide) at415
private theorem at737 : reaches 737 := step 737 553 2 (by decide) at553
private theorem at491 : reaches 491 := step 491 737 1 (by decide) at737
private theorem at327 : reaches 327 := step 327 491 1 (by decide) at491
private theorem at41 : reaches 41 := step 41 31 2 (by decide) at31
private theorem at109 : reaches 109 := step 109 41 3 (by decide) at41
private theorem at145 : reaches 145 := step 145 109 2 (by decide) at109
private theorem at773 : reaches 773 := step 773 145 4 (by decide) at145
private theorem at515 : reaches 515 := step 515 773 1 (by decide) at773
private theorem at343 : reaches 343 := step 343 515 1 (by decide) at515
private theorem at1781 : reaches 1781 := step 1781 167 5 (by decide) at167
private theorem at1187 : reaches 1187 := step 1187 1781 1 (by decide) at1781
private theorem at791 : reaches 791 := step 791 1187 1 (by decide) at1187
private theorem at527 : reaches 527 := step 527 791 1 (by decide) at791
private theorem at351 : reaches 351 := step 351 527 1 (by decide) at527
private theorem at1397 : reaches 1397 := step 1397 131 5 (by decide) at131
private theorem at931 : reaches 931 := step 931 1397 1 (by decide) at1397
private theorem at1241 : reaches 1241 := step 1241 931 2 (by decide) at931
private theorem at827 : reaches 827 := step 827 1241 1 (by decide) at1241
private theorem at551 : reaches 551 := step 551 827 1 (by decide) at827
private theorem at367 : reaches 367 := step 367 551 1 (by decide) at551
private theorem at845 : reaches 845 := step 845 317 3 (by decide) at317
private theorem at563 : reaches 563 := step 563 845 1 (by decide) at845
private theorem at375 : reaches 375 := step 375 563 1 (by decide) at563
private theorem at1349 : reaches 1349 := step 1349 253 4 (by decide) at253
private theorem at899 : reaches 899 := step 899 1349 1 (by decide) at1349
private theorem at599 : reaches 599 := step 599 899 1 (by decide) at899
private theorem at399 : reaches 399 := step 399 599 1 (by decide) at599
private theorem at805 : reaches 805 := step 805 151 4 (by decide) at151
private theorem at1073 : reaches 1073 := step 1073 805 2 (by decide) at805
private theorem at715 : reaches 715 := step 715 1073 1 (by decide) at1073
private theorem at953 : reaches 953 := step 953 715 2 (by decide) at715
private theorem at635 : reaches 635 := step 635 953 1 (by decide) at953
private theorem at423 : reaches 423 := step 423 635 1 (by decide) at635
private theorem at989 : reaches 989 := step 989 371 3 (by decide) at371
private theorem at659 : reaches 659 := step 659 989 1 (by decide) at989
private theorem at439 : reaches 439 := step 439 659 1 (by decide) at659
private theorem at173 : reaches 173 := step 173 65 3 (by decide) at65
private theorem at7381 : reaches 7381 := step 7381 173 7 (by decide) at173
private theorem at9841 : reaches 9841 := step 9841 7381 2 (by decide) at7381
private theorem at13121 : reaches 13121 := step 13121 9841 2 (by decide) at9841
private theorem at8747 : reaches 8747 := step 8747 13121 1 (by decide) at13121
private theorem at5831 : reaches 5831 := step 5831 8747 1 (by decide) at8747
private theorem at3887 : reaches 3887 := step 3887 5831 1 (by decide) at5831
private theorem at2591 : reaches 2591 := step 2591 3887 1 (by decide) at3887
private theorem at1727 : reaches 1727 := step 1727 2591 1 (by decide) at2591
private theorem at1151 : reaches 1151 := step 1151 1727 1 (by decide) at1727
private theorem at767 : reaches 767 := step 767 1151 1 (by decide) at1151
private theorem at2045 : reaches 2045 := step 2045 767 3 (by decide) at767
private theorem at5453 : reaches 5453 := step 5453 2045 3 (by decide) at2045
private theorem at3635 : reaches 3635 := step 3635 5453 1 (by decide) at5453
private theorem at2423 : reaches 2423 := step 2423 3635 1 (by decide) at3635
private theorem at1615 : reaches 1615 := step 1615 2423 1 (by decide) at2423
private theorem at2153 : reaches 2153 := step 2153 1615 2 (by decide) at1615
private theorem at5741 : reaches 5741 := step 5741 2153 3 (by decide) at2153
private theorem at3827 : reaches 3827 := step 3827 5741 1 (by decide) at5741
private theorem at2551 : reaches 2551 := step 2551 3827 1 (by decide) at3827
private theorem at3401 : reaches 3401 := step 3401 2551 2 (by decide) at2551
private theorem at2267 : reaches 2267 := step 2267 3401 1 (by decide) at3401
private theorem at1511 : reaches 1511 := step 1511 2267 1 (by decide) at2267
private theorem at1007 : reaches 1007 := step 1007 1511 1 (by decide) at1511
private theorem at671 : reaches 671 := step 671 1007 1 (by decide) at1007
private theorem at447 : reaches 447 := step 447 671 1 (by decide) at671
private theorem at1565 : reaches 1565 := step 1565 587 3 (by decide) at587
private theorem at1043 : reaches 1043 := step 1043 1565 1 (by decide) at1565
private theorem at695 : reaches 695 := step 695 1043 1 (by decide) at1043
private theorem at463 : reaches 463 := step 463 695 1 (by decide) at695
private theorem at1061 : reaches 1061 := step 1061 199 4 (by decide) at199
private theorem at707 : reaches 707 := step 707 1061 1 (by decide) at1061
private theorem at471 : reaches 471 := step 471 707 1 (by decide) at707
private theorem at1853 : reaches 1853 := step 1853 695 3 (by decide) at695
private theorem at1235 : reaches 1235 := step 1235 1853 1 (by decide) at1853
private theorem at823 : reaches 823 := step 823 1235 1 (by decide) at1235
private theorem at1097 : reaches 1097 := step 1097 823 2 (by decide) at823
private theorem at731 : reaches 731 := step 731 1097 1 (by decide) at1097
private theorem at487 : reaches 487 := step 487 731 1 (by decide) at731
private theorem at637 : reaches 637 := step 637 239 3 (by decide) at239
private theorem at3397 : reaches 3397 := step 3397 637 4 (by decide) at637
private theorem at4529 : reaches 4529 := step 4529 3397 2 (by decide) at3397
private theorem at3019 : reaches 3019 := step 3019 4529 1 (by decide) at4529
private theorem at4025 : reaches 4025 := step 4025 3019 2 (by decide) at3019
private theorem at2683 : reaches 2683 := step 2683 4025 1 (by decide) at4025
private theorem at3577 : reaches 3577 := step 3577 2683 2 (by decide) at2683
private theorem at4769 : reaches 4769 := step 4769 3577 2 (by decide) at3577
private theorem at3179 : reaches 3179 := step 3179 4769 1 (by decide) at4769
private theorem at2119 : reaches 2119 := step 2119 3179 1 (by decide) at3179
private theorem at2825 : reaches 2825 := step 2825 2119 2 (by decide) at2119
private theorem at1883 : reaches 1883 := step 1883 2825 1 (by decide) at2825
private theorem at1255 : reaches 1255 := step 1255 1883 1 (by decide) at1883
private theorem at1673 : reaches 1673 := step 1673 1255 2 (by decide) at1255
private theorem at1115 : reaches 1115 := step 1115 1673 1 (by decide) at1673
private theorem at743 : reaches 743 := step 743 1115 1 (by decide) at1115
private theorem at495 : reaches 495 := step 495 743 1 (by decide) at743
private theorem at511 : reaches 511 := step 511 767 1 (by decide) at767
private theorem at329 : reaches 329 := step 329 247 2 (by decide) at247
private theorem at877 : reaches 877 := step 877 329 3 (by decide) at329
private theorem at1169 : reaches 1169 := step 1169 877 2 (by decide) at877
private theorem at779 : reaches 779 := step 779 1169 1 (by decide) at1169
private theorem at519 : reaches 519 := step 519 779 1 (by decide) at779
private theorem at85 : reaches 85 := step 85 1 8 (by decide) at1
private theorem at113 : reaches 113 := step 113 85 2 (by decide) at85
private theorem at1205 : reaches 1205 := step 1205 113 5 (by decide) at113
private theorem at803 : reaches 803 := step 803 1205 1 (by decide) at1205
private theorem at535 : reaches 535 := step 535 803 1 (by decide) at803
private theorem at581 : reaches 581 := step 581 109 4 (by decide) at109
private theorem at1549 : reaches 1549 := step 1549 581 3 (by decide) at581
private theorem at2065 : reaches 2065 := step 2065 1549 2 (by decide) at1549
private theorem at2753 : reaches 2753 := step 2753 2065 2 (by decide) at2065
private theorem at1835 : reaches 1835 := step 1835 2753 1 (by decide) at2753
private theorem at1223 : reaches 1223 := step 1223 1835 1 (by decide) at1835
private theorem at815 : reaches 815 := step 815 1223 1 (by decide) at1223
private theorem at543 : reaches 543 := step 543 815 1 (by decide) at815
private theorem at361 : reaches 361 := step 361 271 2 (by decide) at271
private theorem at481 : reaches 481 := step 481 361 2 (by decide) at361
private theorem at641 : reaches 641 := step 641 481 2 (by decide) at481
private theorem at427 : reaches 427 := step 427 641 1 (by decide) at641
private theorem at569 : reaches 569 := step 569 427 2 (by decide) at427
private theorem at379 : reaches 379 := step 379 569 1 (by decide) at569
private theorem at505 : reaches 505 := step 505 379 2 (by decide) at379
private theorem at2693 : reaches 2693 := step 2693 505 4 (by decide) at505
private theorem at1795 : reaches 1795 := step 1795 2693 1 (by decide) at2693
private theorem at2393 : reaches 2393 := step 2393 1795 2 (by decide) at1795
private theorem at1595 : reaches 1595 := step 1595 2393 1 (by decide) at2393
private theorem at1063 : reaches 1063 := step 1063 1595 1 (by decide) at1595
private theorem at1417 : reaches 1417 := step 1417 1063 2 (by decide) at1063
private theorem at1889 : reaches 1889 := step 1889 1417 2 (by decide) at1417
private theorem at1259 : reaches 1259 := step 1259 1889 1 (by decide) at1889
private theorem at839 : reaches 839 := step 839 1259 1 (by decide) at1259
private theorem at559 : reaches 559 := step 559 839 1 (by decide) at839
private theorem at1277 : reaches 1277 := step 1277 479 3 (by decide) at479
private theorem at851 : reaches 851 := step 851 1277 1 (by decide) at1277
private theorem at567 : reaches 567 := step 567 851 1 (by decide) at851
private theorem at1109 : reaches 1109 := step 1109 13 8 (by decide) at13
private theorem at739 : reaches 739 := step 739 1109 1 (by decide) at1109
private theorem at985 : reaches 985 := step 985 739 2 (by decide) at739
private theorem at1313 : reaches 1313 := step 1313 985 2 (by decide) at985
private theorem at875 : reaches 875 := step 875 1313 1 (by decide) at1313
private theorem at583 : reaches 583 := step 583 875 1 (by decide) at875
private theorem at1997 : reaches 1997 := step 1997 749 3 (by decide) at749
private theorem at1331 : reaches 1331 := step 1331 1997 1 (by decide) at1997
private theorem at887 : reaches 887 := step 887 1331 1 (by decide) at1331
private theorem at591 : reaches 591 := step 591 887 1 (by decide) at887

set_option maxHeartbeats 1000000 in
private theorem cover (i : ℕ) (h : i ≤ 74) : reaches (8*i+7) := by
  interval_cases i
  · exact at7
  · exact at15
  · exact at23
  · exact at31
  · exact at39
  · exact at47
  · exact at55
  · exact at63
  · exact at71
  · exact at79
  · exact at87
  · exact at95
  · exact at103
  · exact at111
  · exact at119
  · exact at127
  · exact at135
  · exact at143
  · exact at151
  · exact at159
  · exact at167
  · exact at175
  · exact at183
  · exact at191
  · exact at199
  · exact at207
  · exact at215
  · exact at223
  · exact at231
  · exact at239
  · exact at247
  · exact at255
  · exact at263
  · exact at271
  · exact at279
  · exact at287
  · exact at295
  · exact at303
  · exact at311
  · exact at319
  · exact at327
  · exact at335
  · exact at343
  · exact at351
  · exact at359
  · exact at367
  · exact at375
  · exact at383
  · exact at391
  · exact at399
  · exact at407
  · exact at415
  · exact at423
  · exact at431
  · exact at439
  · exact at447
  · exact at455
  · exact at463
  · exact at471
  · exact at479
  · exact at487
  · exact at495
  · exact at503
  · exact at511
  · exact at519
  · exact at527
  · exact at535
  · exact at543
  · exact at551
  · exact at559
  · exact at567
  · exact at575
  · exact at583
  · exact at591
  · exact at599

theorem OMA.solution : OMA.R_oeis_a160266_R1_H2_R1.H1 := by
  intro n lo hi hr
  change reaches (2*n+1)
  rw [show 2*n+1 = 8*(n/4)+7 by omega]
  exact cover _ (by omega)
