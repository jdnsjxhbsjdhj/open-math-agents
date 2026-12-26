import OMAReductions.R_oeis_a365020_R1_H1_R1_H2_R1
import Mathlib

open OMA.S_oeis_a365020

private theorem mkTerm (k a b c d e f g : ℕ)
    (hp : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧ 0 < g)
    (he : k^5 = a^5+b^5+c^5+d^5+e^5+f^5+g^5) : IsTerm k := by
  refine ⟨![a,b,c,d,e,f,g], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp_all
  · simpa [Fin.sum_univ_succ, add_assoc] using he

private theorem block251 (k : ℕ) (hl : 251 ≤ k) (hu : k ≤ 265) : IsTerm k := by
  interval_cases k
  · exact mkTerm 251 250 1 19 112 20 48 71 (by decide) (by decide)
  · exact mkTerm 252 24 42 72 96 150 168 240 (by decide) (by decide)
  · exact mkTerm 253 11 77 88 154 165 198 220 (by decide) (by decide)
  · exact mkTerm 254 6 12 14 18 62 218 224 (by decide) (by decide)
  · exact mkTerm 255 55 100 120 150 155 205 220 (by decide) (by decide)
  · exact mkTerm 256 8 48 112 112 148 192 236 (by decide) (by decide)
  · exact mkTerm 257 255 27 36 132 38 55 74 (by decide) (by decide)
  · exact mkTerm 258 72 72 78 45 93 195 243 (by decide) (by decide)
  · exact mkTerm 259 57 74 75 28 102 148 255 (by decide) (by decide)
  · exact mkTerm 260 30 50 50 110 190 210 220 (by decide) (by decide)
  · exact mkTerm 261 66 66 69 60 129 156 255 (by decide) (by decide)
  · exact mkTerm 262 4 78 138 160 174 204 224 (by decide) (by decide)
  · exact mkTerm 263 262 17 43 113 50 53 85 (by decide) (by decide)
  · exact mkTerm 264 18 93 99 15 150 177 252 (by decide) (by decide)
  · exact mkTerm 265 30 105 120 170 170 180 240 (by decide) (by decide)

private theorem block266 (k : ℕ) (hl : 266 ≤ k) (hu : k ≤ 280) : IsTerm k := by
  interval_cases k
  · exact mkTerm 266 7 35 35 56 126 168 259 (by decide) (by decide)
  · exact mkTerm 267 12 75 111 129 138 177 255 (by decide) (by decide)
  · exact mkTerm 268 36 40 52 56 116 192 256 (by decide) (by decide)
  · exact mkTerm 269 265 7 20 157 23 73 84 (by decide) (by decide)
  · exact mkTerm 270 45 63 72 72 90 225 243 (by decide) (by decide)
  · exact mkTerm 271 265 15 45 171 46 54 95 (by decide) (by decide)
  · exact mkTerm 272 8 32 40 96 104 232 240 (by decide) (by decide)
  · exact mkTerm 273 9 21 90 3 93 147 270 (by decide) (by decide)
  · exact mkTerm 274 2 90 120 124 146 194 258 (by decide) (by decide)
  · exact mkTerm 275 15 45 65 110 185 205 250 (by decide) (by decide)
  · exact mkTerm 276 12 84 96 168 180 216 240 (by decide) (by decide)
  · exact mkTerm 277 276 7 7 113 24 49 101 (by decide) (by decide)
  · exact mkTerm 278 4 10 36 56 118 214 260 (by decide) (by decide)
  · exact mkTerm 279 30 42 87 24 168 210 258 (by decide) (by decide)
  · exact mkTerm 280 48 64 96 152 184 200 256 (by decide) (by decide)

private theorem block281 (k : ℕ) (hl : 281 ≤ k) (hu : k ≤ 295) : IsTerm k := by
  interval_cases k
  · exact mkTerm 281 274 10 56 171 69 105 136 (by decide) (by decide)
  · exact mkTerm 282 51 72 132 45 138 210 264 (by decide) (by decide)
  · exact mkTerm 283 278 20 76 166 79 95 109 (by decide) (by decide)
  · exact mkTerm 284 80 92 124 128 140 164 276 (by decide) (by decide)
  · exact mkTerm 285 20 105 120 135 190 205 260 (by decide) (by decide)
  · exact mkTerm 286 33 55 55 121 209 231 242 (by decide) (by decide)
  · exact mkTerm 287 63 77 77 119 126 175 280 (by decide) (by decide)
  · exact mkTerm 288 36 68 84 92 108 248 252 (by decide) (by decide)
  · exact mkTerm 289 54 69 96 109 111 166 284 (by decide) (by decide)
  · exact mkTerm 290 30 70 90 100 125 195 280 (by decide) (by decide)
  · exact mkTerm 291 12 36 57 135 195 228 258 (by decide) (by decide)
  · exact mkTerm 292 32 48 120 124 200 236 252 (by decide) (by decide)
  · exact mkTerm 293 284 6 150 156 28 69 170 (by decide) (by decide)
  · exact mkTerm 294 28 49 84 112 175 196 280 (by decide) (by decide)
  · exact mkTerm 295 10 120 135 140 170 190 280 (by decide) (by decide)

private theorem block296 (k : ℕ) (hl : 296 ≤ k) (hu : k ≤ 310) : IsTerm k := by
  interval_cases k
  · exact mkTerm 296 52 68 96 100 100 192 288 (by decide) (by decide)
  · exact mkTerm 297 102 105 132 60 150 180 288 (by decide) (by decide)
  · exact mkTerm 298 294 38 116 148 52 124 126 (by decide) (by decide)
  · exact mkTerm 299 13 91 104 182 195 234 260 (by decide) (by decide)
  · exact mkTerm 300 50 70 80 80 100 250 270 (by decide) (by decide)
  · exact mkTerm 301 17 18 23 102 102 196 293 (by decide) (by decide)
  · exact mkTerm 302 298 54 74 152 82 96 146 (by decide) (by decide)
  · exact mkTerm 303 9 48 117 138 216 225 270 (by decide) (by decide)
  · exact mkTerm 304 8 40 40 64 144 192 296 (by decide) (by decide)
  · exact mkTerm 305 5 30 45 95 225 250 255 (by decide) (by decide)
  · exact mkTerm 306 9 36 45 108 117 261 270 (by decide) (by decide)
  · exact mkTerm 307 300 52 139 158 82 145 151 (by decide) (by decide)
  · exact mkTerm 308 18 56 110 12 120 168 304 (by decide) (by decide)
  · exact mkTerm 309 39 42 45 180 225 228 270 (by decide) (by decide)
  · exact mkTerm 310 50 95 160 180 225 240 260 (by decide) (by decide)

private theorem block311 (k : ℕ) (hl : 311 ≤ k) (hu : k ≤ 325) : IsTerm k := by
  interval_cases k
  · exact mkTerm 311 307 21 38 177 53 76 89 (by decide) (by decide)
  · exact mkTerm 312 36 60 60 132 228 252 264 (by decide) (by decide)
  · exact mkTerm 313 310 23 24 157 70 76 133 (by decide) (by decide)
  · exact mkTerm 314 306 114 144 160 140 140 150 (by decide) (by decide)
  · exact mkTerm 315 54 72 108 171 207 225 288 (by decide) (by decide)
  · exact mkTerm 316 48 68 124 124 160 208 304 (by decide) (by decide)
  · exact mkTerm 317 310 24 38 202 42 60 61 (by decide) (by decide)
  · exact mkTerm 318 36 126 144 204 204 216 288 (by decide) (by decide)
  · exact mkTerm 319 29 44 83 102 111 210 310 (by decide) (by decide)
  · exact mkTerm 320 8 80 80 112 232 248 280 (by decide) (by decide)
  · exact mkTerm 321 3 15 54 84 138 159 318 (by decide) (by decide)
  · exact mkTerm 322 14 98 112 196 210 252 280 (by decide) (by decide)
  · exact mkTerm 323 55 83 89 1 106 180 319 (by decide) (by decide)
  · exact mkTerm 324 12 84 90 126 180 258 294 (by decide) (by decide)
  · exact mkTerm 325 29 75 90 16 116 189 320 (by decide) (by decide)

private theorem block326 (k : ℕ) (hl : 326 ≤ k) (hu : k ≤ 340) : IsTerm k := by
  interval_cases k
  · exact mkTerm 326 324 24 86 140 50 116 126 (by decide) (by decide)
  · exact mkTerm 327 12 90 183 192 222 243 285 (by decide) (by decide)
  · exact mkTerm 328 72 88 88 136 144 200 320 (by decide) (by decide)
  · exact mkTerm 329 6 42 81 116 122 145 327 (by decide) (by decide)
  · exact mkTerm 330 55 77 88 88 110 275 297 (by decide) (by decide)
  · exact mkTerm 331 329 21 60 152 68 86 125 (by decide) (by decide)
  · exact mkTerm 332 8 96 112 204 212 240 300 (by decide) (by decide)
  · exact mkTerm 333 81 105 123 27 159 243 315 (by decide) (by decide)
  · exact mkTerm 334 332 12 96 142 56 100 136 (by decide) (by decide)
  · exact mkTerm 335 45 50 65 70 145 240 320 (by decide) (by decide)
  · exact mkTerm 336 32 56 96 128 200 224 320 (by decide) (by decide)
  · exact mkTerm 337 335 11 27 160 50 99 105 (by decide) (by decide)
  · exact mkTerm 338 39 65 65 143 247 273 286 (by decide) (by decide)
  · exact mkTerm 339 3 24 177 180 204 255 306 (by decide) (by decide)
  · exact mkTerm 340 10 40 50 120 130 290 300 (by decide) (by decide)

private theorem block341 (k : ℕ) (hl : 341 ≤ k) (hu : k ≤ 355) : IsTerm k := by
  interval_cases k
  · exact mkTerm 341 12 21 26 10 88 144 340 (by decide) (by decide)
  · exact mkTerm 342 9 45 45 72 162 216 333 (by decide) (by decide)
  · exact mkTerm 343 98 119 161 224 238 266 287 (by decide) (by decide)
  · exact mkTerm 344 96 96 104 60 124 260 324 (by decide) (by decide)
  · exact mkTerm 345 15 105 120 210 225 270 300 (by decide) (by decide)
  · exact mkTerm 346 326 100 100 250 106 114 190 (by decide) (by decide)
  · exact mkTerm 347 344 32 33 162 113 121 142 (by decide) (by decide)
  · exact mkTerm 348 36 84 108 120 150 234 336 (by decide) (by decide)
  · exact mkTerm 349 347 4 55 155 77 83 138 (by decide) (by decide)
  · exact mkTerm 350 60 80 120 190 230 250 320 (by decide) (by decide)
  · exact mkTerm 351 6 27 117 3 123 177 348 (by decide) (by decide)
  · exact mkTerm 352 24 124 132 20 200 236 336 (by decide) (by decide)
  · exact mkTerm 353 345 2 35 213 89 148 151 (by decide) (by decide)
  · exact mkTerm 354 12 144 162 168 204 228 336 (by decide) (by decide)
  · exact mkTerm 355 100 115 155 160 175 205 345 (by decide) (by decide)

private theorem block356 (k : ℕ) (hl : 356 ≤ k) (hu : k ≤ 370) : IsTerm k := by
  interval_cases k
  · exact mkTerm 356 16 100 148 172 184 236 340 (by decide) (by decide)
  · exact mkTerm 357 77 140 168 210 217 287 308 (by decide) (by decide)
  · exact mkTerm 358 344 46 70 250 118 120 130 (by decide) (by decide)
  · exact mkTerm 359 358 7 69 149 69 76 81 (by decide) (by decide)
  · exact mkTerm 360 60 84 96 96 120 300 324 (by decide) (by decide)
  · exact mkTerm 361 17 42 92 17 114 170 359 (by decide) (by decide)
  · exact mkTerm 362 340 2 176 234 62 88 240 (by decide) (by decide)
  · exact mkTerm 363 57 96 198 54 273 273 312 (by decide) (by decide)
  · exact mkTerm 364 42 70 70 154 266 294 308 (by decide) (by decide)
  · exact mkTerm 365 40 60 150 155 250 295 315 (by decide) (by decide)
  · exact mkTerm 366 6 36 54 114 270 300 306 (by decide) (by decide)
  · exact mkTerm 367 364 7 48 181 67 95 145 (by decide) (by decide)
  · exact mkTerm 368 16 112 128 224 240 288 320 (by decide) (by decide)
  · exact mkTerm 369 81 99 99 153 162 225 360 (by decide) (by decide)
  · exact mkTerm 370 65 85 120 125 125 240 360 (by decide) (by decide)

private theorem block371 (k : ℕ) (hl : 371 ≤ k) (hu : k ≤ 385) : IsTerm k := by
  interval_cases k
  · exact mkTerm 371 42 147 168 238 238 252 336 (by decide) (by decide)
  · exact mkTerm 372 60 114 192 216 270 288 312 (by decide) (by decide)
  · exact mkTerm 373 368 21 32 189 100 160 163 (by decide) (by decide)
  · exact mkTerm 374 11 44 55 132 143 319 330 (by decide) (by decide)
  · exact mkTerm 375 25 80 95 180 285 295 315 (by decide) (by decide)
  · exact mkTerm 376 68 96 176 60 184 280 352 (by decide) (by decide)
  · exact mkTerm 377 25 78 90 134 172 196 372 (by decide) (by decide)
  · exact mkTerm 378 36 63 108 144 225 252 360 (by decide) (by decide)
  · exact mkTerm 379 378 25 25 153 52 94 102 (by decide) (by decide)
  · exact mkTerm 380 10 50 50 80 180 240 370 (by decide) (by decide)
  · exact mkTerm 381 9 18 21 27 93 327 336 (by decide) (by decide)
  · exact mkTerm 382 368 6 206 216 70 138 218 (by decide) (by decide)
  · exact mkTerm 383 381 20 22 183 34 75 88 (by decide) (by decide)
  · exact mkTerm 384 12 72 168 168 222 288 354 (by decide) (by decide)
  · exact mkTerm 385 66 88 132 209 253 275 352 (by decide) (by decide)

private theorem block386 (k : ℕ) (hl : 386 ≤ k) (hu : k ≤ 400) : IsTerm k := by
  interval_cases k
  · exact mkTerm 386 368 62 84 258 146 146 222 (by decide) (by decide)
  · exact mkTerm 387 27 120 138 18 177 252 375 (by decide) (by decide)
  · exact mkTerm 388 16 48 76 180 260 304 344 (by decide) (by decide)
  · exact mkTerm 389 384 3 45 195 129 146 177 (by decide) (by decide)
  · exact mkTerm 390 45 75 75 165 285 315 330 (by decide) (by decide)
  · exact mkTerm 391 17 119 136 238 255 306 340 (by decide) (by decide)
  · exact mkTerm 392 112 136 184 256 272 304 328 (by decide) (by decide)
  · exact mkTerm 393 6 117 207 240 261 306 336 (by decide) (by decide)
  · exact mkTerm 394 392 14 30 188 50 70 70 (by decide) (by decide)
  · exact mkTerm 395 60 85 155 155 200 260 380 (by decide) (by decide)
  · exact mkTerm 396 136 140 176 80 200 240 384 (by decide) (by decide)
  · exact mkTerm 397 393 37 57 201 60 109 170 (by decide) (by decide)
  · exact mkTerm 398 392 8 8 206 34 158 192 (by decide) (by decide)
  · exact mkTerm 399 28 147 168 189 266 287 364 (by decide) (by decide)
  · exact mkTerm 400 10 100 100 140 290 310 350 (by decide) (by decide)

private theorem block401 (k : ℕ) (hl : 401 ≤ k) (hu : k ≤ 415) : IsTerm k := by
  interval_cases k
  · exact mkTerm 401 397 36 40 215 43 75 135 (by decide) (by decide)
  · exact mkTerm 402 54 60 78 84 174 288 384 (by decide) (by decide)
  · exact mkTerm 403 10 80 83 104 106 158 402 (by decide) (by decide)
  · exact mkTerm 404 12 64 156 184 288 300 360 (by decide) (by decide)
  · exact mkTerm 405 30 70 115 30 235 295 380 (by decide) (by decide)
  · exact mkTerm 406 42 98 126 140 175 273 392 (by decide) (by decide)
  · exact mkTerm 407 1 60 66 138 163 206 403 (by decide) (by decide)
  · exact mkTerm 408 12 48 60 144 156 348 360 (by decide) (by decide)
  · exact mkTerm 409 404 40 153 192 122 150 188 (by decide) (by decide)
  · exact mkTerm 410 90 110 110 170 180 250 400 (by decide) (by decide)
  · exact mkTerm 411 3 135 180 186 219 291 387 (by decide) (by decide)
  · exact mkTerm 412 52 56 60 240 300 304 360 (by decide) (by decide)
  · exact mkTerm 413 14 168 189 196 238 266 392 (by decide) (by decide)
  · exact mkTerm 414 18 126 144 252 270 324 360 (by decide) (by decide)
  · exact mkTerm 415 10 120 140 255 265 300 375 (by decide) (by decide)

private theorem block416 (k : ℕ) (hl : 416 ≤ k) (hu : k ≤ 430) : IsTerm k := by
  interval_cases k
  · exact mkTerm 416 48 80 80 176 304 336 352 (by decide) (by decide)
  · exact mkTerm 417 6 15 54 84 177 321 390 (by decide) (by decide)
  · exact mkTerm 418 11 55 55 88 198 264 407 (by decide) (by decide)
  · exact mkTerm 419 418 2 20 168 32 99 100 (by decide) (by decide)
  · exact mkTerm 420 70 98 112 112 140 350 378 (by decide) (by decide)
  · exact mkTerm 421 420 16 23 157 112 113 120 (by decide) (by decide)
  · exact mkTerm 422 406 20 92 288 102 170 184 (by decide) (by decide)
  · exact mkTerm 423 102 135 135 93 153 195 420 (by decide) (by decide)
  · exact mkTerm 424 48 168 192 272 272 288 384 (by decide) (by decide)
  · exact mkTerm 425 65 95 200 60 230 265 410 (by decide) (by decide)
  · exact mkTerm 426 120 138 186 192 210 246 414 (by decide) (by decide)
  · exact mkTerm 427 7 42 63 133 315 350 357 (by decide) (by decide)
  · exact mkTerm 428 4 20 72 112 184 212 424 (by decide) (by decide)
  · exact mkTerm 429 99 102 201 21 219 273 414 (by decide) (by decide)
  · exact mkTerm 430 120 120 130 75 155 325 405 (by decide) (by decide)

private theorem block431 (k : ℕ) (hl : 431 ≤ k) (hu : k ≤ 445) : IsTerm k := by
  interval_cases k
  · exact mkTerm 431 430 5 6 162 75 95 138 (by decide) (by decide)
  · exact mkTerm 432 16 112 120 168 240 344 392 (by decide) (by decide)
  · exact mkTerm 433 431 15 71 181 86 112 167 (by decide) (by decide)
  · exact mkTerm 434 70 133 224 252 315 336 364 (by decide) (by decide)
  · exact mkTerm 435 110 110 115 100 215 260 425 (by decide) (by decide)
  · exact mkTerm 436 16 120 244 256 296 324 380 (by decide) (by decide)
  · exact mkTerm 437 19 133 152 266 285 342 380 (by decide) (by decide)
  · exact mkTerm 438 48 72 180 186 300 354 378 (by decide) (by decide)
  · exact mkTerm 439 429 13 22 269 106 160 190 (by decide) (by decide)
  · exact mkTerm 440 11 110 110 154 319 341 385 (by decide) (by decide)
  · exact mkTerm 441 126 153 207 288 306 342 369 (by decide) (by decide)
  · exact mkTerm 442 51 85 85 187 323 357 374 (by decide) (by decide)
  · exact mkTerm 443 437 24 26 253 38 121 144 (by decide) (by decide)
  · exact mkTerm 444 78 102 144 150 150 288 432 (by decide) (by decide)
  · exact mkTerm 445 20 125 185 215 230 295 425 (by decide) (by decide)

private theorem block446 (k : ℕ) (hl : 446 ≤ k) (hu : k ≤ 460) : IsTerm k := by
  interval_cases k
  · exact mkTerm 446 440 12 58 242 140 156 178 (by decide) (by decide)
  · exact mkTerm 447 441 57 174 222 78 186 189 (by decide) (by decide)
  · exact mkTerm 448 88 184 192 208 216 352 408 (by decide) (by decide)
  · exact mkTerm 449 447 12 12 206 81 81 120 (by decide) (by decide)
  · exact mkTerm 450 75 105 120 120 150 375 405 (by decide) (by decide)
  · exact mkTerm 451 99 121 121 187 198 275 440 (by decide) (by decide)
  · exact mkTerm 452 4 32 236 240 272 340 408 (by decide) (by decide)
  · exact mkTerm 453 447 81 111 228 123 144 219 (by decide) (by decide)
  · exact mkTerm 454 450 78 152 202 90 114 208 (by decide) (by decide)
  · exact mkTerm 455 78 104 156 247 299 325 416 (by decide) (by decide)
  · exact mkTerm 456 12 60 60 96 216 288 444 (by decide) (by decide)
  · exact mkTerm 457 454 10 57 223 76 122 145 (by decide) (by decide)
  · exact mkTerm 458 450 28 80 266 98 114 202 (by decide) (by decide)
  · exact mkTerm 459 99 180 216 270 279 369 396 (by decide) (by decide)
  · exact mkTerm 460 20 140 160 280 300 360 400 (by decide) (by decide)

private theorem block461 (k : ℕ) (hl : 461 ≤ k) (hu : k ≤ 475) : IsTerm k := by
  interval_cases k
  · exact mkTerm 461 453 6 91 269 120 142 190 (by decide) (by decide)
  · exact mkTerm 462 44 77 132 176 275 308 440 (by decide) (by decide)
  · exact mkTerm 463 461 23 75 188 90 144 172 (by decide) (by decide)
  · exact mkTerm 464 48 112 144 160 200 312 448 (by decide) (by decide)
  · exact mkTerm 465 50 70 145 40 280 350 430 (by decide) (by decide)
  · exact mkTerm 466 464 12 26 206 104 106 148 (by decide) (by decide)
  · exact mkTerm 467 464 35 92 221 115 126 164 (by decide) (by decide)
  · exact mkTerm 468 54 90 90 198 342 378 396 (by decide) (by decide)
  · exact mkTerm 469 63 70 91 98 203 336 448 (by decide) (by decide)
  · exact mkTerm 470 85 120 220 75 230 350 440 (by decide) (by decide)
  · exact mkTerm 471 459 171 216 240 210 210 225 (by decide) (by decide)
  · exact mkTerm 472 16 192 216 224 272 304 448 (by decide) (by decide)
  · exact mkTerm 473 1 5 44 142 200 243 468 (by decide) (by decide)
  · exact mkTerm 474 72 102 186 186 240 312 456 (by decide) (by decide)
  · exact mkTerm 475 185 205 210 115 325 365 420 (by decide) (by decide)

private theorem block476 (k : ℕ) (hl : 476 ≤ k) (hu : k ≤ 490) : IsTerm k := by
  interval_cases k
  · exact mkTerm 476 14 56 70 168 182 406 420 (by decide) (by decide)
  · exact mkTerm 477 54 189 216 306 306 324 432 (by decide) (by decide)
  · exact mkTerm 478 474 22 22 252 34 54 100 (by decide) (by decide)
  · exact mkTerm 479 476 94 144 201 129 138 197 (by decide) (by decide)
  · exact mkTerm 480 80 112 128 128 160 400 432 (by decide) (by decide)
  · exact mkTerm 481 8 38 56 131 162 207 479 (by decide) (by decide)
  · exact mkTerm 482 480 92 160 174 108 122 186 (by decide) (by decide)
  · exact mkTerm 483 21 147 168 294 315 378 420 (by decide) (by decide)
  · exact mkTerm 484 76 128 264 72 364 364 416 (by decide) (by decide)
  · exact mkTerm 485 20 60 95 225 325 380 430 (by decide) (by decide)
  · exact mkTerm 486 18 126 135 189 270 387 441 (by decide) (by decide)
  · exact mkTerm 487 485 27 28 217 39 126 135 (by decide) (by decide)
  · exact mkTerm 488 8 48 72 152 360 400 408 (by decide) (by decide)
  · exact mkTerm 489 486 36 129 210 75 174 189 (by decide) (by decide)
  · exact mkTerm 490 84 112 168 266 322 350 448 (by decide) (by decide)

private theorem block491 (k : ℕ) (hl : 491 ≤ k) (hu : k ≤ 505) : IsTerm k := by
  interval_cases k
  · exact mkTerm 491 481 61 138 269 149 192 251 (by decide) (by decide)
  · exact mkTerm 492 108 132 132 204 216 300 480 (by decide) (by decide)
  · exact mkTerm 493 2 13 86 119 128 256 489 (by decide) (by decide)
  · exact mkTerm 494 57 95 95 209 361 399 418 (by decide) (by decide)
  · exact mkTerm 495 27 81 117 198 333 369 450 (by decide) (by decide)
  · exact mkTerm 496 80 152 256 288 360 384 416 (by decide) (by decide)
  · exact mkTerm 497 140 161 217 224 245 287 483 (by decide) (by decide)
  · exact mkTerm 498 12 144 168 306 318 360 450 (by decide) (by decide)
  · exact mkTerm 499 497 8 163 185 14 67 195 (by decide) (by decide)
  · exact mkTerm 500 110 135 145 70 185 260 495 (by decide) (by decide)
  · exact mkTerm 501 498 18 144 213 84 150 204 (by decide) (by decide)
  · exact mkTerm 502 500 2 38 224 40 96 142 (by decide) (by decide)
  · exact mkTerm 503 497 13 38 258 73 142 232 (by decide) (by decide)
  · exact mkTerm 504 48 84 144 192 300 336 480 (by decide) (by decide)
  · exact mkTerm 505 15 80 195 230 360 375 450 (by decide) (by decide)

private theorem block506 (k : ℕ) (hl : 506 ≤ k) (hu : k ≤ 520) : IsTerm k := by
  interval_cases k
  · exact mkTerm 506 22 154 176 308 330 396 440 (by decide) (by decide)
  · exact mkTerm 507 15 75 222 15 249 345 486 (by decide) (by decide)
  · exact mkTerm 508 12 24 28 36 124 436 448 (by decide) (by decide)
  · exact mkTerm 509 507 57 82 219 108 123 163 (by decide) (by decide)
  · exact mkTerm 510 85 119 136 136 170 425 459 (by decide) (by decide)
  · exact mkTerm 511 56 84 210 217 350 413 441 (by decide) (by decide)
  · exact mkTerm 512 16 96 224 224 296 384 472 (by decide) (by decide)
  · exact mkTerm 513 36 189 216 243 342 369 468 (by decide) (by decide)
  · exact mkTerm 514 510 54 72 264 76 110 148 (by decide) (by decide)
  · exact mkTerm 515 65 70 75 300 375 380 450 (by decide) (by decide)
  · exact mkTerm 516 144 144 156 90 186 390 486 (by decide) (by decide)
  · exact mkTerm 517 39 49 56 187 267 316 503 (by decide) (by decide)
  · exact mkTerm 518 91 119 168 175 175 336 504 (by decide) (by decide)
  · exact mkTerm 519 489 150 150 375 159 171 285 (by decide) (by decide)
  · exact mkTerm 520 60 100 100 220 380 420 440 (by decide) (by decide)

private theorem block521 (k : ℕ) (hl : 521 ≤ k) (hu : k ≤ 535) : IsTerm k := by
  interval_cases k
  · exact mkTerm 521 516 114 205 221 122 200 223 (by decide) (by decide)
  · exact mkTerm 522 54 126 162 180 225 351 504 (by decide) (by decide)
  · exact mkTerm 523 521 5 160 194 8 60 205 (by decide) (by decide)
  · exact mkTerm 524 8 156 276 320 348 408 448 (by decide) (by decide)
  · exact mkTerm 525 90 120 180 285 345 375 480 (by decide) (by decide)
  · exact mkTerm 526 524 34 86 226 100 106 170 (by decide) (by decide)
  · exact mkTerm 527 32 41 47 23 52 258 524 (by decide) (by decide)
  · exact mkTerm 528 36 186 198 30 300 354 504 (by decide) (by decide)
  · exact mkTerm 529 23 161 184 322 345 414 460 (by decide) (by decide)
  · exact mkTerm 530 60 210 240 340 340 360 480 (by decide) (by decide)
  · exact mkTerm 531 18 216 243 252 306 342 504 (by decide) (by decide)
  · exact mkTerm 532 14 70 70 112 252 336 518 (by decide) (by decide)
  · exact mkTerm 533 117 143 143 221 234 325 520 (by decide) (by decide)
  · exact mkTerm 534 24 150 222 258 276 354 510 (by decide) (by decide)
  · exact mkTerm 535 5 25 90 140 230 265 530 (by decide) (by decide)

private theorem block536 (k : ℕ) (hl : 536 ≤ k) (hu : k ≤ 550) : IsTerm k := by
  interval_cases k
  · exact mkTerm 536 72 80 104 112 232 384 512 (by decide) (by decide)
  · exact mkTerm 537 516 69 105 375 177 180 195 (by decide) (by decide)
  · exact mkTerm 538 530 14 40 314 46 146 168 (by decide) (by decide)
  · exact mkTerm 539 154 187 253 352 374 418 451 (by decide) (by decide)
  · exact mkTerm 540 90 126 144 144 180 450 486 (by decide) (by decide)
  · exact mkTerm 541 540 23 87 206 90 95 130 (by decide) (by decide)
  · exact mkTerm 542 530 30 90 342 92 108 190 (by decide) (by decide)
  · exact mkTerm 543 510 3 264 351 93 132 360 (by decide) (by decide)
  · exact mkTerm 544 16 64 80 192 208 464 480 (by decide) (by decide)
  · exact mkTerm 545 20 150 305 320 370 405 475 (by decide) (by decide)
  · exact mkTerm 546 63 105 105 231 399 441 462 (by decide) (by decide)
  · exact mkTerm 547 546 9 163 167 13 67 182 (by decide) (by decide)
  · exact mkTerm 548 4 180 240 248 292 388 516 (by decide) (by decide)
  · exact mkTerm 549 9 54 81 171 405 450 459 (by decide) (by decide)
  · exact mkTerm 550 30 90 130 220 370 410 500 (by decide) (by decide)

theorem OMA.solution : OMA.R_oeis_a365020_R1_H1_R1_H2_R1.H1 := by
  intro k hl hu
  by_cases h265 : k ≤ 265
  · exact block251 k (by omega) h265
  by_cases h280 : k ≤ 280
  · exact block266 k (by omega) h280
  by_cases h295 : k ≤ 295
  · exact block281 k (by omega) h295
  by_cases h310 : k ≤ 310
  · exact block296 k (by omega) h310
  by_cases h325 : k ≤ 325
  · exact block311 k (by omega) h325
  by_cases h340 : k ≤ 340
  · exact block326 k (by omega) h340
  by_cases h355 : k ≤ 355
  · exact block341 k (by omega) h355
  by_cases h370 : k ≤ 370
  · exact block356 k (by omega) h370
  by_cases h385 : k ≤ 385
  · exact block371 k (by omega) h385
  by_cases h400 : k ≤ 400
  · exact block386 k (by omega) h400
  by_cases h415 : k ≤ 415
  · exact block401 k (by omega) h415
  by_cases h430 : k ≤ 430
  · exact block416 k (by omega) h430
  by_cases h445 : k ≤ 445
  · exact block431 k (by omega) h445
  by_cases h460 : k ≤ 460
  · exact block446 k (by omega) h460
  by_cases h475 : k ≤ 475
  · exact block461 k (by omega) h475
  by_cases h490 : k ≤ 490
  · exact block476 k (by omega) h490
  by_cases h505 : k ≤ 505
  · exact block491 k (by omega) h505
  by_cases h520 : k ≤ 520
  · exact block506 k (by omega) h520
  by_cases h535 : k ≤ 535
  · exact block521 k (by omega) h535
  by_cases h550 : k ≤ 550
  · exact block536 k (by omega) h550
  · omega
