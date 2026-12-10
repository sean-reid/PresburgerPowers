import PresburgerPowers.Statement

set_option exponentiation.threshold 2000

namespace PresburgerPowers

def mkM (R : ℕ) (h : 2 ≤ R) (l : List (Instr R)) : Machine :=
  ⟨R, h, fun q => l.getD q.val (.inc 0 ⟨0, by omega⟩)⟩

def M1 : Machine := mkM 2 (by norm_num) [.inc 0 1]
def M2 : Machine := mkM 3 (by norm_num) [.inc 1 1, .dec 0 2 0]
def M4 : Machine := mkM 9 (by norm_num) [.inc 0 1, .inc 1 2, .inc 0 3, .dec 0 8 4, .dec 0 8 5, .dec 0 6 8, .dec 1 8 7, .dec 1 8 6]
def M5 : Machine := mkM 2 (by norm_num) [.dec 1 1 0]

macro "ex" : tactic =>
  `(tactic| (simp only [Det, State, DetQ, Pat, Init, Pred, Row, rq, ρq, S, M1, M2, M4, M5, mkM,
    Machine.halt, Machine.start]; norm_num))

set_option hygiene false in
macro "exh" : tactic =>
  `(tactic| (simp only [Det, State, DetQ, Pat, Init, Pred, Row, rq, ρq, S, M1, M2, M4, M5, mkM,
    Machine.halt, Machine.start] at h; norm_num at h))

-- M1 at (alpha, beta) = (3, 2), n0 = 336, n_s = 339, the least witness
example : (2:ℚ)^(2+2) ≤ 2^336 ∧ (2:ℚ)^336 < 2^339 := by norm_num
example : Det 3 2 (2^339) (3^214) (2^336) := by
  ex
example : State 2 M1 (2^336) (1 : Fin 2) (2^339) (3^214) (2^336) := by
  ex
example : DetQ 2 M1 (2^336) (1 : Fin 2) (2^339) (3^214) (2^336) ((2^329) * 2) ((2^328) * 4) := by
  ex
example : Pat 2 M1 (2^336) (1 : Fin 2) (2^339) (3^214) (2^336) (2^329) (2^328) := by
  ex
example : Init 2 M1 (2^336) (1 : Fin 2) (2^329) (2^328) := by
  ex
example : Pat 2 M1 (2^336) (1 : Fin 2) (2^339) (3^214) (2^336) (((2^329) * 2) / 2) (((2^328) * 4) / 2^2) := by
  ex
example : ¬ Pat 2 M1 (2^336) (0 : Fin 2) (2^339) (3^214) (2^336) (2^329) (2^328) := by
  ex
example : ¬ Pat 2 M1 (2^336) (0 : Fin 2) (2^339) (3^214) (2^336) (2^329) (2^328) := by
  ex
example : ¬ Pat 2 M1 (2^336) (1 : Fin 2) (2^339) (3^214) (2^336) ((2^329) * 2) (2^328) := by
  ex
example : ¬ Pat 2 M1 (2^336) (1 : Fin 2) (2^339) (3^214) (2^336) ((2^329) / 2) (2^328) := by
  ex
example : ¬ Pat 2 M1 (2^336) (1 : Fin 2) (2^339) (3^214) (2^336) (2^329) ((2^328) * 2) := by
  ex
example : ¬ Pat 2 M1 (2^336) (1 : Fin 2) (2^339) (3^214) (2^336) (2^329) ((2^328) / 2) := by
  ex
example : ¬ Det 3 2 (2^339) (2^339) (2^336) := by
  ex
example : ¬ Det 3 2 (2^339) ((2^339) * 3 + 2^0) (2^336) := by
  ex
example : ¬ Det 3 2 (2^339) (3^214) ((2^336) * 2) := by
  ex
example : ¬ Det 3 2 (2^339) (3^214) ((2^336) / 2) := by
  ex
example : ¬ State 2 M1 (2^336) (0 : Fin 2) (2^339) (3^214) (2^336) := by
  ex
example : ¬ DetQ 2 M1 (2^336) (1 : Fin 2) (2^339) (3^214) (2^336) (2^329) ((2^328) * 4) := by
  ex
example : ¬ DetQ 2 M1 (2^336) (1 : Fin 2) (2^339) (3^214) (2^336) ((2^329) * 2) ((2^328) * 2) := by
  ex
example : ¬ Init 2 M1 (2^336) (0 : Fin 2) (2^329) (2^328) := by
  ex
example : ¬ Init 2 M1 (2^336) (1 : Fin 2) ((2^329) * 2) (2^328) := by
  ex
example : ¬ Init 2 M1 (2^336) (1 : Fin 2) (2^329) ((2^328) * 2) := by
  ex
example : ¬ Init 2 M1 (2^336) (1 : Fin 2) ((2^329) / 2) (2^328) := by
  ex
-- M2, (alpha, beta) = (2, 3), n0 = 15
example : (3:ℚ)^(2+3) ≤ 3^15 ∧ (3:ℚ)^15 < 3^17 := by norm_num
example : Det 2 3 (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) := by
  ex
example : State 3 M2 (3^15) (1 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) := by
  ex
example : DetQ 3 M2 (3^15) (1 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) ((3^8) * 3) ((3^6) * 9) := by
  ex
example : Pat 3 M2 (3^15) (1 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) (3^8) (3^6) := by
  ex
example : Init 3 M2 (3^15) (1 : Fin 3) (3^8) (3^6) := by
  ex
example : ¬ Pat 3 M2 (3^15) (2 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) (3^8) (3^6) := by
  ex
example : ¬ Pat 3 M2 (3^15) (0 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) (3^8) (3^6) := by
  ex
example : ¬ Pat 3 M2 (3^15) (1 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) ((3^8) * 3) (3^6) := by
  ex
example : ¬ Pat 3 M2 (3^15) (1 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) ((3^8) / 3) (3^6) := by
  ex
example : ¬ Pat 3 M2 (3^15) (1 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) (3^8) ((3^6) * 3) := by
  ex
example : ¬ Pat 3 M2 (3^15) (1 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) (3^8) ((3^6) / 3) := by
  ex
example : ¬ Det 2 3 (3^16) (3^16) (3^15) := by
  ex
example : ¬ Det 2 3 (3^16) ((3^16) * 2 + 3^0) (3^15) := by
  ex
example : ¬ Det 2 3 (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) ((3^15) * 3) := by
  ex
example : ¬ Det 2 3 (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) ((3^15) / 3) := by
  ex
example : ¬ State 3 M2 (3^15) (2 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) := by
  ex
example : ¬ DetQ 3 M2 (3^15) (1 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) (3^8) ((3^6) * 9) := by
  ex
example : ¬ DetQ 3 M2 (3^15) (1 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) ((3^8) * 3) ((3^6) * 3) := by
  ex
example : ¬ Init 3 M2 (3^15) (2 : Fin 3) (3^8) (3^6) := by
  ex
example : ¬ Init 3 M2 (3^15) (1 : Fin 3) ((3^8) * 3) (3^6) := by
  ex
example : ¬ Init 3 M2 (3^15) (1 : Fin 3) (3^8) ((3^6) * 3) := by
  ex
example : ¬ Init 3 M2 (3^15) (1 : Fin 3) ((3^8) / 3) (3^6) := by
  ex
example : Det 2 3 (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) := by
  ex
example : State 3 M2 (3^15) (2 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) := by
  ex
example : DetQ 3 M2 (3^15) (2 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) ((3^8) * 3) ((3^6) * 9) := by
  ex
example : Pat 3 M2 (3^15) (2 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) (3^8) (3^6) := by
  ex
example : Pred 3 M2 (3^15) (2 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) (3^8) (3^6) :=
  ⟨(1 : Fin 3), fun h => absurd (congrArg Fin.val h) (by decide), by ex⟩
example : Pat 3 M2 (3^15) (2 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) (((3^8) * 3) / 3) (((3^6) * 9) / 3^2) := by
  ex
example : ¬ Pat 3 M2 (3^15) (0 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) (3^8) (3^6) := by
  ex
example : ¬ Pat 3 M2 (3^15) (1 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) (3^8) (3^6) := by
  ex
example : ¬ Pat 3 M2 (3^15) (2 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) ((3^8) * 3) (3^6) := by
  ex
example : ¬ Pat 3 M2 (3^15) (2 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) ((3^8) / 3) (3^6) := by
  ex
example : ¬ Pat 3 M2 (3^15) (2 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) (3^8) ((3^6) * 3) := by
  ex
example : ¬ Pat 3 M2 (3^15) (2 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) (3^8) ((3^6) / 3) := by
  ex
example : ¬ Det 2 3 (3^17) (3^17) (3^16) := by
  ex
example : ¬ Det 2 3 (3^17) ((3^17) * 2 + 3^0) (3^16) := by
  ex
example : ¬ Det 2 3 (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) ((3^16) * 3) := by
  ex
example : ¬ Det 2 3 (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) ((3^16) / 3) := by
  ex
example : ¬ State 3 M2 (3^15) (0 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) := by
  ex
example : ¬ DetQ 3 M2 (3^15) (2 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) (3^8) ((3^6) * 9) := by
  ex
example : ¬ DetQ 3 M2 (3^15) (2 : Fin 3) (3^17) (3^17 + 3^16 + 3^10 + 3^8 + 3^6) (3^16) ((3^8) * 3) ((3^6) * 3) := by
  ex
example : ¬ Pred 3 M2 (3^15) (2 : Fin 3) (3^16) (3^16 + 3^15 + 3^12 + 3^8 + 3^6) (3^15) (3^8) (3^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 3 M2 (3^15) (2 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^7 + 3^5) (3^15) (3^8) (3^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 3 M2 (3^15) (2 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^5) (3^15) (3^8) (3^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 3 M2 (3^15) (0 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) (3^8) (3^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 3 M2 (3^15) (0 : Fin 3) (3^16) (3^16 + 3^15 + 3^11 + 3^8 + 3^6) (3^15) (3^8) (3^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
-- M4, (alpha, beta) = (3, 2), n0 = 21
example : (2:ℚ)^(2+9) ≤ 2^21 ∧ (2:ℚ)^21 < 2^29 := by norm_num
example : Det 3 2 (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) := by
  ex
example : State 2 M4 (2^21) (1 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) := by
  ex
example : DetQ 2 M4 (2^21) (1 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) ((2^7) * 2) ((2^6) * 4) := by
  ex
example : Pat 2 M4 (2^21) (1 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) (2^7) (2^6) := by
  ex
example : Init 2 M4 (2^21) (1 : Fin 9) (2^7) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (2 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) (2^7) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (0 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) (2^7) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (1 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) ((2^7) * 2) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (1 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) ((2^7) / 2) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (1 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) (2^7) ((2^6) * 2) := by
  ex
example : ¬ Pat 2 M4 (2^21) (1 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) (2^7) ((2^6) / 2) := by
  ex
example : ¬ Det 3 2 (2^22) (2^22) (2^21) := by
  ex
example : ¬ Det 3 2 (2^22) ((2^22) * 3 + 2^0) (2^21) := by
  ex
example : ¬ Det 3 2 (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) ((2^21) * 2) := by
  ex
example : ¬ Det 3 2 (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) ((2^21) / 2) := by
  ex
example : ¬ State 2 M4 (2^21) (2 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (1 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) (2^7) ((2^6) * 4) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (1 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) ((2^7) * 2) ((2^6) * 2) := by
  ex
example : ¬ Init 2 M4 (2^21) (2 : Fin 9) (2^7) (2^6) := by
  ex
example : ¬ Init 2 M4 (2^21) (1 : Fin 9) ((2^7) * 2) (2^6) := by
  ex
example : ¬ Init 2 M4 (2^21) (1 : Fin 9) (2^7) ((2^6) * 2) := by
  ex
example : ¬ Init 2 M4 (2^21) (1 : Fin 9) ((2^7) / 2) (2^6) := by
  ex
example : Det 3 2 (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) := by
  ex
example : State 2 M4 (2^21) (2 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) := by
  ex
example : DetQ 2 M4 (2^21) (2 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) ((2^7) * 2) ((2^5) * 4) := by
  ex
example : Pat 2 M4 (2^21) (2 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) (2^7) (2^5) := by
  ex
example : Pred 2 M4 (2^21) (2 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) (2^7) (2^5) :=
  ⟨(1 : Fin 9), fun h => absurd (congrArg Fin.val h) (by decide), by ex⟩
example : ¬ Pat 2 M4 (2^21) (3 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) (2^7) (2^5) := by
  ex
example : ¬ Pat 2 M4 (2^21) (1 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) (2^7) (2^5) := by
  ex
example : ¬ Pat 2 M4 (2^21) (2 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) ((2^7) * 2) (2^5) := by
  ex
example : ¬ Pat 2 M4 (2^21) (2 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) ((2^7) / 2) (2^5) := by
  ex
example : ¬ Pat 2 M4 (2^21) (2 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) (2^7) ((2^5) * 2) := by
  ex
example : ¬ Pat 2 M4 (2^21) (2 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) (2^7) ((2^5) / 2) := by
  ex
example : ¬ Det 3 2 (2^23) (2^23) (2^22) := by
  ex
example : ¬ Det 3 2 (2^23) ((2^23) * 3 + 2^0) (2^22) := by
  ex
example : ¬ Det 3 2 (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) ((2^22) * 2) := by
  ex
example : ¬ Det 3 2 (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) ((2^22) / 2) := by
  ex
example : ¬ State 2 M4 (2^21) (3 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (2 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) (2^7) ((2^5) * 4) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (2 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) ((2^7) * 2) ((2^5) * 2) := by
  ex
example : ¬ Pred 2 M4 (2^21) (2 : Fin 9) (2^22) (2^22 + 2^21 + 2^16 + 2^7 + 2^6) (2^21) (2^7) (2^5) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (2 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^6 + 2^5) (2^21) (2^7) (2^5) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (2 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^5) (2^21) (2^7) (2^5) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (3 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) (2^7) (2^5) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (2 : Fin 9) (2^22) (2^22 + 2^21 + 2^17 + 2^7 + 2^6) (2^21) (2^7) (2^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : Det 3 2 (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) := by
  ex
example : State 2 M4 (2^21) (3 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) := by
  ex
example : DetQ 2 M4 (2^21) (3 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) ((2^6) * 2) ((2^4) * 4) := by
  ex
example : Pat 2 M4 (2^21) (3 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) (2^6) (2^4) := by
  ex
example : Pred 2 M4 (2^21) (3 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) (2^6) (2^4) :=
  ⟨(2 : Fin 9), fun h => absurd (congrArg Fin.val h) (by decide), by ex⟩
example : ¬ Pat 2 M4 (2^21) (4 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) (2^6) (2^4) := by
  ex
example : ¬ Pat 2 M4 (2^21) (2 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) (2^6) (2^4) := by
  ex
example : ¬ Pat 2 M4 (2^21) (3 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) ((2^6) * 2) (2^4) := by
  ex
example : ¬ Pat 2 M4 (2^21) (3 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) ((2^6) / 2) (2^4) := by
  ex
example : ¬ Pat 2 M4 (2^21) (3 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) (2^6) ((2^4) * 2) := by
  ex
example : ¬ Pat 2 M4 (2^21) (3 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) (2^6) ((2^4) / 2) := by
  ex
example : ¬ Det 3 2 (2^24) (2^24) (2^23) := by
  ex
example : ¬ Det 3 2 (2^24) ((2^24) * 3 + 2^0) (2^23) := by
  ex
example : ¬ Det 3 2 (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) ((2^23) * 2) := by
  ex
example : ¬ Det 3 2 (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) ((2^23) / 2) := by
  ex
example : ¬ State 2 M4 (2^21) (4 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (3 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) (2^6) ((2^4) * 4) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (3 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) ((2^6) * 2) ((2^4) * 2) := by
  ex
example : ¬ Pred 2 M4 (2^21) (3 : Fin 9) (2^23) (2^23 + 2^22 + 2^15 + 2^7 + 2^5) (2^22) (2^6) (2^4) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (3 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^6 + 2^4) (2^22) (2^6) (2^4) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (3 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^4) (2^22) (2^6) (2^4) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (4 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) (2^6) (2^4) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (3 : Fin 9) (2^23) (2^23 + 2^22 + 2^16 + 2^7 + 2^5) (2^22) (2^7) (2^5) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : Det 3 2 (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) := by
  ex
example : State 2 M4 (2^21) (4 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) := by
  ex
example : DetQ 2 M4 (2^21) (4 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) ((2^7) * 2) ((2^5) * 4) := by
  ex
example : Pat 2 M4 (2^21) (4 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) (2^7) (2^5) := by
  ex
example : Pred 2 M4 (2^21) (4 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) (2^7) (2^5) :=
  ⟨(3 : Fin 9), fun h => absurd (congrArg Fin.val h) (by decide), by ex⟩
example : ¬ Pat 2 M4 (2^21) (5 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) (2^7) (2^5) := by
  ex
example : ¬ Pat 2 M4 (2^21) (3 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) (2^7) (2^5) := by
  ex
example : ¬ Pat 2 M4 (2^21) (4 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) ((2^7) * 2) (2^5) := by
  ex
example : ¬ Pat 2 M4 (2^21) (4 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) ((2^7) / 2) (2^5) := by
  ex
example : ¬ Pat 2 M4 (2^21) (4 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) (2^7) ((2^5) * 2) := by
  ex
example : ¬ Pat 2 M4 (2^21) (4 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) (2^7) ((2^5) / 2) := by
  ex
example : ¬ Det 3 2 (2^25) (2^25) (2^24) := by
  ex
example : ¬ Det 3 2 (2^25) ((2^25) * 3 + 2^0) (2^24) := by
  ex
example : ¬ Det 3 2 (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) ((2^24) * 2) := by
  ex
example : ¬ Det 3 2 (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) ((2^24) / 2) := by
  ex
example : ¬ State 2 M4 (2^21) (5 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (4 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) (2^7) ((2^5) * 4) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (4 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) ((2^7) * 2) ((2^5) * 2) := by
  ex
example : ¬ Pred 2 M4 (2^21) (4 : Fin 9) (2^24) (2^24 + 2^23 + 2^14 + 2^6 + 2^4) (2^23) (2^7) (2^5) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (4 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^5 + 2^3) (2^23) (2^7) (2^5) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (4 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^3) (2^23) (2^7) (2^5) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (5 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) (2^7) (2^5) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (8 : Fin 9) (2^24) (2^24 + 2^23 + 2^15 + 2^6 + 2^4) (2^23) (2^6) (2^4) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : Det 3 2 (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) := by
  ex
example : State 2 M4 (2^21) (5 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) := by
  ex
example : DetQ 2 M4 (2^21) (5 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) ((2^8) * 2) ((2^6) * 4) := by
  ex
example : Pat 2 M4 (2^21) (5 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) (2^8) (2^6) := by
  ex
example : Pred 2 M4 (2^21) (5 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) (2^8) (2^6) :=
  ⟨(4 : Fin 9), fun h => absurd (congrArg Fin.val h) (by decide), by ex⟩
example : ¬ Pat 2 M4 (2^21) (6 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) (2^8) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (4 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) (2^8) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (5 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) ((2^8) * 2) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (5 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) ((2^8) / 2) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (5 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) (2^8) ((2^6) * 2) := by
  ex
example : ¬ Pat 2 M4 (2^21) (5 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) (2^8) ((2^6) / 2) := by
  ex
example : ¬ Det 3 2 (2^26) (2^26) (2^25) := by
  ex
example : ¬ Det 3 2 (2^26) ((2^26) * 3 + 2^0) (2^25) := by
  ex
example : ¬ Det 3 2 (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) ((2^25) * 2) := by
  ex
example : ¬ Det 3 2 (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) ((2^25) / 2) := by
  ex
example : ¬ State 2 M4 (2^21) (6 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (5 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) (2^8) ((2^6) * 4) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (5 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) ((2^8) * 2) ((2^6) * 2) := by
  ex
example : ¬ Pred 2 M4 (2^21) (5 : Fin 9) (2^25) (2^25 + 2^24 + 2^13 + 2^7 + 2^5) (2^24) (2^8) (2^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (5 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^6 + 2^4) (2^24) (2^8) (2^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (5 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^4) (2^24) (2^8) (2^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (6 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) (2^8) (2^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (8 : Fin 9) (2^25) (2^25 + 2^24 + 2^14 + 2^7 + 2^5) (2^24) (2^7) (2^5) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : Det 3 2 (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) := by
  ex
example : State 2 M4 (2^21) (6 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) := by
  ex
example : DetQ 2 M4 (2^21) (6 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) ((2^8) * 2) ((2^6) * 4) := by
  ex
example : Pat 2 M4 (2^21) (6 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) (2^8) (2^6) := by
  ex
example : Pred 2 M4 (2^21) (6 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) (2^8) (2^6) :=
  ⟨(5 : Fin 9), fun h => absurd (congrArg Fin.val h) (by decide), by ex⟩
example : ¬ Pat 2 M4 (2^21) (7 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) (2^8) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (5 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) (2^8) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (6 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) ((2^8) * 2) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (6 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) ((2^8) / 2) (2^6) := by
  ex
example : ¬ Pat 2 M4 (2^21) (6 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) (2^8) ((2^6) * 2) := by
  ex
example : ¬ Pat 2 M4 (2^21) (6 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) (2^8) ((2^6) / 2) := by
  ex
example : ¬ Det 3 2 (2^27) (2^27) (2^26) := by
  ex
example : ¬ Det 3 2 (2^27) ((2^27) * 3 + 2^0) (2^26) := by
  ex
example : ¬ Det 3 2 (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) ((2^26) * 2) := by
  ex
example : ¬ Det 3 2 (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) ((2^26) / 2) := by
  ex
example : ¬ State 2 M4 (2^21) (7 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (6 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) (2^8) ((2^6) * 4) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (6 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) ((2^8) * 2) ((2^6) * 2) := by
  ex
example : ¬ Pred 2 M4 (2^21) (6 : Fin 9) (2^26) (2^26 + 2^25 + 2^12 + 2^8 + 2^6) (2^25) (2^8) (2^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (6 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^7 + 2^5) (2^25) (2^8) (2^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (6 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^5) (2^25) (2^8) (2^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (7 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) (2^8) (2^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (8 : Fin 9) (2^26) (2^26 + 2^25 + 2^13 + 2^8 + 2^6) (2^25) (2^8) (2^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : Det 3 2 (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) := by
  ex
example : State 2 M4 (2^21) (7 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) := by
  ex
example : DetQ 2 M4 (2^21) (7 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) ((2^8) * 2) ((2^7) * 4) := by
  ex
example : Pat 2 M4 (2^21) (7 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) (2^8) (2^7) := by
  ex
example : Pred 2 M4 (2^21) (7 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) (2^8) (2^7) :=
  ⟨(6 : Fin 9), fun h => absurd (congrArg Fin.val h) (by decide), by ex⟩
example : ¬ Pat 2 M4 (2^21) (8 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) (2^8) (2^7) := by
  ex
example : ¬ Pat 2 M4 (2^21) (6 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) (2^8) (2^7) := by
  ex
example : ¬ Pat 2 M4 (2^21) (7 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) ((2^8) * 2) (2^7) := by
  ex
example : ¬ Pat 2 M4 (2^21) (7 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) ((2^8) / 2) (2^7) := by
  ex
example : ¬ Pat 2 M4 (2^21) (7 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) (2^8) ((2^7) * 2) := by
  ex
example : ¬ Pat 2 M4 (2^21) (7 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) (2^8) ((2^7) / 2) := by
  ex
example : ¬ Det 3 2 (2^28) (2^28) (2^27) := by
  ex
example : ¬ Det 3 2 (2^28) ((2^28) * 3 + 2^0) (2^27) := by
  ex
example : ¬ Det 3 2 (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) ((2^27) * 2) := by
  ex
example : ¬ Det 3 2 (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) ((2^27) / 2) := by
  ex
example : ¬ State 2 M4 (2^21) (8 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (7 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) (2^8) ((2^7) * 4) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (7 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) ((2^8) * 2) ((2^7) * 2) := by
  ex
example : ¬ Pred 2 M4 (2^21) (7 : Fin 9) (2^27) (2^27 + 2^26 + 2^11 + 2^8 + 2^6) (2^26) (2^8) (2^7) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (7 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^7 + 2^5) (2^26) (2^8) (2^7) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (7 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^5) (2^26) (2^8) (2^7) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (8 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) (2^8) (2^7) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (8 : Fin 9) (2^27) (2^27 + 2^26 + 2^12 + 2^8 + 2^6) (2^26) (2^8) (2^6) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : Det 3 2 (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) := by
  ex
example : State 2 M4 (2^21) (8 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) := by
  ex
example : DetQ 2 M4 (2^21) (8 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) ((2^8) * 2) ((2^7) * 4) := by
  ex
example : Pat 2 M4 (2^21) (8 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) (2^8) (2^7) := by
  ex
example : Pred 2 M4 (2^21) (8 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) (2^8) (2^7) :=
  ⟨(7 : Fin 9), fun h => absurd (congrArg Fin.val h) (by decide), by ex⟩
example : Pat 2 M4 (2^21) (8 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) (((2^8) * 2) / 2) (((2^7) * 4) / 2^2) := by
  ex
example : ¬ Pat 2 M4 (2^21) (0 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) (2^8) (2^7) := by
  ex
example : ¬ Pat 2 M4 (2^21) (7 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) (2^8) (2^7) := by
  ex
example : ¬ Pat 2 M4 (2^21) (8 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) ((2^8) * 2) (2^7) := by
  ex
example : ¬ Pat 2 M4 (2^21) (8 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) ((2^8) / 2) (2^7) := by
  ex
example : ¬ Pat 2 M4 (2^21) (8 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) (2^8) ((2^7) * 2) := by
  ex
example : ¬ Pat 2 M4 (2^21) (8 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) (2^8) ((2^7) / 2) := by
  ex
example : ¬ Det 3 2 (2^29) (2^29) (2^28) := by
  ex
example : ¬ Det 3 2 (2^29) ((2^29) * 3 + 2^0) (2^28) := by
  ex
example : ¬ Det 3 2 (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) ((2^28) * 2) := by
  ex
example : ¬ Det 3 2 (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) ((2^28) / 2) := by
  ex
example : ¬ State 2 M4 (2^21) (0 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (8 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) (2^8) ((2^7) * 4) := by
  ex
example : ¬ DetQ 2 M4 (2^21) (8 : Fin 9) (2^29) (2^29 + 2^28 + 2^10 + 2^8 + 2^7) (2^28) ((2^8) * 2) ((2^7) * 2) := by
  ex
example : ¬ Pred 2 M4 (2^21) (8 : Fin 9) (2^28) (2^28 + 2^27 + 2^18 + 2^8 + 2^7) (2^27) (2^8) (2^7) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (8 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^7 + 2^6) (2^27) (2^8) (2^7) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (8 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^6) (2^27) (2^8) (2^7) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (0 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) (2^8) (2^7) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
example : ¬ Pred 2 M4 (2^21) (6 : Fin 9) (2^28) (2^28 + 2^27 + 2^11 + 2^8 + 2^7) (2^27) (2^8) (2^7) := by
  rintro ⟨q, hq, h⟩
  fin_cases q <;> first | exact absurd (by decide) hq | exh
-- M5, (alpha, beta) = (3, 2), n0 = 14
example : (2:ℚ)^(2+2) ≤ 2^14 ∧ (2:ℚ)^14 < 2^15 := by norm_num
example : Det 3 2 (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) := by
  ex
example : State 2 M5 (2^14) (1 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) := by
  ex
example : DetQ 2 M5 (2^14) (1 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) ((2^8) * 2) ((2^7) * 4) := by
  ex
example : Pat 2 M5 (2^14) (1 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) (2^8) (2^7) := by
  ex
example : Init 2 M5 (2^14) (1 : Fin 2) (2^8) (2^7) := by
  ex
example : Pat 2 M5 (2^14) (1 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) (((2^8) * 2) / 2) (((2^7) * 4) / 2^2) := by
  ex
example : ¬ Pat 2 M5 (2^14) (0 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) (2^8) (2^7) := by
  ex
example : ¬ Pat 2 M5 (2^14) (0 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) (2^8) (2^7) := by
  ex
example : ¬ Pat 2 M5 (2^14) (1 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) ((2^8) * 2) (2^7) := by
  ex
example : ¬ Pat 2 M5 (2^14) (1 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) ((2^8) / 2) (2^7) := by
  ex
example : ¬ Pat 2 M5 (2^14) (1 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) (2^8) ((2^7) * 2) := by
  ex
example : ¬ Pat 2 M5 (2^14) (1 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) (2^8) ((2^7) / 2) := by
  ex
example : ¬ Det 3 2 (2^15) (2^15) (2^14) := by
  ex
example : ¬ Det 3 2 (2^15) ((2^15) * 3 + 2^0) (2^14) := by
  ex
example : ¬ Det 3 2 (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) ((2^14) * 2) := by
  ex
example : ¬ Det 3 2 (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) ((2^14) / 2) := by
  ex
example : ¬ State 2 M5 (2^14) (0 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) := by
  ex
example : ¬ DetQ 2 M5 (2^14) (1 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) (2^8) ((2^7) * 4) := by
  ex
example : ¬ DetQ 2 M5 (2^14) (1 : Fin 2) (2^15) (2^15 + 2^14 + 2^10 + 2^8 + 2^7) (2^14) ((2^8) * 2) ((2^7) * 2) := by
  ex
example : ¬ Init 2 M5 (2^14) (0 : Fin 2) (2^8) (2^7) := by
  ex
example : ¬ Init 2 M5 (2^14) (1 : Fin 2) ((2^8) * 2) (2^7) := by
  ex
example : ¬ Init 2 M5 (2^14) (1 : Fin 2) (2^8) ((2^7) * 2) := by
  ex
example : ¬ Init 2 M5 (2^14) (1 : Fin 2) ((2^8) / 2) (2^7) := by
  ex

end PresburgerPowers
