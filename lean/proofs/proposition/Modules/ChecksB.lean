import Verifier

namespace FokamB

def subProd2B (m1 m2 x y : Nat) : Nat :=
  ((x / m2 + m1 - y / m2) % m1) * m2 + ((x % m2 + m2 - y % m2) % m2)

def negProd2B (m1 m2 x : Nat) : Nat :=
  ((m1 - x / m2) % m1) * m2 + ((m2 - x % m2) % m2)

def sub422B (x y : Nat) : Nat :=
  ((x / 4 + 4 - y / 4) % 4) * 4 + (((x / 2) % 2 + (y / 2) % 2) % 2) * 2 + ((x % 2 + y % 2) % 2)

def neg422B (x : Nat) : Nat :=
  ((4 - x / 4) % 4) * 4 + ((x / 2) % 2) * 2 + (x % 2)

-- Z8 x Z2 (maxIn = 7)
theorem chk_z82_1 : s2 16 7 (subProd2B 8 2) (negProd2B 8 2) 1 1 16 = false := by decide
theorem chk_z82_2 : s2 16 7 (subProd2B 8 2) (negProd2B 8 2) 2 1 16 = false := by decide
theorem chk_z82_4 : s2 16 7 (subProd2B 8 2) (negProd2B 8 2) 4 1 16 = false := by decide
theorem chk_z82_5 : s2 16 7 (subProd2B 8 2) (negProd2B 8 2) 5 1 16 = false := by decide
theorem chk_z82_8 : s2 16 7 (subProd2B 8 2) (negProd2B 8 2) 8 1 16 = false := by decide
theorem chk_z82_9 : s2 16 7 (subProd2B 8 2) (negProd2B 8 2) 9 1 16 = false := by decide

-- Z6 x Z3 (maxIn = 9)
theorem chk_z63_1 : s2 18 9 (subProd2B 6 3) (negProd2B 6 3) 1 1 18 = false := by decide
theorem chk_z63_3 : s2 18 9 (subProd2B 6 3) (negProd2B 6 3) 3 1 18 = false := by decide
theorem chk_z63_6 : s2 18 9 (subProd2B 6 3) (negProd2B 6 3) 6 1 18 = false := by decide
theorem chk_z63_9 : s2 18 9 (subProd2B 6 3) (negProd2B 6 3) 9 1 18 = false := by decide

-- Z4 x Z2 x Z2 (maxIn = 7, split ranges to stay well under 200k heartbeats)
theorem chk_z422_2a : s2 16 7 sub422B neg422B 2 1 8 = false := by decide
theorem chk_z422_2b : s2 16 7 sub422B neg422B 2 8 16 = false := by decide
theorem chk_z422_4a : s2 16 7 sub422B neg422B 4 1 8 = false := by decide
theorem chk_z422_4b : s2 16 7 sub422B neg422B 4 8 16 = false := by decide
theorem chk_z422_8a : s2 16 7 sub422B neg422B 8 1 4 = false := by decide
theorem chk_z422_8b1 : s2 16 7 sub422B neg422B 8 4 6 = false := by decide
theorem chk_z422_8b2 : s2 16 7 sub422B neg422B 8 6 8 = false := by decide
theorem chk_z422_8c1 : s2 16 7 sub422B neg422B 8 8 12 = false := by decide
theorem chk_z422_8c2 : s2 16 7 sub422B neg422B 8 12 16 = false := by decide
theorem chk_z422_10a : s2 16 7 sub422B neg422B 10 1 8 = false := by decide
theorem chk_z422_10b : s2 16 7 sub422B neg422B 10 8 16 = false := by decide

end FokamB
