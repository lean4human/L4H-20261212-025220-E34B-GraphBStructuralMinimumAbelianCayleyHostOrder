import Verifier

namespace FokamB

def subMod (n a b : Nat) : Nat := (a + n - b) % n
def negMod (n a : Nat) : Nat := (n - a) % n

def subProd2 (m1 m2 x y : Nat) : Nat :=
  ((x / m2 + m1 - y / m2) % m1) * m2 + ((x % m2 + m2 - y % m2) % m2)

def negProd2 (m1 m2 x : Nat) : Nat :=
  ((m1 - x / m2) % m1) * m2 + ((m2 - x % m2) % m2)

def sub422 (x y : Nat) : Nat :=
  ((x / 4 + 4 - y / 4) % 4) * 4 + (((x / 2) % 2 + (y / 2) % 2) % 2) * 2 + ((x % 2 + y % 2) % 2)

def neg422 (x : Nat) : Nat :=
  ((4 - x / 4) % 4) * 4 + ((x / 2) % 2) * 2 + (x % 2)

def sub2222 (x y : Nat) : Nat :=
  ((x / 8 + y / 8) % 2) * 8 + (((x / 4) % 2 + (y / 4) % 2) % 2) * 4 +
  (((x / 2) % 2 + (y / 2) % 2) % 2) * 2 + ((x % 2 + y % 2) % 2)

def neg2222 (x : Nat) : Nat := x

-- Z17 (maxIn = 8 = 17 - 9)
theorem chk_z17_1 : s2 17 8 (subMod 17) (negMod 17) 1 1 17 = false := by decide

-- Z19 (maxIn = 10 = 19 - 9)
theorem chk_z19_1a : s2 19 10 (subMod 19) (negMod 19) 1 1 10 = false := by decide
theorem chk_z19_1b : s2 19 10 (subMod 19) (negMod 19) 1 10 19 = false := by decide

-- Z16 (maxIn = 7 = 16 - 9)
theorem chk_z16_1 : s2 16 7 (subMod 16) (negMod 16) 1 1 16 = false := by decide
theorem chk_z16_2 : s2 16 7 (subMod 16) (negMod 16) 2 1 16 = false := by decide
theorem chk_z16_4 : s2 16 7 (subMod 16) (negMod 16) 4 1 16 = false := by decide
theorem chk_z16_8 : s2 16 7 (subMod 16) (negMod 16) 8 1 16 = false := by decide

-- Z18 (maxIn = 9 = 18 - 9)
theorem chk_z18_1a : s2 18 9 (subMod 18) (negMod 18) 1 1 9 = false := by decide
theorem chk_z18_1b : s2 18 9 (subMod 18) (negMod 18) 1 9 18 = false := by decide
theorem chk_z18_2 : s2 18 9 (subMod 18) (negMod 18) 2 1 18 = false := by decide
theorem chk_z18_3 : s2 18 9 (subMod 18) (negMod 18) 3 1 18 = false := by decide
theorem chk_z18_6 : s2 18 9 (subMod 18) (negMod 18) 6 1 18 = false := by decide
theorem chk_z18_9 : s2 18 9 (subMod 18) (negMod 18) 9 1 18 = false := by decide

-- Z4 x Z4 (maxIn = 7)
theorem chk_z44_4 : s2 16 7 (subProd2 4 4) (negProd2 4 4) 4 1 16 = false := by decide
theorem chk_z44_8 : s2 16 7 (subProd2 4 4) (negProd2 4 4) 8 1 16 = false := by decide

-- Z2^4 (maxIn = 7, l1 = (1,0,0,0) = 8, l2 = (0,1,0,0) = 4)
theorem chk_z2222 : s2 16 7 sub2222 neg2222 1 2 3 = false := by decide

end FokamB
