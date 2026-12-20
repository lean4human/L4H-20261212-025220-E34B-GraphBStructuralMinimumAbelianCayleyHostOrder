import Verifier

namespace FokamB

def HasBEmb (Γ : Type*) [AddCommGroup Γ] : Prop :=
  ∃ (S : Set Γ) (label : Fin 11 → Γ),
    (0 : Γ) ∉ S ∧
    (∀ s : Γ, s ∈ S ↔ -s ∈ S) ∧
    Function.Injective label ∧
    ∀ u v : Fin 11, u ≠ v → (bAdj u v ↔ label u - label v ∈ S)

theorem HasBEmb.of_addEquiv {Γ Γ' : Type*} [AddCommGroup Γ] [AddCommGroup Γ']
    (e : Γ ≃+ Γ') (h : HasBEmb Γ) : HasBEmb Γ' := by
  rcases h with ⟨S, label, h0, hSym, hInj, hAdj⟩
  refine ⟨e '' S, e ∘ label, ?_, ?_, e.injective.comp hInj, ?_⟩
  · rintro ⟨s, hs, hse⟩
    have : s = 0 := e.injective (hse.trans e.map_zero.symm)
    subst this; exact h0 hs
  · intro s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨-t, (hSym t).mp ht, e.map_neg t⟩
    · rintro ⟨t, ht, hte⟩
      refine ⟨-t, (hSym t).mp ht, ?_⟩
      rw [e.map_neg, hte, neg_neg]
  · intro u v huv
    simp only [Function.comp_apply, ← e.map_sub, Set.mem_image]
    constructor
    · intro hadj
      exact ⟨label u - label v, (hAdj u v huv).mp hadj, rfl⟩
    · rintro ⟨t, ht, hte⟩
      have : t = label u - label v := e.injective hte
      subst this
      exact (hAdj u v huv).mpr ht

private def swap23 : Equiv.Perm (Fin 11) := Equiv.swap 2 3
private def swap78 : Equiv.Perm (Fin 11) := Equiv.swap 7 8
private def swap56 : Equiv.Perm (Fin 11) := Equiv.swap 5 6

private theorem bAdj_swap23 : ∀ u v : Fin 11, bAdj (swap23 u) (swap23 v) ↔ bAdj u v := by decide
private theorem bAdj_swap78 : ∀ u v : Fin 11, bAdj (swap78 u) (swap78 v) ↔ bAdj u v := by decide
private theorem bAdj_swap56 : ∀ u v : Fin 11, bAdj (swap56 u) (swap56 v) ↔ bAdj u v := by decide

theorem HasBEmb.translate_zero {Γ : Type*} [AddCommGroup Γ] (h : HasBEmb Γ) :
    ∃ (S : Set Γ) (label : Fin 11 → Γ),
      label 0 = 0 ∧
      (0 : Γ) ∉ S ∧
      (∀ s : Γ, s ∈ S ↔ -s ∈ S) ∧
      Function.Injective label ∧
      ∀ u v : Fin 11, u ≠ v → (bAdj u v ↔ label u - label v ∈ S) := by
  rcases h with ⟨S, label, h0, hSym, hInj, hAdj⟩
  refine ⟨S, fun u => label u - label 0, sub_self _, h0, hSym, ?_, ?_⟩
  · intro u v huv; exact hInj (sub_left_inj.mp huv)
  · intro u v huv
    rw [sub_sub_sub_cancel_right]
    exact hAdj u v huv

theorem HasBEmb.no_emb_of_all_l2 {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {n : Nat} (gc : GroupCode Γ n) (hcard : Fintype.card Γ = n)
    (l1 : Nat)
    (hcheck : ∀ x : Nat, 1 ≤ x → x < n →
      ∃ lo hi, lo ≤ x ∧ x < hi ∧ hi ≤ n ∧ s2 n (n - 9) gc.sub gc.neg l1 lo hi = false)
    (S : Set Γ) (label : Fin 11 → Γ)
    (hl0 : label 0 = 0)
    (hl1 : (gc.toFin (label 1)).val = l1)
    (h0 : (0 : Γ) ∉ S) (hSym : ∀ s : Γ, s ∈ S ↔ -s ∈ S)
    (hInj : Function.Injective label)
    (hAdj : ∀ u v : Fin 11, u ≠ v → (bAdj u v ↔ label u - label v ∈ S)) : False := by
  classical
  let p23 : Equiv.Perm (Fin 11) :=
    if (gc.toFin (label 2)).val < (gc.toFin (label 3)).val then 1 else swap23
  let p78 : Equiv.Perm (Fin 11) :=
    if (gc.toFin (label 7)).val < (gc.toFin (label 8)).val then 1 else swap78
  let p56 : Equiv.Perm (Fin 11) :=
    if (gc.toFin (label 5)).val < (gc.toFin (label 6)).val then 1 else swap56
  let perm : Equiv.Perm (Fin 11) := p23 * p78 * p56
  have hperm_adj : ∀ u v : Fin 11, bAdj (perm u) (perm v) ↔ bAdj u v := by
    intro u v
    have h1 : ∀ a b, bAdj (p23 a) (p23 b) ↔ bAdj a b := by
      intro a b; dsimp [p23]; split_ifs
      · rfl
      · exact bAdj_swap23 a b
    have h2 : ∀ a b, bAdj (p78 a) (p78 b) ↔ bAdj a b := by
      intro a b; dsimp [p78]; split_ifs
      · rfl
      · exact bAdj_swap78 a b
    have h3 : ∀ a b, bAdj (p56 a) (p56 b) ↔ bAdj a b := by
      intro a b; dsimp [p56]; split_ifs
      · rfl
      · exact bAdj_swap56 a b
    simp only [perm, Equiv.Perm.mul_apply, h1, h2, h3]
  let label' : Fin 11 → Γ := label ∘ perm
  have hInj' : Function.Injective label' := hInj.comp perm.injective
  have hAdj' : ∀ u v : Fin 11, u ≠ v → (bAdj u v ↔ label' u - label' v ∈ S) := by
    intro u v huv
    rw [← hperm_adj u v]
    exact hAdj (perm u) (perm v) (fun h => huv (perm.injective h))
  have hp0 : perm 0 = 0 := by
    dsimp [perm, p23, p78, p56, swap23, swap78, swap56]; split_ifs <;> decide
  have hp1 : perm 1 = 1 := by
    dsimp [perm, p23, p78, p56, swap23, swap78, swap56]; split_ifs <;> decide
  have hl0' : label' 0 = 0 := by simp [label', hp0, hl0]
  have hl1' : (gc.toFin (label' 1)).val = l1 := by simp [label', hp1, hl1]
  have hl23' : (gc.toFin (label' 2)).val < (gc.toFin (label' 3)).val := by
    have hne : (gc.toFin (label 2)).val ≠ (gc.toFin (label 3)).val := by
      intro h; exact absurd (hInj (gc.toFin.injective (Fin.ext h))) (by decide)
    have h2 : perm 2 = p23 2 := by
      have h56 : p56 2 = 2 := by dsimp [p56, swap56]; split_ifs <;> decide
      have h78 : p78 2 = 2 := by dsimp [p78, swap78]; split_ifs <;> decide
      simp [perm, h56, h78]
    have h3 : perm 3 = p23 3 := by
      have h56 : p56 3 = 3 := by dsimp [p56, swap56]; split_ifs <;> decide
      have h78 : p78 3 = 3 := by dsimp [p78, swap78]; split_ifs <;> decide
      simp [perm, h56, h78]
    simp only [label', Function.comp_apply, h2, h3, p23]
    split_ifs with hlt
    · exact hlt
    · simp only [swap23, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
  have hl78' : (gc.toFin (label' 7)).val < (gc.toFin (label' 8)).val := by
    have hne : (gc.toFin (label 7)).val ≠ (gc.toFin (label 8)).val := by
      intro h; exact absurd (hInj (gc.toFin.injective (Fin.ext h))) (by decide)
    have h7 : perm 7 = p78 7 := by
      have h56 : p56 7 = 7 := by dsimp [p56, swap56]; split_ifs <;> decide
      have h23 : ∀ x : Fin 11, (x = 7 ∨ x = 8) → p23 x = x := by
        intro x hx; dsimp [p23, swap23]; split_ifs <;> rcases hx with rfl | rfl <;> decide
      have h78m : p78 7 = 7 ∨ p78 7 = 8 := by dsimp [p78, swap78]; split_ifs <;> decide
      simp [perm, h56, h23 _ h78m]
    have h8 : perm 8 = p78 8 := by
      have h56 : p56 8 = 8 := by dsimp [p56, swap56]; split_ifs <;> decide
      have h23 : ∀ x : Fin 11, (x = 7 ∨ x = 8) → p23 x = x := by
        intro x hx; dsimp [p23, swap23]; split_ifs <;> rcases hx with rfl | rfl <;> decide
      have h78m : p78 8 = 7 ∨ p78 8 = 8 := by dsimp [p78, swap78]; split_ifs <;> decide
      simp [perm, h56, h23 _ h78m]
    simp only [label', Function.comp_apply, h7, h8, p78]
    split_ifs with hlt
    · exact hlt
    · simp only [swap78, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
  have hl56' : (gc.toFin (label' 5)).val < (gc.toFin (label' 6)).val := by
    have hne : (gc.toFin (label 5)).val ≠ (gc.toFin (label 6)).val := by
      intro h; exact absurd (hInj (gc.toFin.injective (Fin.ext h))) (by decide)
    have hfix : ∀ x : Fin 11, (x = 5 ∨ x = 6) → p23 (p78 x) = x := by
      intro x hx
      have h78 : p78 x = x := by dsimp [p78, swap78]; split_ifs <;> rcases hx with rfl | rfl <;> decide
      rw [h78]; dsimp [p23, swap23]; split_ifs <;> rcases hx with rfl | rfl <;> decide
    have h5 : perm 5 = p56 5 := by
      have hm : p56 5 = 5 ∨ p56 5 = 6 := by dsimp [p56, swap56]; split_ifs <;> decide
      simp [perm, hfix _ hm]
    have h6 : perm 6 = p56 6 := by
      have hm : p56 6 = 5 ∨ p56 6 = 6 := by dsimp [p56, swap56]; split_ifs <;> decide
      simp [perm, hfix _ hm]
    simp only [label', Function.comp_apply, h5, h6, p56]
    split_ifs with hlt
    · exact hlt
    · simp only [swap56, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
  have hCardS : (Finset.univ.filter (fun g : Γ => g ∈ S)).card ≤ n - 9 := by
    rw [← hcard]
    exact card_S_le_sub_nine S label' h0 hInj' hAdj'
  have hl2_pos : 1 ≤ (gc.toFin (label' 2)).val := by
    have hne : label' 2 ≠ 0 := by rw [← hl0']; exact fun h => absurd (hInj' h) (by decide)
    have hv : (gc.toFin (label' 2)).val ≠ 0 := fun h => hne (gc.toFin.injective (Fin.ext (h.trans gc.toFin_zero.symm)))
    omega
  obtain ⟨lo, hi, hlo, hhi, hhi_le, hs2⟩ := hcheck (gc.toFin (label' 2)).val hl2_pos (gc.toFin (label' 2)).isLt
  exact s2_false_contradiction gc S label' h0 hSym hInj' hAdj' hCardS hl0' hl1' hlo hhi hhi_le hl23' hl78' hl56' hs2

-- Variant for Z2^4 where label 1 = 1 and label 2 = 2 are fixed (so l2 < l3 is automatic!)
theorem HasBEmb.no_emb_fixed_1_2 {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {n : Nat} (gc : GroupCode Γ n) (hcard : Fintype.card Γ = n)
    (hs2 : s2 n (n - 9) gc.sub gc.neg 1 2 3 = false)
    (S : Set Γ) (label : Fin 11 → Γ)
    (hl0 : label 0 = 0)
    (hl1 : (gc.toFin (label 1)).val = 1)
    (hl2 : (gc.toFin (label 2)).val = 2)
    (h0 : (0 : Γ) ∉ S) (hSym : ∀ s : Γ, s ∈ S ↔ -s ∈ S)
    (hInj : Function.Injective label)
    (hAdj : ∀ u v : Fin 11, u ≠ v → (bAdj u v ↔ label u - label v ∈ S)) : False := by
  classical
  let p78 : Equiv.Perm (Fin 11) :=
    if (gc.toFin (label 7)).val < (gc.toFin (label 8)).val then 1 else swap78
  let p56 : Equiv.Perm (Fin 11) :=
    if (gc.toFin (label 5)).val < (gc.toFin (label 6)).val then 1 else swap56
  let perm : Equiv.Perm (Fin 11) := p78 * p56
  have hperm_adj : ∀ u v : Fin 11, bAdj (perm u) (perm v) ↔ bAdj u v := by
    intro u v
    have h2 : ∀ a b, bAdj (p78 a) (p78 b) ↔ bAdj a b := by
      intro a b; dsimp [p78]; split_ifs
      · rfl
      · exact bAdj_swap78 a b
    have h3 : ∀ a b, bAdj (p56 a) (p56 b) ↔ bAdj a b := by
      intro a b; dsimp [p56]; split_ifs
      · rfl
      · exact bAdj_swap56 a b
    simp only [perm, Equiv.Perm.mul_apply, h2, h3]
  let label' : Fin 11 → Γ := label ∘ perm
  have hInj' : Function.Injective label' := hInj.comp perm.injective
  have hAdj' : ∀ u v : Fin 11, u ≠ v → (bAdj u v ↔ label' u - label' v ∈ S) := by
    intro u v huv
    rw [← hperm_adj u v]
    exact hAdj (perm u) (perm v) (fun h => huv (perm.injective h))
  have hp0 : perm 0 = 0 := by dsimp [perm, p78, p56, swap78, swap56]; split_ifs <;> decide
  have hp1 : perm 1 = 1 := by dsimp [perm, p78, p56, swap78, swap56]; split_ifs <;> decide
  have hp2 : perm 2 = 2 := by dsimp [perm, p78, p56, swap78, swap56]; split_ifs <;> decide
  have hl0' : label' 0 = 0 := by simp [label', hp0, hl0]
  have hl1' : (gc.toFin (label' 1)).val = 1 := by simp [label', hp1, hl1]
  have hl2' : (gc.toFin (label' 2)).val = 2 := by simp [label', hp2, hl2]
  have hl23' : (gc.toFin (label' 2)).val < (gc.toFin (label' 3)).val := by
    have h30 : (gc.toFin (label' 3)).val ≠ 0 := by
      intro h; exact absurd (hInj' (gc.toFin.injective (Fin.ext (h.trans (by rw [hl0', gc.toFin_zero]))))) (by decide)
    have h31 : (gc.toFin (label' 3)).val ≠ 1 := by
      intro h; exact absurd (hInj' (gc.toFin.injective (Fin.ext (h.trans hl1'.symm)))) (by decide)
    have h32 : (gc.toFin (label' 3)).val ≠ 2 := by
      intro h; exact absurd (hInj' (gc.toFin.injective (Fin.ext (h.trans hl2'.symm)))) (by decide)
    omega
  have hl78' : (gc.toFin (label' 7)).val < (gc.toFin (label' 8)).val := by
    have hne : (gc.toFin (label 7)).val ≠ (gc.toFin (label 8)).val := by
      intro h; exact absurd (hInj (gc.toFin.injective (Fin.ext h))) (by decide)
    have h7 : perm 7 = p78 7 := by
      have h56 : p56 7 = 7 := by dsimp [p56, swap56]; split_ifs <;> decide
      simp [perm, h56]
    have h8 : perm 8 = p78 8 := by
      have h56 : p56 8 = 8 := by dsimp [p56, swap56]; split_ifs <;> decide
      simp [perm, h56]
    simp only [label', Function.comp_apply, h7, h8, p78]
    split_ifs with hlt
    · exact hlt
    · simp only [swap78, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
  have hl56' : (gc.toFin (label' 5)).val < (gc.toFin (label' 6)).val := by
    have hne : (gc.toFin (label 5)).val ≠ (gc.toFin (label 6)).val := by
      intro h; exact absurd (hInj (gc.toFin.injective (Fin.ext h))) (by decide)
    have hfix : ∀ x : Fin 11, (x = 5 ∨ x = 6) → p78 x = x := by
      intro x hx; dsimp [p78, swap78]; split_ifs <;> rcases hx with rfl | rfl <;> decide
    have h5 : perm 5 = p56 5 := by
      have hm : p56 5 = 5 ∨ p56 5 = 6 := by dsimp [p56, swap56]; split_ifs <;> decide
      simp [perm, hfix _ hm]
    have h6 : perm 6 = p56 6 := by
      have hm : p56 6 = 5 ∨ p56 6 = 6 := by dsimp [p56, swap56]; split_ifs <;> decide
      simp [perm, hfix _ hm]
    simp only [label', Function.comp_apply, h5, h6, p56]
    split_ifs with hlt
    · exact hlt
    · simp only [swap56, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
  have hCardS : (Finset.univ.filter (fun g : Γ => g ∈ S)).card ≤ n - 9 := by
    rw [← hcard]; exact card_S_le_sub_nine S label' h0 hInj' hAdj'
  have h3_le : 3 ≤ n := by
    have := (gc.toFin (label' 2)).isLt; omega
  exact s2_false_contradiction gc S label' h0 hSym hInj' hAdj' hCardS hl0' hl1' (by omega) (by omega) h3_le hl23' hl78' hl56' hs2

-- Concrete GroupCodes
def gcZMod (n : Nat) (hn : n ≤ 19) [NeZero n] : GroupCode (ZMod n) n where
  hn := hn
  toFin :=
    { toFun := fun a => ⟨a.val, a.val_lt⟩
      invFun := fun k => (k.val : ZMod n)
      left_inv := fun a => ZMod.natCast_zmod_val a
      right_inv := fun k => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]) }
  toFin_zero := by simp
  sub := fun a b => (a + n - b) % n
  neg := fun a => (n - a) % n
  sub_spec := by
    intro a b
    have ha : a.val < n := a.val_lt
    have hb : b.val < n := b.val_lt
    have hsub : (a - b).val = (a.val + n - b.val) % n := by
      have h1 : (a - b : ZMod n) = ((a.val + n - b.val : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
      rw [h1, ZMod.val_natCast]
    exact hsub.symm
  neg_spec := by
    intro a
    have ha : a.val < n := a.val_lt
    have hneg : (-a).val = (n - a.val) % n := by
      have h1 : (-a : ZMod n) = ((n - a.val : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (le_of_lt ha), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      rw [h1, ZMod.val_natCast]
    exact hneg.symm

def gcProd2 (m1 m2 : Nat) [NeZero m1] [NeZero m2] (hn : m1 * m2 ≤ 19) :
    GroupCode (ZMod m1 × ZMod m2) (m1 * m2) where
  hn := hn
  toFin :=
    { toFun := fun p => ⟨p.1.val * m2 + p.2.val, by
        have h1 := p.1.val_lt; have h2 := p.2.val_lt
        have hm2 : 0 < m2 := NeZero.pos m2
        nlinarith⟩
      invFun := fun k => ((k.val / m2 : ℕ), (k.val % m2 : ℕ))
      left_inv := by
        rintro ⟨a, b⟩
        have hb := b.val_lt
        have hm2 : 0 < m2 := NeZero.pos m2
        have hd : (a.val * m2 + b.val) / m2 = a.val := by
          rw [add_comm, Nat.add_mul_div_right _ _ hm2, Nat.div_eq_of_lt hb, zero_add]
        have hm : (a.val * m2 + b.val) % m2 = b.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
        exact Prod.ext (by simp [hd, ZMod.natCast_zmod_val]) (by simp [hm, ZMod.natCast_zmod_val])
      right_inv := by
        intro k
        ext
        have hm2 : 0 < m2 := NeZero.pos m2
        have hk : k.val / m2 < m1 := by
          rw [Nat.div_lt_iff_lt_mul hm2]; exact k.isLt
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (Nat.mod_lt k.val hm2),
              Nat.div_add_mod'] }
  toFin_zero := by simp
  sub := fun x y => ((x / m2 + m1 - y / m2) % m1) * m2 + ((x % m2 + m2 - y % m2) % m2)
  neg := fun x => ((m1 - x / m2) % m1) * m2 + ((m2 - x % m2) % m2)
  sub_spec := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    have hm2 : 0 < m2 := NeZero.pos m2
    have ha1 := a1.val_lt; have hb1 := b1.val_lt
    have ha2 := a2.val_lt; have hb2 := b2.val_lt
    have hd1 : (a1.val * m2 + b1.val) / m2 = a1.val := by
      rw [add_comm, Nat.add_mul_div_right _ _ hm2, Nat.div_eq_of_lt hb1, zero_add]
    have hm1' : (a1.val * m2 + b1.val) % m2 = b1.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb1]
    have hd2 : (a2.val * m2 + b2.val) / m2 = a2.val := by
      rw [add_comm, Nat.add_mul_div_right _ _ hm2, Nat.div_eq_of_lt hb2, zero_add]
    have hm2' : (a2.val * m2 + b2.val) % m2 = b2.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb2]
    change (((a1.val * m2 + b1.val) / m2 + m1 - (a2.val * m2 + b2.val) / m2) % m1) * m2 +
      (((a1.val * m2 + b1.val) % m2 + m2 - (a2.val * m2 + b2.val) % m2) % m2) =
      (a1 - a2).val * m2 + (b1 - b2).val
    rw [hd1, hd2, hm1', hm2']
    have hs1 : (a1 - a2).val = (a1.val + m1 - a2.val) % m1 := by
      have h : (a1 - a2 : ZMod m1) = ((a1.val + m1 - a2.val : ℕ) : ZMod m1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
      rw [h, ZMod.val_natCast]
    have hs2 : (b1 - b2).val = (b1.val + m2 - b2.val) % m2 := by
      have h : (b1 - b2 : ZMod m2) = ((b1.val + m2 - b2.val : ℕ) : ZMod m2) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
      rw [h, ZMod.val_natCast]
    rw [hs1, hs2]
  neg_spec := by
    rintro ⟨a, b⟩
    have hm2 : 0 < m2 := NeZero.pos m2
    have ha := a.val_lt; have hb := b.val_lt
    have hd : (a.val * m2 + b.val) / m2 = a.val := by
      rw [add_comm, Nat.add_mul_div_right _ _ hm2, Nat.div_eq_of_lt hb, zero_add]
    have hm : (a.val * m2 + b.val) % m2 = b.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]
    change ((m1 - (a.val * m2 + b.val) / m2) % m1) * m2 + ((m2 - (a.val * m2 + b.val) % m2) % m2) =
      (-a).val * m2 + (-b).val
    rw [hd, hm]
    have hn1 : (-a).val = (m1 - a.val) % m1 := by
      have h : (-a : ZMod m1) = ((m1 - a.val : ℕ) : ZMod m1) := by
        rw [Nat.cast_sub (le_of_lt ha), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      rw [h, ZMod.val_natCast]
    have hn2 : (-b).val = (m2 - b.val) % m2 := by
      have h : (-b : ZMod m2) = ((m2 - b.val : ℕ) : ZMod m2) := by
        rw [Nat.cast_sub (le_of_lt hb), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      rw [h, ZMod.val_natCast]
    rw [hn1, hn2]

def gc422 : GroupCode (ZMod 4 × ZMod 2 × ZMod 2) 16 where
  hn := by omega
  toFin :=
    { toFun := fun p => ⟨p.1.val * 4 + p.2.1.val * 2 + p.2.2.val, by
        have := p.1.val_lt; have := p.2.1.val_lt; have := p.2.2.val_lt; omega⟩
      invFun := fun k => ((k.val / 4 : ℕ), ((k.val / 2) % 2 : ℕ), (k.val % 2 : ℕ))
      left_inv := by
        rintro ⟨a, b, c⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
      right_inv := by
        intro k; fin_cases k <;> decide }
  toFin_zero := by decide
  sub := fun x y => ((x / 4 + 4 - y / 4) % 4) * 4 + (((x / 2) % 2 + (y / 2) % 2) % 2) * 2 + ((x % 2 + y % 2) % 2)
  neg := fun x => ((4 - x / 4) % 4) * 4 + ((x / 2) % 2) * 2 + (x % 2)
  sub_spec := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;> decide
  neg_spec := by
    rintro ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

def gc2222 : GroupCode (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) 16 where
  hn := by omega
  toFin :=
    { toFun := fun p => ⟨p.1.val * 8 + p.2.1.val * 4 + p.2.2.1.val * 2 + p.2.2.2.val, by
        have := p.1.val_lt; have := p.2.1.val_lt; have := p.2.2.1.val_lt; have := p.2.2.2.val_lt; omega⟩
      invFun := fun k => ((k.val / 8 : ℕ), ((k.val / 4) % 2 : ℕ), ((k.val / 2) % 2 : ℕ), (k.val % 2 : ℕ))
      left_inv := by
        rintro ⟨a, b, c, d⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
      right_inv := by
        intro k; fin_cases k <;> decide }
  toFin_zero := by decide
  sub := fun x y => ((x / 8 + y / 8) % 2) * 8 + (((x / 4) % 2 + (y / 4) % 2) % 2) * 4 +
    (((x / 2) % 2 + (y / 2) % 2) % 2) * 2 + ((x % 2 + y % 2) % 2)
  neg := fun x => x
  sub_spec := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;> fin_cases d1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;> fin_cases d2 <;> decide
  neg_spec := by
    rintro ⟨a, b, c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private def mulZMod {n : Nat} (u v : ZMod n) (huv : u * v = 1) : ZMod n ≃+ ZMod n where
  toFun x := u * x
  invFun x := v * x
  left_inv x := by dsimp only; rw [← mul_assoc, mul_comm v u, huv, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, huv, one_mul]
  map_add' x y := mul_add u x y

theorem orbit_zmod_prime (p : Nat) [Fact p.Prime] (x : ZMod p) (hx : x ≠ 0) :
    ∃ e : ZMod p ≃+ ZMod p, e x = 1 :=
  ⟨mulZMod x⁻¹ x (inv_mul_cancel₀ hx), inv_mul_cancel₀ hx⟩

theorem orbit_z16 (x : ZMod 16) (hx : x ≠ 0) :
    ∃ e : ZMod 16 ≃+ ZMod 16, (e x).val ∈ ([1, 2, 4, 8] : List Nat) := by
  fin_cases x
  · exact absurd rfl hx
  · exact ⟨mulZMod 1 1 rfl, by decide⟩
  · exact ⟨mulZMod 1 1 rfl, by decide⟩
  · exact ⟨mulZMod 11 3 rfl, by decide⟩
  · exact ⟨mulZMod 1 1 rfl, by decide⟩
  · exact ⟨mulZMod 13 5 rfl, by decide⟩
  · exact ⟨mulZMod 11 3 rfl, by decide⟩
  · exact ⟨mulZMod 7 7 rfl, by decide⟩
  · exact ⟨mulZMod 1 1 rfl, by decide⟩
  · exact ⟨mulZMod 9 9 rfl, by decide⟩
  · exact ⟨mulZMod 13 5 rfl, by decide⟩
  · exact ⟨mulZMod 3 11 rfl, by decide⟩
  · exact ⟨mulZMod 11 3 rfl, by decide⟩
  · exact ⟨mulZMod 5 13 rfl, by decide⟩
  · exact ⟨mulZMod 7 7 rfl, by decide⟩
  · exact ⟨mulZMod 15 15 rfl, by decide⟩

theorem orbit_z18 (x : ZMod 18) (hx : x ≠ 0) :
    ∃ e : ZMod 18 ≃+ ZMod 18, (e x).val ∈ ([1, 2, 3, 6, 9] : List Nat) := by
  fin_cases x
  · exact absurd rfl hx
  · exact ⟨mulZMod 1 1 rfl, by decide⟩
  · exact ⟨mulZMod 1 1 rfl, by decide⟩
  · exact ⟨mulZMod 1 1 rfl, by decide⟩
  · exact ⟨mulZMod 5 11 rfl, by decide⟩
  · exact ⟨mulZMod 11 5 rfl, by decide⟩
  · exact ⟨mulZMod 1 1 rfl, by decide⟩
  · exact ⟨mulZMod 13 7 rfl, by decide⟩
  · exact ⟨mulZMod 7 13 rfl, by decide⟩
  · exact ⟨mulZMod 1 1 rfl, by decide⟩
  · exact ⟨mulZMod 11 5 rfl, by decide⟩
  · exact ⟨mulZMod 5 11 rfl, by decide⟩
  · exact ⟨mulZMod 17 17 rfl, by decide⟩
  · exact ⟨mulZMod 7 13 rfl, by decide⟩
  · exact ⟨mulZMod 13 7 rfl, by decide⟩
  · exact ⟨mulZMod 17 17 rfl, by decide⟩
  · exact ⟨mulZMod 17 17 rfl, by decide⟩
  · exact ⟨mulZMod 17 17 rfl, by decide⟩

private def mat2Equiv {m : Nat} (a b c d inv : ZMod m) (hinv : (a * d - b * c) * inv = 1) :
    (ZMod m × ZMod m) ≃+ (ZMod m × ZMod m) where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  invFun p := (inv * (d * p.1 - b * p.2), inv * (-c * p.1 + a * p.2))
  left_inv := by
    rintro ⟨x, y⟩
    exact Prod.ext
      (by simp only []; linear_combination x * hinv)
      (by simp only []; linear_combination y * hinv)
  right_inv := by
    rintro ⟨x, y⟩
    exact Prod.ext
      (by simp only []; linear_combination x * hinv)
      (by simp only []; linear_combination y * hinv)
  map_add' := by rintro ⟨x1, y1⟩ ⟨x2, y2⟩; exact Prod.ext (by dsimp only [Prod.fst_add, Prod.snd_add]; ring) (by dsimp only [Prod.fst_add, Prod.snd_add]; ring)

theorem orbit_z44 (x : ZMod 4 × ZMod 4) (hx : x ≠ 0) :
    ∃ e : (ZMod 4 × ZMod 4) ≃+ (ZMod 4 × ZMod 4),
      ((gcProd2 4 4 (by omega)).toFin (e x)).val ∈ ([4, 8] : List Nat) := by
  rcases x with ⟨x1, x2⟩
  fin_cases x1 <;> fin_cases x2
  · exact absurd rfl hx
  · exact ⟨mat2Equiv 0 1 1 0 3 rfl, by decide⟩ -- (0,1) -> (1,0)=4
  · exact ⟨mat2Equiv 0 1 1 0 3 rfl, by decide⟩ -- (0,2) -> (2,0)=8
  · exact ⟨mat2Equiv 0 3 1 0 1 rfl, by decide⟩ -- (0,3) -> (1,0)=4
  · exact ⟨AddEquiv.refl _, by decide⟩ -- (1,0) -> 4
  · exact ⟨mat2Equiv 1 0 3 1 1 rfl, by decide⟩ -- (1,1) -> (1,0)=4
  · exact ⟨mat2Equiv 1 0 2 1 1 rfl, by decide⟩ -- (1,2) -> (1,0)=4
  · exact ⟨mat2Equiv 1 0 1 1 1 rfl, by decide⟩ -- (1,3) -> (1,0)=4
  · exact ⟨AddEquiv.refl _, by decide⟩ -- (2,0) -> 8
  · exact ⟨mat2Equiv 0 1 1 2 3 rfl, by decide⟩ -- (2,1) -> (1,0)=4
  · exact ⟨mat2Equiv 1 0 1 1 1 rfl, by decide⟩ -- (2,2) -> (2,0)=8
  · exact ⟨mat2Equiv 0 3 1 2 1 rfl, by decide⟩ -- (2,3) -> (1,0)=4
  · exact ⟨mat2Equiv 3 0 0 1 3 rfl, by decide⟩ -- (3,0) -> (1,0)=4
  · exact ⟨mat2Equiv 3 0 1 1 3 rfl, by decide⟩ -- (3,1) -> (1,0)=4
  · exact ⟨mat2Equiv 3 0 2 1 3 rfl, by decide⟩ -- (3,2) -> (1,0)=4
  · exact ⟨mat2Equiv 3 0 3 1 3 rfl, by decide⟩ -- (3,3) -> (1,0)=4

private def z82Auto (u : ZMod 8) (v : ZMod 8) (huv : u * v = 1) (k : ZMod 2) (m : ZMod 2) :
    (ZMod 8 × ZMod 2) ≃+ (ZMod 8 × ZMod 2) :=
  let cast82 : ZMod 8 →+ ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2)
  let e1 : (ZMod 8 × ZMod 2) ≃+ (ZMod 8 × ZMod 2) :=
    { toFun := fun p => (u * p.1, p.2)
      invFun := fun p => (v * p.1, p.2)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp [← mul_assoc, mul_comm v u, huv]
      right_inv := fun ⟨a, b⟩ => by ext <;> simp [← mul_assoc, huv]
      map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by ext <;> simp [mul_add] }
  let e2 : (ZMod 8 × ZMod 2) ≃+ (ZMod 8 × ZMod 2) :=
    { toFun := fun p => (p.1, p.2 + m * cast82 p.1)
      invFun := fun p => (p.1, p.2 - m * cast82 p.1)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp
      map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
        refine Prod.ext rfl ?_
        dsimp only [Prod.fst_add, Prod.snd_add]
        rw [map_add, mul_add]; ring }
  let lift28 : ZMod 2 →+ ZMod 8 :=
    { toFun := fun b => if b = 0 then 0 else 4
      map_zero' := rfl
      map_add' := fun a b => by fin_cases a <;> fin_cases b <;> decide }
  let e3 : (ZMod 8 × ZMod 2) ≃+ (ZMod 8 × ZMod 2) :=
    { toFun := fun p => (p.1 + (if k = 0 then 0 else lift28 p.2), p.2)
      invFun := fun p => (p.1 - (if k = 0 then 0 else lift28 p.2), p.2)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp
      map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
        refine Prod.ext ?_ rfl
        split_ifs <;> simp [lift28.map_add]; ring }
  (e1.trans e2).trans e3

theorem orbit_z82 (x : ZMod 8 × ZMod 2) (hx : x ≠ 0) :
    ∃ e : (ZMod 8 × ZMod 2) ≃+ (ZMod 8 × ZMod 2),
      ((gcProd2 8 2 (by omega)).toFin (e x)).val ∈ ([1, 2, 4, 5, 8, 9] : List Nat) := by
  rcases x with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exact absurd rfl hx
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨z82Auto 1 1 rfl 0 1, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨z82Auto 3 3 rfl 0 0, by decide⟩
  · exact ⟨z82Auto 3 3 rfl 0 1, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨z82Auto 5 5 rfl 0 0, by decide⟩
  · exact ⟨z82Auto 5 5 rfl 0 1, by decide⟩
  · exact ⟨z82Auto 3 3 rfl 0 0, by decide⟩
  · exact ⟨z82Auto 3 3 rfl 0 0, by decide⟩
  · exact ⟨z82Auto 7 7 rfl 0 0, by decide⟩
  · exact ⟨z82Auto 7 7 rfl 0 1, by decide⟩

private def z63Auto (u : ZMod 6) (v : ZMod 6) (huv : u * v = 1) (m : ZMod 3) (k : ZMod 3) :
    (ZMod 6 × ZMod 3) ≃+ (ZMod 6 × ZMod 3) :=
  let cast63 : ZMod 6 →+ ZMod 3 := ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)
  let lift36 : ZMod 3 →+ ZMod 6 :=
    { toFun := fun b => 2 * (b.val : ZMod 6)
      map_zero' := by decide
      map_add' := fun a b => by fin_cases a <;> fin_cases b <;> decide }
  let e1 : (ZMod 6 × ZMod 3) ≃+ (ZMod 6 × ZMod 3) :=
    { toFun := fun p => (u * p.1, p.2)
      invFun := fun p => (v * p.1, p.2)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp [← mul_assoc, mul_comm v u, huv]
      right_inv := fun ⟨a, b⟩ => by ext <;> simp [← mul_assoc, huv]
      map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by ext <;> simp [mul_add] }
  let e2 : (ZMod 6 × ZMod 3) ≃+ (ZMod 6 × ZMod 3) :=
    { toFun := fun p => (p.1, p.2 + m * cast63 p.1)
      invFun := fun p => (p.1, p.2 - m * cast63 p.1)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp
      map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
        refine Prod.ext rfl ?_
        dsimp only [Prod.fst_add, Prod.snd_add]
        rw [map_add, mul_add]; ring }
  let e3 : (ZMod 6 × ZMod 3) ≃+ (ZMod 6 × ZMod 3) :=
    { toFun := fun p => (p.1 + lift36 (k * p.2), p.2)
      invFun := fun p => (p.1 - lift36 (k * p.2), p.2)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp
      map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
        refine Prod.ext ?_ rfl
        dsimp only [Prod.fst_add, Prod.snd_add]
        rw [mul_add, lift36.map_add]; ring }
  (e1.trans e2).trans e3

private def z63Neg2 : (ZMod 6 × ZMod 3) ≃+ (ZMod 6 × ZMod 3) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv := fun ⟨a, b⟩ => by ext <;> simp
  right_inv := fun ⟨a, b⟩ => by ext <;> simp
  map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext rfl (by dsimp only [Prod.snd_add]; ring)

theorem orbit_z63 (x : ZMod 6 × ZMod 3) (hx : x ≠ 0) :
    ∃ e : (ZMod 6 × ZMod 3) ≃+ (ZMod 6 × ZMod 3),
      ((gcProd2 6 3 (by omega)).toFin (e x)).val ∈ ([1, 3, 6, 9] : List Nat) := by
  rcases x with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exact absurd rfl hx
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨z63Neg2, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨z63Auto 1 1 rfl 2 0, by decide⟩
  · exact ⟨z63Auto 1 1 rfl 1 0, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨z63Auto 1 1 rfl 1 0, by decide⟩
  · exact ⟨z63Auto 1 1 rfl 2 0, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨(z63Auto 1 1 rfl 0 2).trans (z63Auto 1 1 rfl 2 0), by decide⟩
  · exact ⟨(z63Auto 1 1 rfl 0 1).trans (z63Auto 1 1 rfl 1 0), by decide⟩
  · exact ⟨z63Auto 5 5 rfl 0 0, by decide⟩
  · exact ⟨z63Auto 5 5 rfl 1 0, by decide⟩
  · exact ⟨z63Auto 5 5 rfl 2 0, by decide⟩
  · exact ⟨z63Auto 5 5 rfl 0 0, by decide⟩
  · exact ⟨z63Auto 5 5 rfl 2 0, by decide⟩
  · exact ⟨z63Auto 5 5 rfl 1 0, by decide⟩

private def z422SwapBC : (ZMod 4 × ZMod 2 × ZMod 2) ≃+ (ZMod 4 × ZMod 2 × ZMod 2) where
  toFun p := (p.1, p.2.2, p.2.1)
  invFun p := (p.1, p.2.2, p.2.1)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl
  map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => rfl

private def z422ShearBC : (ZMod 4 × ZMod 2 × ZMod 2) ≃+ (ZMod 4 × ZMod 2 × ZMod 2) where
  toFun p := (p.1, p.2.1, p.2.2 + p.2.1)
  invFun p := (p.1, p.2.1, p.2.2 + p.2.1)
  left_inv := fun ⟨a, b, c⟩ => by ext <;> simp [add_assoc]; fin_cases b <;> decide
  right_inv := fun ⟨a, b, c⟩ => by ext <;> simp [add_assoc]; fin_cases b <;> decide
  map_add' := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ => by
    refine Prod.ext rfl (Prod.ext rfl ?_); dsimp only [Prod.fst_add, Prod.snd_add]; ring

private def z422Auto (u : ZMod 4) (huv : u * u = 1) (m1 m2 : ZMod 2) :
    (ZMod 4 × ZMod 2 × ZMod 2) ≃+ (ZMod 4 × ZMod 2 × ZMod 2) :=
  let cast42 : ZMod 4 →+ ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)
  { toFun := fun p => (u * p.1, p.2.1 + m1 * cast42 p.1, p.2.2 + m2 * cast42 p.1)
    invFun := fun p => (u * p.1, p.2.1 - m1 * cast42 (u * p.1), p.2.2 - m2 * cast42 (u * p.1))
    left_inv := fun ⟨a, b, c⟩ => by
      have ha : u * (u * a) = a := by rw [← mul_assoc, huv, one_mul]
      refine Prod.ext ha (Prod.ext (by simp [ha]) (by simp [ha]))
    right_inv := fun ⟨a, b, c⟩ => by
      have ha : u * (u * a) = a := by rw [← mul_assoc, huv, one_mul]
      refine Prod.ext ha (Prod.ext (by simp) (by simp))
    map_add' := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ => by
      refine Prod.ext (mul_add u a1 a2) (Prod.ext ?_ ?_)
      · dsimp only [Prod.fst_add, Prod.snd_add]; rw [map_add, mul_add]; ring
      · dsimp only [Prod.fst_add, Prod.snd_add]; rw [map_add, mul_add]; ring }

theorem orbit_z422 (x : ZMod 4 × ZMod 2 × ZMod 2) (hx : x ≠ 0) :
    ∃ e : (ZMod 4 × ZMod 2 × ZMod 2) ≃+ (ZMod 4 × ZMod 2 × ZMod 2),
      (gc422.toFin (e x)).val ∈ ([2, 4, 8, 10] : List Nat) := by
  rcases x with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c
  · exact absurd rfl hx
  · exact ⟨z422SwapBC, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨z422ShearBC, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨z422Auto 1 rfl 0 1, by decide⟩
  · exact ⟨z422Auto 1 rfl 1 0, by decide⟩
  · exact ⟨z422Auto 1 rfl 1 1, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨z422SwapBC, by decide⟩
  · exact ⟨AddEquiv.refl _, by decide⟩
  · exact ⟨z422ShearBC, by decide⟩
  · exact ⟨z422Auto 3 rfl 0 0, by decide⟩
  · exact ⟨z422Auto 3 rfl 0 1, by decide⟩
  · exact ⟨z422Auto 3 rfl 1 0, by decide⟩
  · exact ⟨z422Auto 3 rfl 1 1, by decide⟩

theorem orbit_z2222 (x y : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ∃ e : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2),
      (gc2222.toFin (e x)).val = 1 ∧ (gc2222.toFin (e y)).val = 2 := by
  let V := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2
  have hli : LinearIndependent (ZMod 2) ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
    have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have hg0 : g 0 = 0 ∨ g 0 = 1 := hz2 (g 0)
    have hg1 : g 1 = 0 ∨ g 1 = 1 := hz2 (g 1)
    rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1
    · fin_cases i <;> assumption
    · simp [h0, h1] at hsum; exact absurd hsum hy
    · simp [h0, h1] at hsum; exact absurd hsum hx
    · simp [h0, h1] at hsum
      have : x = y := by
        have h2 : x + y = 0 := hsum
        have hy2 : y + y = 0 := by
          rcases y with ⟨a, b, c, d⟩
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
        calc x = x + (y + y) := by rw [hy2, add_zero]
          _ = (x + y) + y := by rw [add_assoc]
          _ = y := by rw [h2, zero_add]
      exact absurd this hxy
  have hrank : Module.finrank (ZMod 2) V = 4 := by
    simp [V, Module.finrank_prod]
  let S0 : Set V := Set.range ![x, y]
  have hliS : LinearIndepOn (ZMod 2) id S0 := by
    have hinj : Function.Injective ![x, y] := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    let eqv := Equiv.ofInjective ![x, y] hinj
    have hcomp : LinearIndependent (ZMod 2) (![x, y] ∘ eqv.symm) :=
      hli.comp eqv.symm eqv.symm.injective
    have heq : (![x, y] ∘ eqv.symm : S0 → V) = Subtype.val := by
      funext ⟨v, hv⟩
      exact congrArg Subtype.val (eqv.apply_symm_apply ⟨v, hv⟩)
    rwa [heq] at hcomp
  let Bset := hliS.extend (Set.subset_univ S0)
  let b : Module.Basis Bset (ZMod 2) V := Module.Basis.extend hliS
  haveI : Fintype Bset := Fintype.ofFinite Bset
  have hcardB : Fintype.card Bset = 4 := by
    rw [← Module.finrank_eq_card_basis b, hrank]
  have hsubB : S0 ⊆ Bset := hliS.subset_extend (Set.subset_univ S0)
  have hxB : x ∈ Bset := hsubB ⟨0, rfl⟩
  have hyB : y ∈ Bset := hsubB ⟨1, rfl⟩
  have hneB : (⟨x, hxB⟩ : Bset) ≠ ⟨y, hyB⟩ := fun h => hxy (congrArg Subtype.val h)
  let e0 : Bset ≃ Fin 4 := Fintype.equivFinOfCardEq hcardB
  let p1 : Equiv.Perm (Fin 4) := Equiv.swap (e0 ⟨x, hxB⟩) 3
  let e1 : Bset ≃ Fin 4 := e0.trans p1
  have he1x : e1 ⟨x, hxB⟩ = 3 := by simp [e1, p1]
  have he1y_ne : e1 ⟨y, hyB⟩ ≠ 3 := fun h => hneB (e1.injective (he1x.trans h.symm))
  let p2 : Equiv.Perm (Fin 4) := Equiv.swap (e1 ⟨y, hyB⟩) 2
  let eB : Bset ≃ Fin 4 := e1.trans p2
  have heBx : eB ⟨x, hxB⟩ = 3 := by
    simp only [eB, Equiv.trans_apply, he1x, p2]
    rw [Equiv.swap_apply_of_ne_of_ne he1y_ne.symm (by decide)]
  have heBy : eB ⟨y, hyB⟩ = 2 := by simp [eB, p2]
  let stdV : V ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun v i => match i with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2
      invFun := fun f => (f 0, f 1, f 2, f 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by ext i; fin_cases i <;> rfl
      map_smul' := fun r ⟨_, _, _, _⟩ => by ext i; fin_cases i <;> rfl }
  let bStd : Module.Basis (Fin 4) (ZMod 2) V := (Pi.basisFun (ZMod 2) (Fin 4)).map stdV.symm
  let linEq : V ≃ₗ[ZMod 2] V := b.equiv bStd eB
  refine ⟨linEq.toAddEquiv, ?_, ?_⟩
  · have hfx : linEq x = bStd 3 := by
      have : x = b ⟨x, hxB⟩ := (Module.Basis.extend_apply_self hliS ⟨x, hxB⟩).symm
      rw [this, Module.Basis.equiv_apply, heBx]
    have hb3 : bStd 3 = (0, 0, 0, 1) := by
      simp [bStd, stdV, Pi.basisFun_apply]
    change (gc2222.toFin (linEq x)).val = 1
    rw [hfx, hb3]; decide
  · have hfy : linEq y = bStd 2 := by
      have : y = b ⟨y, hyB⟩ := (Module.Basis.extend_apply_self hliS ⟨y, hyB⟩).symm
      rw [this, Module.Basis.equiv_apply, heBy]
    have hb2 : bStd 2 = (0, 0, 1, 0) := by
      simp [bStd, stdV, Pi.basisFun_apply]
    change (gc2222.toFin (linEq y)).val = 2
    rw [hfy, hb2]; decide

-- Classification of finite abelian groups of order 16, 17, 18, 19
private def piEquiv1 {f : Fin 1 → Type*} [∀ i, AddCommGroup (f i)] :
    (∀ i : Fin 1, f i) ≃+ f 0 where
  toFun g := g 0
  invFun a i := (Fin.eq_zero i).symm ▸ a
  left_inv g := by funext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piEquiv2 {f : Fin 2 → Type*} [∀ i, AddCommGroup (f i)] :
    (∀ i : Fin 2, f i) ≃+ (f 0 × f 1) where
  toFun g := (g 0, g 1)
  invFun p i := match i with | 0 => p.1 | 1 => p.2
  left_inv g := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piEquiv3 {f : Fin 3 → Type*} [∀ i, AddCommGroup (f i)] :
    (∀ i : Fin 3, f i) ≃+ (f 0 × f 1 × f 2) where
  toFun g := (g 0, g 1, g 2)
  invFun p i := match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
  left_inv g := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def piEquiv4 {f : Fin 4 → Type*} [∀ i, AddCommGroup (f i)] :
    (∀ i : Fin 4, f i) ≃+ (f 0 × f 1 × f 2 × f 3) where
  toFun g := (g 0, g 1, g 2, g 3)
  invFun p i := match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | 3 => p.2.2.2
  left_inv g := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def zmodCastEquiv {a b : Nat} (h : a = b) : ZMod a ≃+ ZMod b := by
  subst h; exact AddEquiv.refl _

private def piCongrIdx {α β : Type} {f : β → Type} [∀ b, AddCommGroup (f b)] (e : α ≃ β) :
    (∀ b, f b) ≃+ (∀ a, f (e a)) :=
  { Equiv.piCongrLeft' f e.symm with
    toFun := fun g a => g (e a)
    map_add' := fun _ _ => rfl }

private def zmodCRT {a b : Nat} (h : Nat.Coprime a b) : (ZMod a × ZMod b) ≃+ ZMod (a * b) :=
  (ZMod.chineseRemainder h).symm.toAddEquiv

theorem classify_abelian_16_19 (Γ : Type) [AddCommGroup Γ] [Fintype Γ]
    (h16 : 16 ≤ Fintype.card Γ) (h20 : Fintype.card Γ < 20) :
    Nonempty (Γ ≃+ ZMod 16) ∨
    Nonempty (Γ ≃+ (ZMod 8 × ZMod 2)) ∨
    Nonempty (Γ ≃+ (ZMod 4 × ZMod 4)) ∨
    Nonempty (Γ ≃+ (ZMod 4 × ZMod 2 × ZMod 2)) ∨
    Nonempty (Γ ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) ∨
    Nonempty (Γ ≃+ ZMod 17) ∨
    Nonempty (Γ ≃+ ZMod 18) ∨
    Nonempty (Γ ≃+ (ZMod 6 × ZMod 3)) ∨
    Nonempty (Γ ≃+ ZMod 19) := by
  classical
  obtain ⟨ι, hFin, p, hp, e, ⟨iso0⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite Γ
  letI : Fintype ι := hFin
  let dsToPi : DirectSum ι (fun i => ZMod (p i ^ e i)) ≃+ ∀ i : ι, ZMod (p i ^ e i) :=
    { toFun := DFinsupp.equivFunOnFintype
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := DFinsupp.equivFunOnFintype.left_inv
      right_inv := DFinsupp.equivFunOnFintype.right_inv
      map_add' := fun x y => by funext i; exact DFinsupp.add_apply x y i }
  let iso1 : Γ ≃+ ∀ i : ι, ZMod (p i ^ e i) := iso0.trans dsToPi
  -- Restrict to indices with e i ≠ 0 (since ZMod (p i ^ 0) = ZMod 1 is trivial)
  let ι' := {i : ι // e i ≠ 0}
  let dropZero : (∀ i : ι, ZMod (p i ^ e i)) ≃+ (∀ i : ι', ZMod (p i.val ^ e i.val)) :=
    { toFun := fun f i => f i.val
      invFun := fun g i => if h : e i = 0 then 0 else g ⟨i, h⟩
      left_inv := fun f => by
        funext i
        by_cases h : e i = 0
        · simp only [h, ↓reduceDIte]
          have h1 : p i ^ e i = 1 := by rw [h, pow_zero]
          haveI : Subsingleton (ZMod (p i ^ e i)) := by rw [h1]; infer_instance
          exact Subsingleton.elim _ _
        · simp [h]
      right_inv := fun g => by funext ⟨i, hi⟩; simp [hi]
      map_add' := fun _ _ => rfl }
  let iso2 : Γ ≃+ ∀ i : ι', ZMod (p i.val ^ e i.val) := iso1.trans dropZero
  let q : ι' → Nat := fun i => p i.val ^ e i.val
  have hq_ge2 : ∀ i : ι', 2 ≤ q i := by
    intro ⟨i, hi⟩
    have hp2 : 2 ≤ p i := (hp i).two_le
    have he1 : 1 ≤ e i := Nat.pos_of_ne_zero hi
    calc 2 ≤ p i := hp2
      _ = p i ^ 1 := (pow_one _).symm
      _ ≤ p i ^ e i := Nat.pow_le_pow_right (by omega) he1
  haveI : ∀ i : ι', NeZero (q i) := fun i => ⟨by have := hq_ge2 i; omega⟩
  have hprod : ∏ i : ι', q i = Fintype.card Γ := by
    rw [Fintype.card_congr iso2.toEquiv, Fintype.card_pi]
    simp [q, ZMod.card]
  have hpow_le : 2 ^ Fintype.card ι' ≤ ∏ i : ι', q i := by
    calc 2 ^ Fintype.card ι' = ∏ _i : ι', (2 : Nat) := by simp
      _ ≤ ∏ i : ι', q i := Finset.prod_le_prod (fun i _ => hq_ge2 i)
  have hcard_le4 : Fintype.card ι' ≤ 4 := by
    by_contra h
    have h5 : 5 ≤ Fintype.card ι' := by omega
    have : 32 ≤ 2 ^ Fintype.card ι' := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ Fintype.card ι' := Nat.pow_le_pow_right (by omega) h5
    omega
  have hcard_pos : 1 ≤ Fintype.card ι' := by
    by_contra h
    have h0 : Fintype.card ι' = 0 := by omega
    haveI : IsEmpty ι' := Fintype.card_eq_zero_iff.mp h0
    simp at hprod; omega
  have hq_pp : ∀ i : ι', q i ∈ ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19] : List Nat) := by
    intro ⟨i, hi⟩
    have hle : q ⟨i, hi⟩ ≤ 19 := by
      have hdiv : q ⟨i, hi⟩ ∣ ∏ j : ι', q j := Finset.dvd_prod_of_mem q (Finset.mem_univ _)
      have hpos : 0 < ∏ j : ι', q j := by omega
      exact le_trans (Nat.le_of_dvd hpos hdiv) (by omega)
    have hge : 2 ≤ q ⟨i, hi⟩ := hq_ge2 ⟨i, hi⟩
    have hnot_two_primes : ∀ r s : Nat, Nat.Prime r → Nat.Prime s → r ≠ s → r ∣ q ⟨i, hi⟩ → s ∣ q ⟨i, hi⟩ → False := by
      intro r s hr hs hrs h1 h2
      have hrp : r ∣ p i := hr.dvd_of_dvd_pow h1
      have hsp : s ∣ p i := hs.dvd_of_dvd_pow h2
      have hr_eq : r = p i := ((Nat.prime_dvd_prime_iff_eq hr (hp i)).mp hrp)
      have hs_eq : s = p i := ((Nat.prime_dvd_prime_iff_eq hs (hp i)).mp hsp)
      exact hrs (hr_eq.trans hs_eq.symm)
    have h6 : q ⟨i, hi⟩ ≠ 6 := fun h => hnot_two_primes 2 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    have h10 : q ⟨i, hi⟩ ≠ 10 := fun h => hnot_two_primes 2 5 (by decide) (by decide) (by decide) (by omega) (by omega)
    have h12 : q ⟨i, hi⟩ ≠ 12 := fun h => hnot_two_primes 2 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    have h14 : q ⟨i, hi⟩ ≠ 14 := fun h => hnot_two_primes 2 7 (by decide) (by decide) (by decide) (by omega) (by omega)
    have h15 : q ⟨i, hi⟩ ≠ 15 := fun h => hnot_two_primes 3 5 (by decide) (by decide) (by decide) (by omega) (by omega)
    have h18 : q ⟨i, hi⟩ ≠ 18 := fun h => hnot_two_primes 2 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  -- Split on Fintype.card ι' ∈ {1, 2, 3, 4}
  have hcases : Fintype.card ι' = 1 ∨ Fintype.card ι' = 2 ∨ Fintype.card ι' = 3 ∨ Fintype.card ι' = 4 := by omega
  rcases hcases with hc1 | hc2 | hc3 | hc4
  · -- card = 1
    let ef : Fin 1 ≃ ι' := (Fintype.equivFinOfCardEq hc1).symm
    let isoF : Γ ≃+ ZMod (q (ef 0)) :=
      (iso2.trans (piCongrIdx ef)).trans piEquiv1
    have hq0 : q (ef 0) = Fintype.card Γ := by
      rw [← hprod, ← Equiv.prod_comp ef, Fin.prod_univ_one]
    have hmem := hq_pp (ef 0)
    have h16_19 : q (ef 0) = 16 ∨ q (ef 0) = 17 ∨ q (ef 0) = 19 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    rcases h16_19 with h | h | h
    · exact Or.inl ⟨isoF.trans (zmodCastEquiv h)⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨isoF.trans (zmodCastEquiv h)⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨isoF.trans (zmodCastEquiv h)⟩)))))))
  · -- card = 2
    let ef : Fin 2 ≃ ι' := (Fintype.equivFinOfCardEq hc2).symm
    let isoF : Γ ≃+ (ZMod (q (ef 0)) × ZMod (q (ef 1))) :=
      (iso2.trans (piCongrIdx ef)).trans piEquiv2
    have hq01 : q (ef 0) * q (ef 1) = Fintype.card Γ := by
      rw [← hprod, ← Equiv.prod_comp ef, Fin.prod_univ_two]
    have h0 := hq_pp (ef 0); have h1 := hq_pp (ef 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
    have hpair : (q (ef 0) = 8 ∧ q (ef 1) = 2) ∨ (q (ef 0) = 2 ∧ q (ef 1) = 8) ∨
        (q (ef 0) = 4 ∧ q (ef 1) = 4) ∨ (q (ef 0) = 2 ∧ q (ef 1) = 9) ∨ (q (ef 0) = 9 ∧ q (ef 1) = 2) := by
      generalize q (ef 0) = a at h0 hq01 ⊢
      generalize q (ef 1) = b at h1 hq01 ⊢
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr (Or.inl ⟨isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (zmodCastEquiv hb))⟩)
    · exact Or.inr (Or.inl ⟨(isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (zmodCastEquiv hb))).trans (AddEquiv.prodComm)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (zmodCastEquiv hb))⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (zmodCastEquiv hb))).trans (zmodCRT (by decide : Nat.Coprime 2 9))⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨((isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (zmodCastEquiv hb))).trans (AddEquiv.prodComm)).trans (zmodCRT (by decide : Nat.Coprime 2 9))⟩))))))
  · -- card = 3
    let ef : Fin 3 ≃ ι' := (Fintype.equivFinOfCardEq hc3).symm
    let isoF : Γ ≃+ (ZMod (q (ef 0)) × ZMod (q (ef 1)) × ZMod (q (ef 2))) :=
      (iso2.trans (piCongrIdx ef)).trans piEquiv3
    have hq012 : q (ef 0) * q (ef 1) * q (ef 2) = Fintype.card Γ := by
      rw [← hprod, ← Equiv.prod_comp ef, Fin.prod_univ_three]
    have h0 := hq_ge2 (ef 0); have h1 := hq_ge2 (ef 1); have h2 := hq_ge2 (ef 2)
    have hle0 : q (ef 0) ≤ 4 := by
      by_contra h; push Not at h
      have : 5 * 2 * 2 ≤ q (ef 0) * q (ef 1) * q (ef 2) := Nat.mul_le_mul (Nat.mul_le_mul h h1) h2
      omega
    have hle1 : q (ef 1) ≤ 4 := by
      by_contra h; push Not at h
      have : 2 * 5 * 2 ≤ q (ef 0) * q (ef 1) * q (ef 2) := Nat.mul_le_mul (Nat.mul_le_mul h0 h) h2
      omega
    have hle2 : q (ef 2) ≤ 4 := by
      by_contra h; push Not at h
      have : 2 * 2 * 5 ≤ q (ef 0) * q (ef 1) * q (ef 2) := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h
      omega
    have htri :
        (q (ef 0) = 4 ∧ q (ef 1) = 2 ∧ q (ef 2) = 2) ∨
        (q (ef 0) = 2 ∧ q (ef 1) = 4 ∧ q (ef 2) = 2) ∨
        (q (ef 0) = 2 ∧ q (ef 1) = 2 ∧ q (ef 2) = 4) ∨
        (q (ef 0) = 2 ∧ q (ef 1) = 3 ∧ q (ef 2) = 3) ∨
        (q (ef 0) = 3 ∧ q (ef 1) = 2 ∧ q (ef 2) = 3) ∨
        (q (ef 0) = 3 ∧ q (ef 1) = 3 ∧ q (ef 2) = 2) := by
      generalize q (ef 0) = a at h0 hle0 hq012 ⊢
      generalize q (ef 1) = b at h1 hle1 hq012 ⊢
      generalize q (ef 2) = c at h2 hle2 hq012 ⊢
      interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
    let perm213 {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] :
        (A × B × C) ≃+ (B × A × C) :=
      { toFun := fun p => (p.2.1, p.1, p.2.2)
        invFun := fun p => (p.2.1, p.1, p.2.2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl
        map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => rfl }
    let perm312 {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] :
        (A × B × C) ≃+ (C × A × B) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1)
        invFun := fun p => (p.2.1, p.2.2, p.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl
        map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => rfl }
    let z233_to_63 : (ZMod 2 × ZMod 3 × ZMod 3) ≃+ (ZMod 6 × ZMod 3) :=
      AddEquiv.prodAssoc.symm.trans (AddEquiv.prodCongr (zmodCRT (by decide : Nat.Coprime 2 3)) (AddEquiv.refl _))
    rcases htri with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (AddEquiv.prodCongr (zmodCastEquiv hb) (zmodCastEquiv hc)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (AddEquiv.prodCongr (zmodCastEquiv hb) (zmodCastEquiv hc)))).trans perm213⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (AddEquiv.prodCongr (zmodCastEquiv hb) (zmodCastEquiv hc)))).trans perm312⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (AddEquiv.prodCongr (zmodCastEquiv hb) (zmodCastEquiv hc)))).trans z233_to_63⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨((isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (AddEquiv.prodCongr (zmodCastEquiv hb) (zmodCastEquiv hc)))).trans perm213).trans z233_to_63⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨((isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (AddEquiv.prodCongr (zmodCastEquiv hb) (zmodCastEquiv hc)))).trans perm312).trans z233_to_63⟩)))))))
  · -- card = 4: all four must be 2!
    let ef : Fin 4 ≃ ι' := (Fintype.equivFinOfCardEq hc4).symm
    let isoF : Γ ≃+ (ZMod (q (ef 0)) × ZMod (q (ef 1)) × ZMod (q (ef 2)) × ZMod (q (ef 3))) :=
      (iso2.trans (piCongrIdx ef)).trans piEquiv4
    have hq0123 : q (ef 0) * q (ef 1) * q (ef 2) * q (ef 3) = Fintype.card Γ := by
      rw [← hprod, ← Equiv.prod_comp ef, Fin.prod_univ_four]
    have h0 := hq_ge2 (ef 0); have h1 := hq_ge2 (ef 1); have h2 := hq_ge2 (ef 2); have h3 := hq_ge2 (ef 3)
    have ha : q (ef 0) = 2 := by
      have : q (ef 0) * 2 * 2 * 2 ≤ q (ef 0) * q (ef 1) * q (ef 2) * q (ef 3) := by gcongr
      omega
    have hb : q (ef 1) = 2 := by
      have : 2 * q (ef 1) * 2 * 2 ≤ q (ef 0) * q (ef 1) * q (ef 2) * q (ef 3) := by gcongr
      omega
    have hc : q (ef 2) = 2 := by
      have : 2 * 2 * q (ef 2) * 2 ≤ q (ef 0) * q (ef 1) * q (ef 2) * q (ef 3) := by gcongr
      omega
    have hd : q (ef 3) = 2 := by
      have : 2 * 2 * 2 * q (ef 3) ≤ q (ef 0) * q (ef 1) * q (ef 2) * q (ef 3) := by gcongr
      omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨isoF.trans (AddEquiv.prodCongr (zmodCastEquiv ha) (AddEquiv.prodCongr (zmodCastEquiv hb) (AddEquiv.prodCongr (zmodCastEquiv hc) (zmodCastEquiv hd))))⟩))))

end FokamB
