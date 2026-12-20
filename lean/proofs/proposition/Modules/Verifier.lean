import Mathlib

namespace FokamB

def pow2 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384
  | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144 | _ => 524288

theorem pow2_eq (d : Nat) (hd : d < 19) : pow2 d = 2 ^ d := by
  interval_cases d <;> rfl

def hasBit (mask d : Nat) : Bool := (mask / pow2 d) % 2 == 1

theorem hasBit_eq_testBit (mask d : Nat) (hd : d < 19) :
    hasBit mask d = Nat.testBit mask d := by
  rw [hasBit, pow2_eq d hd, Nat.testBit_eq_decide_div_mod_eq]
  cases h : (mask / 2 ^ d) % 2 == 1
  · simp_all [beq_eq_false_iff_ne]
  · simp_all [beq_iff_eq]

theorem hasBit_zero (d : Nat) : hasBit 0 d = false := by
  simp [hasBit]

theorem hasBit_one (d : Nat) (hd : d < 19) : hasBit 1 d = (d == 0) := by
  rw [hasBit_eq_testBit 1 d hd]
  interval_cases d <;> rfl

theorem hasBit_add_pow2 (mask d d' : Nat) (hd : d < 19) (hd' : d' < 19)
    (h0 : hasBit mask d = false) :
    hasBit (mask + pow2 d) d' = ((d' == d) || hasBit mask d') := by
  simp only [hasBit, pow2_eq d hd, pow2_eq d' hd'] at h0 ⊢
  have hm0 : (mask / 2 ^ d) % 2 = 0 := by
    have hne : (mask / 2 ^ d) % 2 ≠ 1 := by simpa [beq_eq_false_iff_ne] using h0
    omega
  by_cases heq : d' = d
  · subst heq
    have hpos : 0 < 2 ^ d' := Nat.two_pow_pos d'
    have hdiv : (mask + 2 ^ d') / 2 ^ d' = mask / 2 ^ d' + 1 := Nat.add_div_right mask hpos
    rw [hdiv]
    simp only [beq_self_eq_true, Bool.true_or, beq_iff_eq]
    omega
  · have hneb : (d' == d) = false := beq_false_of_ne heq
    rw [hneb, Bool.false_or]
    by_cases hlt : d' < d
    · have hk : d = d' + (d - d' - 1) + 1 := by omega
      have hpow : 2 ^ d = (2 * 2 ^ (d - d' - 1)) * 2 ^ d' := by
        conv_lhs => rw [hk]
        rw [pow_succ, pow_add]; ring
      have hdiv : (mask + 2 ^ d) / 2 ^ d' = mask / 2 ^ d' + 2 * 2 ^ (d - d' - 1) := by
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos d')]
      rw [hdiv]
      have hmod : (mask / 2 ^ d' + 2 * 2 ^ (d - d' - 1)) % 2 = (mask / 2 ^ d') % 2 := by omega
      rw [hmod]
    · have hgt : d < d' := by omega
      have hpow : 2 ^ d' = 2 ^ d * 2 ^ (d' - d) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
      have hpos : 0 < 2 ^ d' := Nat.two_pow_pos d'
      have hposd : 0 < 2 ^ d := Nat.two_pow_pos d
      have heven : 2 ∣ 2 ^ (d' - d) := dvd_pow_self 2 (by omega)
      set q := mask / 2 ^ d'
      set r := mask % 2 ^ d'
      have hmask : mask = 2 ^ d' * q + r := (Nat.div_add_mod mask (2 ^ d')).symm
      have hr_lt : r < 2 ^ d' := Nat.mod_lt mask hpos
      have hr_div_even : (r / 2 ^ d) % 2 = 0 := by
        have h1 : mask / 2 ^ d = 2 ^ (d' - d) * q + r / 2 ^ d := by
          conv_lhs => rw [hmask, hpow, mul_assoc, mul_comm (2 ^ d), add_comm]
          rw [Nat.add_mul_div_right _ _ hposd, add_comm]
        rw [h1] at hm0
        obtain ⟨t, ht⟩ := heven
        rw [ht, mul_assoc] at hm0
        omega
      have hr_div_lt : r / 2 ^ d < 2 ^ (d' - d) := by
        rw [Nat.div_lt_iff_lt_mul hposd, mul_comm, ← hpow]; exact hr_lt
      have hr_add_lt : r + 2 ^ d < 2 ^ d' := by
        obtain ⟨t, ht⟩ := heven
        have hstep : r / 2 ^ d + 1 < 2 ^ (d' - d) := by omega
        have h2 : r < (r / 2 ^ d + 1) * 2 ^ d := by
          have := Nat.div_add_mod r (2 ^ d)
          have := Nat.mod_lt r hposd
          nlinarith
        have h3 : (r / 2 ^ d + 2) * 2 ^ d ≤ 2 ^ (d' - d) * 2 ^ d :=
          Nat.mul_le_mul_right _ (by omega)
        rw [hpow, mul_comm (2 ^ d)]
        nlinarith
      have hdiv : (mask + 2 ^ d) / 2 ^ d' = q := by
        have : mask + 2 ^ d = (r + 2 ^ d) + 2 ^ d' * q := by linarith
        rw [this, mul_comm (2 ^ d') q, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr_add_lt, zero_add]
      rw [hdiv]

structure St where
  inM : Nat
  inCnt : Nat
  outM : Nat

def addIn (s : St) (d : Nat) : St :=
  if hasBit s.inM d then s else ⟨s.inM + pow2 d, s.inCnt + 1, s.outM⟩

def addOut (s : St) (d : Nat) : St :=
  if hasBit s.outM d then s else ⟨s.inM, s.inCnt, s.outM + pow2 d⟩

def updAdj (sub : Nat → Nat → Nat) (neg : Nat → Nat) (maxIn x u : Nat) (s : St) : Option St :=
  if x == u then none
  else
    let d := sub x u
    if hasBit s.outM d then none
    else
      let s' := addIn (addIn s d) (neg d)
      if s'.inCnt > maxIn then none else some s'

def updNon (sub : Nat → Nat → Nat) (neg : Nat → Nat) (x u : Nat) (s : St) : Option St :=
  if x == u then none
  else
    let d := sub x u
    if hasBit s.inM d then none
    else some (addOut (addOut s d) (neg d))

def withAdj (sub : Nat → Nat → Nat) (neg : Nat → Nat) (maxIn x u : Nat)
    (s : St) (k : St → Bool) : Bool :=
  match updAdj sub neg maxIn x u s with
  | none => false
  | some s' => k s'

def withNon (sub : Nat → Nat → Nat) (neg : Nat → Nat) (x u : Nat)
    (s : St) (k : St → Bool) : Bool :=
  match updNon sub neg x u s with
  | none => false
  | some s' => k s'

def okNon (sub : Nat → Nat → Nat) (x u inM : Nat) : Bool :=
  x != u && !hasBit inM (sub x u)

def anyR : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, hi, f => if lo < hi then f lo else false
  | fuel + 1, lo, hi, f =>
    if hi ≤ lo then false
    else if lo + 1 == hi then f lo
    else
      let mid := (lo + hi) / 2
      anyR fuel lo mid f || anyR fuel mid hi f

theorem anyR_sound : ∀ (fuel lo hi : Nat) (f : Nat → Bool),
    hi - lo ≤ 2 ^ fuel →
    anyR fuel lo hi f = false →
    ∀ x, lo ≤ x → x < hi → f x = false
  | 0, lo, hi, f, hle, hfalse, x, hlo, hhi => by
    unfold anyR at hfalse
    have hlt : lo < hi := by omega
    simp only [hlt, ↓reduceIte] at hfalse
    have hx : x = lo := by omega
    subst hx; exact hfalse
  | fuel + 1, lo, hi, f, hle, hfalse, x, hlo, hhi => by
    unfold anyR at hfalse
    have hnot : ¬ (hi ≤ lo) := by omega
    simp only [hnot, ↓reduceIte] at hfalse
    by_cases h1 : lo + 1 = hi
    · simp only [h1, beq_self_eq_true, ↓reduceIte] at hfalse
      have hx : x = lo := by omega
      subst hx; exact hfalse
    · have h1b : (lo + 1 == hi) = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at hfalse
      set mid := (lo + hi) / 2
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by ring
      by_cases hxm : x < mid
      · exact anyR_sound fuel lo mid f (by omega) hfalse.1 x hlo hxm
      · exact anyR_sound fuel mid hi f (by omega) hfalse.2 x (by omega) hhi

def s10 (n maxIn : Nat) (sub : Nat → Nat → Nat) (neg : Nat → Nat)
    (l1 l2 l3 l4 l10 l9 l7 l8 l5 : Nat) (st : St) : Bool :=
  anyR 5 (l5 + 1) n fun l6 =>
    match updAdj sub neg maxIn l6 l5 st with
    | none => false
    | some st => match updAdj sub neg maxIn l6 l7 st with
    | none => false
    | some st => match updAdj sub neg maxIn l6 l8 st with
    | none => false
    | some st =>
      okNon sub l6 0 st.inM &&
      okNon sub l6 l1 st.inM &&
      okNon sub l6 l2 st.inM &&
      okNon sub l6 l3 st.inM &&
      okNon sub l6 l4 st.inM &&
      okNon sub l6 l10 st.inM &&
      okNon sub l6 l9 st.inM

def s9 (n maxIn : Nat) (sub : Nat → Nat → Nat) (neg : Nat → Nat)
    (l1 l2 l3 l4 l10 l9 l7 l8 : Nat) (st : St) : Bool :=
  anyR 5 1 n fun l5 =>
    match updAdj sub neg maxIn l5 l7 st with
    | none => false
    | some st => match updAdj sub neg maxIn l5 l8 st with
    | none => false
    | some st => match updNon sub neg l5 0 st with
    | none => false
    | some st => match updNon sub neg l5 l1 st with
    | none => false
    | some st => match updNon sub neg l5 l2 st with
    | none => false
    | some st => match updNon sub neg l5 l3 st with
    | none => false
    | some st => match updNon sub neg l5 l4 st with
    | none => false
    | some st => match updNon sub neg l5 l10 st with
    | none => false
    | some st => match updNon sub neg l5 l9 st with
    | none => false
    | some st => s10 n maxIn sub neg l1 l2 l3 l4 l10 l9 l7 l8 l5 st

def s8 (n maxIn : Nat) (sub : Nat → Nat → Nat) (neg : Nat → Nat)
    (l1 l2 l3 l4 l10 l9 l7 : Nat) (st : St) : Bool :=
  anyR 5 (l7 + 1) n fun l8 =>
    match updAdj sub neg maxIn l8 l9 st with
    | none => false
    | some st => match updNon sub neg l8 l7 st with
    | none => false
    | some st => match updNon sub neg l8 0 st with
    | none => false
    | some st => match updNon sub neg l8 l1 st with
    | none => false
    | some st => match updNon sub neg l8 l2 st with
    | none => false
    | some st => match updNon sub neg l8 l3 st with
    | none => false
    | some st => match updNon sub neg l8 l4 st with
    | none => false
    | some st => match updNon sub neg l8 l10 st with
    | none => false
    | some st => s9 n maxIn sub neg l1 l2 l3 l4 l10 l9 l7 l8 st

def s7 (n maxIn : Nat) (sub : Nat → Nat → Nat) (neg : Nat → Nat)
    (l1 l2 l3 l4 l10 l9 : Nat) (st : St) : Bool :=
  anyR 5 1 n fun l7 =>
    match updAdj sub neg maxIn l7 l9 st with
    | none => false
    | some st => match updNon sub neg l7 0 st with
    | none => false
    | some st => match updNon sub neg l7 l1 st with
    | none => false
    | some st => match updNon sub neg l7 l2 st with
    | none => false
    | some st => match updNon sub neg l7 l3 st with
    | none => false
    | some st => match updNon sub neg l7 l4 st with
    | none => false
    | some st => match updNon sub neg l7 l10 st with
    | none => false
    | some st => s8 n maxIn sub neg l1 l2 l3 l4 l10 l9 l7 st

def s6 (n maxIn : Nat) (sub : Nat → Nat → Nat) (neg : Nat → Nat)
    (l1 l2 l3 l4 l10 : Nat) (st : St) : Bool :=
  anyR 5 1 n fun l9 =>
    withAdj sub neg maxIn l9 l10 st fun st =>
    withNon sub neg l9 0 st fun st =>
    withNon sub neg l9 l1 st fun st =>
    withNon sub neg l9 l2 st fun st =>
    withNon sub neg l9 l3 st fun st =>
    withNon sub neg l9 l4 st fun st =>
    s7 n maxIn sub neg l1 l2 l3 l4 l10 l9 st

def s5 (n maxIn : Nat) (sub : Nat → Nat → Nat) (neg : Nat → Nat)
    (l1 l2 l3 l4 : Nat) (st : St) : Bool :=
  anyR 5 1 n fun l10 =>
    withAdj sub neg maxIn l10 l4 st fun st =>
    withNon sub neg l10 0 st fun st =>
    withNon sub neg l10 l1 st fun st =>
    withNon sub neg l10 l2 st fun st =>
    withNon sub neg l10 l3 st fun st =>
    s6 n maxIn sub neg l1 l2 l3 l4 l10 st

def s4 (n maxIn : Nat) (sub : Nat → Nat → Nat) (neg : Nat → Nat)
    (l1 l2 l3 : Nat) (st : St) : Bool :=
  anyR 5 1 n fun l4 =>
    withAdj sub neg maxIn l4 l2 st fun st =>
    withAdj sub neg maxIn l4 l3 st fun st =>
    withNon sub neg l4 0 st fun st =>
    withNon sub neg l4 l1 st fun st =>
    s5 n maxIn sub neg l1 l2 l3 l4 st

def s3 (n maxIn : Nat) (sub : Nat → Nat → Nat) (neg : Nat → Nat)
    (l1 l2 : Nat) (st : St) : Bool :=
  anyR 5 (l2 + 1) n fun l3 =>
    withAdj sub neg maxIn l3 0 st fun st =>
    withAdj sub neg maxIn l3 l1 st fun st =>
    withNon sub neg l3 l2 st fun st =>
    s4 n maxIn sub neg l1 l2 l3 st

def s2 (n maxIn : Nat) (sub : Nat → Nat → Nat) (neg : Nat → Nat)
    (l1 lo hi : Nat) : Bool :=
  let st0 := addIn (addIn ⟨0, 0, 1⟩ l1) (neg l1)
  anyR 5 lo hi fun l2 =>
    withAdj sub neg maxIn l2 0 st0 fun st =>
    withAdj sub neg maxIn l2 l1 st fun st =>
    s3 n maxIn sub neg l1 l2 st

structure GroupCode (Γ : Type*) [AddCommGroup Γ] [Fintype Γ] (n : Nat) where
  hn : n ≤ 19
  toFin : Γ ≃ Fin n
  toFin_zero : (toFin 0).val = 0
  sub : Nat → Nat → Nat
  neg : Nat → Nat
  sub_spec : ∀ a b : Γ, sub (toFin a).val (toFin b).val = (toFin (a - b)).val
  neg_spec : ∀ a : Γ, neg (toFin a).val = (toFin (-a)).val

def StateOk {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {n : Nat}
    (gc : GroupCode Γ n) (S : Set Γ) (st : St) : Prop :=
  (∀ g : Γ, hasBit st.inM (gc.toFin g).val = true → g ∈ S) ∧
  (∀ g : Γ, hasBit st.outM (gc.toFin g).val = true → g ∉ S) ∧
  st.inCnt = ((Finset.univ : Finset Γ).filter (fun g => hasBit st.inM (gc.toFin g).val = true)).card

theorem StateOk.addIn {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] {n : Nat}
    {gc : GroupCode Γ n} {S : Set Γ} {st : St}
    (hok : StateOk gc S st) (a : Γ) (ha : a ∈ S) :
    StateOk gc S (FokamB.addIn st (gc.toFin a).val) := by
  unfold FokamB.addIn
  split
  · exact hok
  · rename_i h0
    have h0' : hasBit st.inM (gc.toFin a).val = false := by
      cases hb : hasBit st.inM (gc.toFin a).val <;> simp_all
    have ha_lt : (gc.toFin a).val < 19 := lt_of_lt_of_le (gc.toFin a).isLt gc.hn
    refine ⟨?_, hok.2.1, ?_⟩
    · intro g hg
      have hg_lt : (gc.toFin g).val < 19 := lt_of_lt_of_le (gc.toFin g).isLt gc.hn
      rw [hasBit_add_pow2 st.inM (gc.toFin a).val (gc.toFin g).val ha_lt hg_lt h0'] at hg
      simp only [Bool.or_eq_true, beq_iff_eq] at hg
      rcases hg with hga | hga
      · have : g = a := gc.toFin.injective (Fin.ext hga)
        subst this; exact ha
      · exact hok.1 g hga
    · have hfilt :
        (Finset.univ.filter (fun g : Γ => hasBit (st.inM + pow2 (gc.toFin a).val) (gc.toFin g).val = true)) =
        insert a (Finset.univ.filter (fun g : Γ => hasBit st.inM (gc.toFin g).val = true)) := by
        ext g
        have hg_lt : (gc.toFin g).val < 19 := lt_of_lt_of_le (gc.toFin g).isLt gc.hn
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [hasBit_add_pow2 st.inM (gc.toFin a).val (gc.toFin g).val ha_lt hg_lt h0']
        simp only [Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro (h | h)
          · left; exact gc.toFin.injective (Fin.ext h)
          · right; exact h
        · rintro (rfl | h)
          · left; rfl
          · right; exact h
      rw [hfilt, Finset.card_insert_of_notMem]
      · exact congrArg (· + 1) hok.2.2
      · simp [h0']

theorem StateOk.addOut {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {n : Nat}
    {gc : GroupCode Γ n} {S : Set Γ} {st : St}
    (hok : StateOk gc S st) (a : Γ) (ha : a ∉ S) :
    StateOk gc S (FokamB.addOut st (gc.toFin a).val) := by
  unfold FokamB.addOut
  split
  · exact hok
  · rename_i h0
    have h0' : hasBit st.outM (gc.toFin a).val = false := by
      cases hb : hasBit st.outM (gc.toFin a).val <;> simp_all
    have ha_lt : (gc.toFin a).val < 19 := lt_of_lt_of_le (gc.toFin a).isLt gc.hn
    refine ⟨hok.1, ?_, hok.2.2⟩
    intro g hg
    have hg_lt : (gc.toFin g).val < 19 := lt_of_lt_of_le (gc.toFin g).isLt gc.hn
    rw [hasBit_add_pow2 st.outM (gc.toFin a).val (gc.toFin g).val ha_lt hg_lt h0'] at hg
    simp only [Bool.or_eq_true, beq_iff_eq] at hg
    rcases hg with hga | hga
    · have : g = a := gc.toFin.injective (Fin.ext hga)
      subst this; exact ha
    · exact hok.2.1 g hga

theorem StateOk.inCnt_le {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] {n : Nat}
    {gc : GroupCode Γ n} {S : Set Γ} [DecidablePred (· ∈ S)] {st : St}
    (hok : StateOk gc S st) :
    st.inCnt ≤ (Finset.univ.filter (fun g : Γ => g ∈ S)).card := by
  rw [hok.2.2]
  apply Finset.card_le_card
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  exact hok.1 g hg

theorem withAdj_sound {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] {n maxIn : Nat}
    {gc : GroupCode Γ n} {S : Set Γ} [DecidablePred (· ∈ S)]
    (hSym : ∀ s : Γ, s ∈ S ↔ -s ∈ S)
    (hCard : (Finset.univ.filter (fun g : Γ => g ∈ S)).card ≤ maxIn)
    {st : St} (hok : StateOk gc S st) {x u : Γ} (hne : x ≠ u) (hadj : x - u ∈ S)
    {k : St → Bool}
    (hf : (match updAdj gc.sub gc.neg maxIn (gc.toFin x).val (gc.toFin u).val st with | none => false | some s' => k s') = false) :
    ∃ st', StateOk gc S st' ∧ k st' = false := by
  unfold updAdj at hf
  have hneb : ((gc.toFin x).val == (gc.toFin u).val) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h; exact hne (gc.toFin.injective (Fin.ext h))
  simp only [hneb, Bool.false_eq_true, ↓reduceIte, gc.sub_spec, gc.neg_spec] at hf
  have hout : hasBit st.outM (gc.toFin (x - u)).val = false := by
    cases hb : hasBit st.outM (gc.toFin (x - u)).val
    · rfl
    · exact absurd hadj (hok.2.1 (x - u) hb)
  simp only [hout, Bool.false_eq_true, ↓reduceIte] at hf
  have hok' : StateOk gc S (addIn (addIn st (gc.toFin (x - u)).val) (gc.toFin (-(x - u))).val) :=
    (hok.addIn (x - u) hadj).addIn (-(x - u)) ((hSym (x - u)).mp hadj)
  have hcnt : ¬ (addIn (addIn st (gc.toFin (x - u)).val) (gc.toFin (-(x - u))).val).inCnt > maxIn := by
    have := hok'.inCnt_le
    omega
  simp only [hcnt, ↓reduceIte] at hf
  exact ⟨_, hok', hf⟩

theorem withNon_sound {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {n : Nat}
    {gc : GroupCode Γ n} {S : Set Γ}
    (hSym : ∀ s : Γ, s ∈ S ↔ -s ∈ S)
    {st : St} (hok : StateOk gc S st) {x u : Γ} (hne : x ≠ u) (hnon : x - u ∉ S)
    {k : St → Bool}
    (hf : (match updNon gc.sub gc.neg (gc.toFin x).val (gc.toFin u).val st with | none => false | some s' => k s') = false) :
    ∃ st', StateOk gc S st' ∧ k st' = false := by
  unfold updNon at hf
  have hneb : ((gc.toFin x).val == (gc.toFin u).val) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h; exact hne (gc.toFin.injective (Fin.ext h))
  simp only [hneb, Bool.false_eq_true, ↓reduceIte, gc.sub_spec, gc.neg_spec] at hf
  have hin : hasBit st.inM (gc.toFin (x - u)).val = false := by
    cases hb : hasBit st.inM (gc.toFin (x - u)).val
    · rfl
    · exact absurd (hok.1 (x - u) hb) hnon
  simp only [hin, Bool.false_eq_true, ↓reduceIte] at hf
  have hneg : -(x - u) ∉ S := fun h => hnon ((hSym (x - u)).mpr h)
  have hok' : StateOk gc S (addOut (addOut st (gc.toFin (x - u)).val) (gc.toFin (-(x - u))).val) :=
    (hok.addOut (x - u) hnon).addOut (-(x - u)) hneg
  exact ⟨_, hok', hf⟩

theorem okNon_true {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {n : Nat}
    {gc : GroupCode Γ n} {S : Set Γ} {st : St}
    (hok : StateOk gc S st) {x u : Γ} (hne : x ≠ u) (hnon : x - u ∉ S) :
    okNon gc.sub (gc.toFin x).val (gc.toFin u).val st.inM = true := by
  unfold okNon
  rw [gc.sub_spec]
  have hneb : ((gc.toFin x).val != (gc.toFin u).val) = true := by
    simp only [bne_iff_ne]
    intro h; exact hne (gc.toFin.injective (Fin.ext h))
  have hin : hasBit st.inM (gc.toFin (x - u)).val = false := by
    cases hb : hasBit st.inM (gc.toFin (x - u)).val
    · rfl
    · exact absurd (hok.1 (x - u) hb) hnon
  simp [hneb, hin]

theorem stateOk_base {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {n : Nat}
    {gc : GroupCode Γ n} {S : Set Γ} (h0 : (0 : Γ) ∉ S) :
    StateOk gc S ⟨0, 0, 1⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg; simp [hasBit_zero] at hg
  · intro g hg
    have hlt : (gc.toFin g).val < 19 := lt_of_lt_of_le (gc.toFin g).isLt gc.hn
    rw [hasBit_one _ hlt] at hg
    simp only [beq_iff_eq] at hg
    have : g = 0 := gc.toFin.injective (Fin.ext (hg.trans gc.toFin_zero.symm))
    subst this; exact h0
  · simp [hasBit_zero]

def bEdges : List (Fin 11 × Fin 11) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4),
   (5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 9), (8, 9),
   (4, 10), (9, 10)]

def bAdj (u v : Fin 11) : Prop :=
  (u, v) ∈ bEdges ∨ (v, u) ∈ bEdges

instance : DecidableRel bAdj :=
  fun u v => inferInstanceAs (Decidable ((u, v) ∈ bEdges ∨ (v, u) ∈ bEdges))

theorem card_S_le_sub_nine {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Set Γ) [DecidablePred (· ∈ S)] (label : Fin 11 → Γ)
    (h0 : (0 : Γ) ∉ S) (hInj : Function.Injective label)
    (hAdj : ∀ u v : Fin 11, u ≠ v → (bAdj u v ↔ label u - label v ∈ S)) :
    (Finset.univ.filter (fun g : Γ => g ∈ S)).card ≤ Fintype.card Γ - 9 := by
  let nonNbrs : Finset (Fin 11) := {0, 1, 2, 3, 5, 6, 7, 8, 10}
  let diffs : Finset Γ := nonNbrs.image (fun u => label u - label 10)
  have hcard_diffs : diffs.card = 9 := by
    rw [Finset.card_image_of_injective]
    · decide
    · intro a b hab
      exact hInj (sub_left_inj.mp hab)
  have hdisj : Disjoint (Finset.univ.filter (fun g : Γ => g ∈ S)) diffs := by
    rw [Finset.disjoint_left]
    intro g hgS hgd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgS
    simp only [diffs, Finset.mem_image] at hgd
    rcases hgd with ⟨u, hu, rfl⟩
    by_cases hu10 : u = 10
    · subst hu10; rw [sub_self] at hgS; exact h0 hgS
    · have hbad : bAdj u 10 := (hAdj u 10 hu10).mpr hgS
      have hnot : ¬ bAdj u 10 := by
        revert hu
        fin_cases u <;> decide
      exact hnot hbad
  have hsum : (Finset.univ.filter (fun g : Γ => g ∈ S)).card + diffs.card ≤ Fintype.card Γ := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  omega

theorem s2_false_contradiction {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {n maxIn l1 lo hi : Nat} (gc : GroupCode Γ n)
    (S : Set Γ) [DecidablePred (· ∈ S)] (label : Fin 11 → Γ)
    (h0 : (0 : Γ) ∉ S) (hSym : ∀ s : Γ, s ∈ S ↔ -s ∈ S)
    (hInj : Function.Injective label)
    (hAdj : ∀ u v : Fin 11, u ≠ v → (bAdj u v ↔ label u - label v ∈ S))
    (hCard : (Finset.univ.filter (fun g : Γ => g ∈ S)).card ≤ maxIn)
    (hl0 : label 0 = 0)
    (hl1 : (gc.toFin (label 1)).val = l1)
    (hlo : lo ≤ (gc.toFin (label 2)).val)
    (hhi : (gc.toFin (label 2)).val < hi)
    (hhi_le : hi ≤ n)
    (hl23 : (gc.toFin (label 2)).val < (gc.toFin (label 3)).val)
    (hl78 : (gc.toFin (label 7)).val < (gc.toFin (label 8)).val)
    (hl56 : (gc.toFin (label 5)).val < (gc.toFin (label 6)).val)
    (hs2 : s2 n maxIn gc.sub gc.neg l1 lo hi = false) : False := by
  have hn32 : n < 32 := lt_of_le_of_lt gc.hn (by omega)
  have hpos : ∀ u : Fin 11, u ≠ 0 → 1 ≤ (gc.toFin (label u)).val := by
    intro u hu
    have hne : label u ≠ 0 := by rw [← hl0]; exact fun h => hu (hInj h)
    have hval : (gc.toFin (label u)).val ≠ 0 := by
      intro hz; exact hne (gc.toFin.injective (Fin.ext (hz.trans gc.toFin_zero.symm)))
    omega
  have hadj : ∀ u v : Fin 11, u ≠ v → bAdj u v → label u - label v ∈ S :=
    fun u v hne h => (hAdj u v hne).mp h
  have hnon : ∀ u v : Fin 11, u ≠ v → ¬ bAdj u v → label u - label v ∉ S :=
    fun u v hne h hs => h ((hAdj u v hne).mpr hs)
  have hne : ∀ u v : Fin 11, u ≠ v → label u ≠ label v := fun u v h => fun heq => h (hInj heq)
  have hz : (0 : Nat) = (gc.toFin (label 0)).val := by rw [hl0, gc.toFin_zero]
  have hl1_in : label 1 ∈ S := by
    have := hadj 1 0 (by decide) (by decide)
    simpa [hl0] using this
  have hst0 : StateOk gc S (addIn (addIn ⟨0, 0, 1⟩ l1) (gc.neg l1)) := by
    rw [← hl1, gc.neg_spec]
    exact ((stateOk_base h0).addIn (label 1) hl1_in).addIn (-label 1) ((hSym _).mp hl1_in)
  -- Step 2: l2
  unfold s2 at hs2
  have hs2' := anyR_sound 5 lo hi _ (by omega) hs2 (gc.toFin (label 2)).val hlo hhi
  have hs2'' : withAdj gc.sub gc.neg maxIn (gc.toFin (label 2)).val (gc.toFin (label 0)).val
      (addIn (addIn ⟨0, 0, 1⟩ l1) (gc.neg l1))
      (fun st => withAdj gc.sub gc.neg maxIn (gc.toFin (label 2)).val (gc.toFin (label 1)).val st
        (fun st => s3 n maxIn gc.sub gc.neg l1 (gc.toFin (label 2)).val st)) = false := by
    simpa [← hz, hl1] using hs2'
  obtain ⟨st2a, hst2a, hs2a⟩ := withAdj_sound hSym hCard hst0 (hne 2 0 (by decide)) (hadj 2 0 (by decide) (by decide)) hs2''
  obtain ⟨st2, hst2, hs3⟩ := withAdj_sound hSym hCard hst2a (hne 2 1 (by decide)) (hadj 2 1 (by decide) (by decide)) hs2a
  -- Step 3: l3
  unfold s3 at hs3
  have hs3' := anyR_sound 5 ((gc.toFin (label 2)).val + 1) n _ (by omega) hs3 (gc.toFin (label 3)).val (by omega) (gc.toFin (label 3)).isLt
  rw [hz, ← hl1] at hs3'
  obtain ⟨st3a, hst3a, hs3a⟩ := withAdj_sound hSym hCard hst2 (hne 3 0 (by decide)) (hadj 3 0 (by decide) (by decide)) hs3'
  obtain ⟨st3b, hst3b, hs3b⟩ := withAdj_sound hSym hCard hst3a (hne 3 1 (by decide)) (hadj 3 1 (by decide) (by decide)) hs3a
  obtain ⟨st3, hst3, hs4⟩ := withNon_sound hSym hst3b (hne 3 2 (by decide)) (hnon 3 2 (by decide) (by decide)) hs3b
  -- Step 4: l4
  unfold s4 at hs4
  have hs4' := anyR_sound 5 1 n _ (by omega) hs4 (gc.toFin (label 4)).val (hpos 4 (by decide)) (gc.toFin (label 4)).isLt
  rw [hz] at hs4'
  obtain ⟨st4a, hst4a, hs4a⟩ := withAdj_sound hSym hCard hst3 (hne 4 2 (by decide)) (hadj 4 2 (by decide) (by decide)) hs4'
  obtain ⟨st4b, hst4b, hs4b⟩ := withAdj_sound hSym hCard hst4a (hne 4 3 (by decide)) (hadj 4 3 (by decide) (by decide)) hs4a
  obtain ⟨st4c, hst4c, hs4c⟩ := withNon_sound hSym hst4b (hne 4 0 (by decide)) (hnon 4 0 (by decide) (by decide)) hs4b
  obtain ⟨st4, hst4, hs5⟩ := withNon_sound hSym hst4c (hne 4 1 (by decide)) (hnon 4 1 (by decide) (by decide)) hs4c
  -- Step 5: l10
  unfold s5 at hs5
  have hs5' := anyR_sound 5 1 n _ (by omega) hs5 (gc.toFin (label 10)).val (hpos 10 (by decide)) (gc.toFin (label 10)).isLt
  rw [hz] at hs5'
  obtain ⟨st5a, hst5a, hs5a⟩ := withAdj_sound hSym hCard hst4 (hne 10 4 (by decide)) (hadj 10 4 (by decide) (by decide)) hs5'
  obtain ⟨st5b, hst5b, hs5b⟩ := withNon_sound hSym hst5a (hne 10 0 (by decide)) (hnon 10 0 (by decide) (by decide)) hs5a
  obtain ⟨st5c, hst5c, hs5c⟩ := withNon_sound hSym hst5b (hne 10 1 (by decide)) (hnon 10 1 (by decide) (by decide)) hs5b
  obtain ⟨st5d, hst5d, hs5d⟩ := withNon_sound hSym hst5c (hne 10 2 (by decide)) (hnon 10 2 (by decide) (by decide)) hs5c
  obtain ⟨st5, hst5, hs6⟩ := withNon_sound hSym hst5d (hne 10 3 (by decide)) (hnon 10 3 (by decide) (by decide)) hs5d
  -- Step 6: l9
  unfold s6 at hs6
  have hs6' := anyR_sound 5 1 n _ (by omega) hs6 (gc.toFin (label 9)).val (hpos 9 (by decide)) (gc.toFin (label 9)).isLt
  rw [hz] at hs6'
  obtain ⟨st6a, hst6a, hs6a⟩ := withAdj_sound hSym hCard hst5 (hne 9 10 (by decide)) (hadj 9 10 (by decide) (by decide)) hs6'
  obtain ⟨st6b, hst6b, hs6b⟩ := withNon_sound hSym hst6a (hne 9 0 (by decide)) (hnon 9 0 (by decide) (by decide)) hs6a
  obtain ⟨st6c, hst6c, hs6c⟩ := withNon_sound hSym hst6b (hne 9 1 (by decide)) (hnon 9 1 (by decide) (by decide)) hs6b
  obtain ⟨st6d, hst6d, hs6d⟩ := withNon_sound hSym hst6c (hne 9 2 (by decide)) (hnon 9 2 (by decide) (by decide)) hs6c
  obtain ⟨st6e, hst6e, hs6e⟩ := withNon_sound hSym hst6d (hne 9 3 (by decide)) (hnon 9 3 (by decide) (by decide)) hs6d
  obtain ⟨st6, hst6, hs7⟩ := withNon_sound hSym hst6e (hne 9 4 (by decide)) (hnon 9 4 (by decide) (by decide)) hs6e
  -- Step 7: l7
  unfold s7 at hs7
  have hs7' := anyR_sound 5 1 n _ (by omega) hs7 (gc.toFin (label 7)).val (hpos 7 (by decide)) (gc.toFin (label 7)).isLt
  rw [hz] at hs7'
  obtain ⟨st7a, hst7a, hs7a⟩ := withAdj_sound hSym hCard hst6 (hne 7 9 (by decide)) (hadj 7 9 (by decide) (by decide)) hs7'
  obtain ⟨st7b, hst7b, hs7b⟩ := withNon_sound hSym hst7a (hne 7 0 (by decide)) (hnon 7 0 (by decide) (by decide)) hs7a
  obtain ⟨st7c, hst7c, hs7c⟩ := withNon_sound hSym hst7b (hne 7 1 (by decide)) (hnon 7 1 (by decide) (by decide)) hs7b
  obtain ⟨st7d, hst7d, hs7d⟩ := withNon_sound hSym hst7c (hne 7 2 (by decide)) (hnon 7 2 (by decide) (by decide)) hs7c
  obtain ⟨st7e, hst7e, hs7e⟩ := withNon_sound hSym hst7d (hne 7 3 (by decide)) (hnon 7 3 (by decide) (by decide)) hs7d
  obtain ⟨st7f, hst7f, hs7f⟩ := withNon_sound hSym hst7e (hne 7 4 (by decide)) (hnon 7 4 (by decide) (by decide)) hs7e
  obtain ⟨st7, hst7, hs8⟩ := withNon_sound hSym hst7f (hne 7 10 (by decide)) (hnon 7 10 (by decide) (by decide)) hs7f
  -- Step 8: l8
  unfold s8 at hs8
  have hs8' := anyR_sound 5 ((gc.toFin (label 7)).val + 1) n _ (by omega) hs8 (gc.toFin (label 8)).val (by omega) (gc.toFin (label 8)).isLt
  rw [hz] at hs8'
  obtain ⟨st8a, hst8a, hs8a⟩ := withAdj_sound hSym hCard hst7 (hne 8 9 (by decide)) (hadj 8 9 (by decide) (by decide)) hs8'
  obtain ⟨st8b, hst8b, hs8b⟩ := withNon_sound hSym hst8a (hne 8 7 (by decide)) (hnon 8 7 (by decide) (by decide)) hs8a
  obtain ⟨st8c, hst8c, hs8c⟩ := withNon_sound hSym hst8b (hne 8 0 (by decide)) (hnon 8 0 (by decide) (by decide)) hs8b
  obtain ⟨st8d, hst8d, hs8d⟩ := withNon_sound hSym hst8c (hne 8 1 (by decide)) (hnon 8 1 (by decide) (by decide)) hs8c
  obtain ⟨st8e, hst8e, hs8e⟩ := withNon_sound hSym hst8d (hne 8 2 (by decide)) (hnon 8 2 (by decide) (by decide)) hs8d
  obtain ⟨st8f, hst8f, hs8f⟩ := withNon_sound hSym hst8e (hne 8 3 (by decide)) (hnon 8 3 (by decide) (by decide)) hs8e
  obtain ⟨st8g, hst8g, hs8g⟩ := withNon_sound hSym hst8f (hne 8 4 (by decide)) (hnon 8 4 (by decide) (by decide)) hs8f
  obtain ⟨st8, hst8, hs9⟩ := withNon_sound hSym hst8g (hne 8 10 (by decide)) (hnon 8 10 (by decide) (by decide)) hs8g
  -- Step 9: l5
  unfold s9 at hs9
  have hs9' := anyR_sound 5 1 n _ (by omega) hs9 (gc.toFin (label 5)).val (hpos 5 (by decide)) (gc.toFin (label 5)).isLt
  rw [hz] at hs9'
  obtain ⟨st9a, hst9a, hs9a⟩ := withAdj_sound hSym hCard hst8 (hne 5 7 (by decide)) (hadj 5 7 (by decide) (by decide)) hs9'
  obtain ⟨st9b, hst9b, hs9b⟩ := withAdj_sound hSym hCard hst9a (hne 5 8 (by decide)) (hadj 5 8 (by decide) (by decide)) hs9a
  obtain ⟨st9c, hst9c, hs9c⟩ := withNon_sound hSym hst9b (hne 5 0 (by decide)) (hnon 5 0 (by decide) (by decide)) hs9b
  obtain ⟨st9d, hst9d, hs9d⟩ := withNon_sound hSym hst9c (hne 5 1 (by decide)) (hnon 5 1 (by decide) (by decide)) hs9c
  obtain ⟨st9e, hst9e, hs9e⟩ := withNon_sound hSym hst9d (hne 5 2 (by decide)) (hnon 5 2 (by decide) (by decide)) hs9d
  obtain ⟨st9f, hst9f, hs9f⟩ := withNon_sound hSym hst9e (hne 5 3 (by decide)) (hnon 5 3 (by decide) (by decide)) hs9e
  obtain ⟨st9g, hst9g, hs9g⟩ := withNon_sound hSym hst9f (hne 5 4 (by decide)) (hnon 5 4 (by decide) (by decide)) hs9f
  obtain ⟨st9h, hst9h, hs9h⟩ := withNon_sound hSym hst9g (hne 5 10 (by decide)) (hnon 5 10 (by decide) (by decide)) hs9g
  obtain ⟨st9, hst9, hs10⟩ := withNon_sound hSym hst9h (hne 5 9 (by decide)) (hnon 5 9 (by decide) (by decide)) hs9h
  -- Step 10: l6
  unfold s10 at hs10
  have hs10' := anyR_sound 5 ((gc.toFin (label 5)).val + 1) n _ (by omega) hs10 (gc.toFin (label 6)).val (by omega) (gc.toFin (label 6)).isLt
  rw [hz] at hs10'
  obtain ⟨st10a, hst10a, hs10a⟩ := withAdj_sound hSym hCard hst9 (hne 6 5 (by decide)) (hadj 6 5 (by decide) (by decide)) hs10'
  obtain ⟨st10b, hst10b, hs10b⟩ := withAdj_sound hSym hCard hst10a (hne 6 7 (by decide)) (hadj 6 7 (by decide) (by decide)) hs10a
  obtain ⟨st10, hst10, hs10c⟩ := withAdj_sound hSym hCard hst10b (hne 6 8 (by decide)) (hadj 6 8 (by decide) (by decide)) hs10b
  have h0_ok := okNon_true hst10 (hne 6 0 (by decide)) (hnon 6 0 (by decide) (by decide))
  have h1_ok := okNon_true hst10 (hne 6 1 (by decide)) (hnon 6 1 (by decide) (by decide))
  have h2_ok := okNon_true hst10 (hne 6 2 (by decide)) (hnon 6 2 (by decide) (by decide))
  have h3_ok := okNon_true hst10 (hne 6 3 (by decide)) (hnon 6 3 (by decide) (by decide))
  have h4_ok := okNon_true hst10 (hne 6 4 (by decide)) (hnon 6 4 (by decide) (by decide))
  have h10_ok := okNon_true hst10 (hne 6 10 (by decide)) (hnon 6 10 (by decide) (by decide))
  have h9_ok := okNon_true hst10 (hne 6 9 (by decide)) (hnon 6 9 (by decide) (by decide))
  simp [h0_ok, h1_ok, h2_ok, h3_ok, h4_ok, h10_ok, h9_ok] at hs10c

end FokamB
