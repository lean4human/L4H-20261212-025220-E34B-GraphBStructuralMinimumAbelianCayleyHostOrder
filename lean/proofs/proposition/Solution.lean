import Target
import Verifier
import ChecksA
import ChecksB
import AbelianClass

private lemma no_emb_of_orbit {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {n : Nat} (gc : FokamB.GroupCode Γ n) (hcard : Fintype.card Γ = n)
    (reps : List Nat)
    (horbit : ∀ x : Γ, x ≠ 0 → ∃ e : Γ ≃+ Γ, (gc.toFin (e x)).val ∈ reps)
    (hchecks : ∀ l1 ∈ reps, ∀ x : Nat, 1 ≤ x → x < n →
      ∃ lo hi, lo ≤ x ∧ x < hi ∧ hi ≤ n ∧
        FokamB.s2 n (n - 9) gc.sub gc.neg l1 lo hi = false)
    (h : FokamB.HasBEmb Γ) : False := by
  rcases h.translate_zero with ⟨S, label, hl0, h0, hSym, hInj, hAdj⟩
  have h1ne : label 1 ≠ 0 := by
    intro h1
    have h01 : (1 : Fin 11) = 0 := hInj (h1.trans hl0.symm)
    exact absurd h01 (by decide)
  rcases horbit (label 1) h1ne with ⟨e, he⟩
  refine FokamB.HasBEmb.no_emb_of_all_l2 gc hcard (gc.toFin (e (label 1))).val
    (hchecks _ he) (e.symm ⁻¹' S) (fun u => e (label u))
    (by simp [hl0]) rfl
    (by simpa [Set.mem_preimage] using h0)
    (fun s => by simp only [Set.mem_preimage, map_neg]; exact hSym (e.symm s))
    (e.injective.comp hInj) ?_
  intro u v huv
  have hsub : e.symm (e (label u) - e (label v)) = label u - label v := by
    rw [map_sub, e.symm_apply_apply, e.symm_apply_apply]
  simpa [Set.mem_preimage, hsub] using hAdj u v huv

private lemma no_emb_z16 : ¬ FokamB.HasBEmb (ZMod 16) :=
  no_emb_of_orbit (FokamB.gcZMod 16 (by decide)) (ZMod.card 16) [1, 2, 4, 8]
    FokamB.orbit_z16 (by
      intro l1 hl1 x hx1 hxn
      rcases List.mem_cons.mp hl1 with rfl | hl1
      · exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z16_1⟩
      · rcases List.mem_cons.mp hl1 with rfl | hl1
        · exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z16_2⟩
        · rcases List.mem_cons.mp hl1 with rfl | hl1
          · exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z16_4⟩
          · rcases List.mem_singleton.mp hl1 with rfl
            exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z16_8⟩)

private lemma no_emb_z17 : ¬ FokamB.HasBEmb (ZMod 17) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact no_emb_of_orbit (FokamB.gcZMod 17 (by decide)) (ZMod.card 17) [1]
    (fun x hx => by
      rcases FokamB.orbit_zmod_prime 17 x hx with ⟨e, he⟩
      exact ⟨e, by simp [FokamB.gcZMod, he, ZMod.val_one]⟩)
    (by
      intro l1 hl1 x hx1 hxn
      rcases List.mem_singleton.mp hl1 with rfl
      exact ⟨1, 17, hx1, hxn, le_rfl, FokamB.chk_z17_1⟩)

private lemma no_emb_z18 : ¬ FokamB.HasBEmb (ZMod 18) :=
  no_emb_of_orbit (FokamB.gcZMod 18 (by decide)) (ZMod.card 18) [1, 2, 3, 6, 9]
    FokamB.orbit_z18 (by
      intro l1 hl1 x hx1 hxn
      rcases List.mem_cons.mp hl1 with rfl | hl1
      · by_cases hlt : x < 9
        · exact ⟨1, 9, hx1, hlt, by omega, FokamB.chk_z18_1a⟩
        · exact ⟨9, 18, by omega, hxn, le_rfl, FokamB.chk_z18_1b⟩
      · rcases List.mem_cons.mp hl1 with rfl | hl1
        · exact ⟨1, 18, hx1, hxn, le_rfl, FokamB.chk_z18_2⟩
        · rcases List.mem_cons.mp hl1 with rfl | hl1
          · exact ⟨1, 18, hx1, hxn, le_rfl, FokamB.chk_z18_3⟩
          · rcases List.mem_cons.mp hl1 with rfl | hl1
            · exact ⟨1, 18, hx1, hxn, le_rfl, FokamB.chk_z18_6⟩
            · rcases List.mem_singleton.mp hl1 with rfl
              exact ⟨1, 18, hx1, hxn, le_rfl, FokamB.chk_z18_9⟩)

private lemma no_emb_z19 : ¬ FokamB.HasBEmb (ZMod 19) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact no_emb_of_orbit (FokamB.gcZMod 19 (by decide)) (ZMod.card 19) [1]
    (fun x hx => by
      rcases FokamB.orbit_zmod_prime 19 x hx with ⟨e, he⟩
      exact ⟨e, by simp [FokamB.gcZMod, he, ZMod.val_one]⟩)
    (by
      intro l1 hl1 x hx1 hxn
      rcases List.mem_singleton.mp hl1 with rfl
      by_cases hlt : x < 10
      · exact ⟨1, 10, hx1, hlt, by omega, FokamB.chk_z19_1a⟩
      · exact ⟨10, 19, by omega, hxn, le_rfl, FokamB.chk_z19_1b⟩)

private lemma no_emb_z82 : ¬ FokamB.HasBEmb (ZMod 8 × ZMod 2) :=
  no_emb_of_orbit (FokamB.gcProd2 8 2 (by decide)) (by simp [Fintype.card_prod, ZMod.card])
    [1, 2, 4, 5, 8, 9] FokamB.orbit_z82 (by
      intro l1 hl1 x hx1 hxn
      rcases List.mem_cons.mp hl1 with rfl | hl1
      · exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z82_1⟩
      · rcases List.mem_cons.mp hl1 with rfl | hl1
        · exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z82_2⟩
        · rcases List.mem_cons.mp hl1 with rfl | hl1
          · exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z82_4⟩
          · rcases List.mem_cons.mp hl1 with rfl | hl1
            · exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z82_5⟩
            · rcases List.mem_cons.mp hl1 with rfl | hl1
              · exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z82_8⟩
              · rcases List.mem_singleton.mp hl1 with rfl
                exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z82_9⟩)

private lemma no_emb_z44 : ¬ FokamB.HasBEmb (ZMod 4 × ZMod 4) :=
  no_emb_of_orbit (FokamB.gcProd2 4 4 (by decide)) (by simp [Fintype.card_prod, ZMod.card])
    [4, 8] FokamB.orbit_z44 (by
      intro l1 hl1 x hx1 hxn
      rcases List.mem_cons.mp hl1 with rfl | hl1
      · exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z44_4⟩
      · rcases List.mem_singleton.mp hl1 with rfl
        exact ⟨1, 16, hx1, hxn, le_rfl, FokamB.chk_z44_8⟩)

private lemma no_emb_z63 : ¬ FokamB.HasBEmb (ZMod 6 × ZMod 3) :=
  no_emb_of_orbit (FokamB.gcProd2 6 3 (by decide)) (by simp [Fintype.card_prod, ZMod.card])
    [1, 3, 6, 9] FokamB.orbit_z63 (by
      intro l1 hl1 x hx1 hxn
      rcases List.mem_cons.mp hl1 with rfl | hl1
      · exact ⟨1, 18, hx1, hxn, le_rfl, FokamB.chk_z63_1⟩
      · rcases List.mem_cons.mp hl1 with rfl | hl1
        · exact ⟨1, 18, hx1, hxn, le_rfl, FokamB.chk_z63_3⟩
        · rcases List.mem_cons.mp hl1 with rfl | hl1
          · exact ⟨1, 18, hx1, hxn, le_rfl, FokamB.chk_z63_6⟩
          · rcases List.mem_singleton.mp hl1 with rfl
            exact ⟨1, 18, hx1, hxn, le_rfl, FokamB.chk_z63_9⟩)

private lemma no_emb_z422 : ¬ FokamB.HasBEmb (ZMod 4 × ZMod 2 × ZMod 2) :=
  no_emb_of_orbit FokamB.gc422 (by simp [Fintype.card_prod, ZMod.card])
    [2, 4, 8, 10] FokamB.orbit_z422 (by
      intro l1 hl1 x hx1 hxn
      rcases List.mem_cons.mp hl1 with rfl | hl1
      · by_cases hlt : x < 8
        · exact ⟨1, 8, hx1, hlt, by omega, FokamB.chk_z422_2a⟩
        · exact ⟨8, 16, by omega, hxn, le_rfl, FokamB.chk_z422_2b⟩
      · rcases List.mem_cons.mp hl1 with rfl | hl1
        · by_cases hlt : x < 8
          · exact ⟨1, 8, hx1, hlt, by omega, FokamB.chk_z422_4a⟩
          · exact ⟨8, 16, by omega, hxn, le_rfl, FokamB.chk_z422_4b⟩
        · rcases List.mem_cons.mp hl1 with rfl | hl1
          · by_cases h1 : x < 4
            · exact ⟨1, 4, hx1, h1, by omega, FokamB.chk_z422_8a⟩
            · by_cases h2 : x < 6
              · exact ⟨4, 6, by omega, h2, by omega, FokamB.chk_z422_8b1⟩
              · by_cases h3 : x < 8
                · exact ⟨6, 8, by omega, h3, by omega, FokamB.chk_z422_8b2⟩
                · by_cases h4 : x < 12
                  · exact ⟨8, 12, by omega, h4, by omega, FokamB.chk_z422_8c1⟩
                  · exact ⟨12, 16, by omega, hxn, le_rfl, FokamB.chk_z422_8c2⟩
          · rcases List.mem_singleton.mp hl1 with rfl
            by_cases hlt : x < 8
            · exact ⟨1, 8, hx1, hlt, by omega, FokamB.chk_z422_10a⟩
            · exact ⟨8, 16, by omega, hxn, le_rfl, FokamB.chk_z422_10b⟩)

private lemma no_emb_z2222 : ¬ FokamB.HasBEmb (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := fun h => by
  rcases h.translate_zero with ⟨S, label, hl0, h0, hSym, hInj, hAdj⟩
  have h1ne : label 1 ≠ 0 := fun h1 => absurd (hInj (h1.trans hl0.symm)) (by decide)
  have h2ne : label 2 ≠ 0 := fun h2 => absurd (hInj (h2.trans hl0.symm)) (by decide)
  have h12 : label 1 ≠ label 2 := fun h12 => absurd (hInj h12) (by decide)
  rcases FokamB.orbit_z2222 (label 1) (label 2) h1ne h2ne h12 with ⟨e, he1, he2⟩
  refine FokamB.HasBEmb.no_emb_fixed_1_2 FokamB.gc2222
    (by simp [Fintype.card_prod, ZMod.card]) FokamB.chk_z2222
    (e.symm ⁻¹' S) (fun u => e (label u))
    (by simp [hl0]) he1 he2
    (by simpa [Set.mem_preimage] using h0)
    (fun s => by simp only [Set.mem_preimage, map_neg]; exact hSym (e.symm s))
    (e.injective.comp hInj) ?_
  intro u v huv
  have hsub : e.symm (e (label u) - e (label v)) = label u - label v := by
    rw [map_sub, e.symm_apply_apply, e.symm_apply_apply]
  simpa [Set.mem_preimage, hsub] using hAdj u v huv

theorem wishpool_solution : wishpool_target_prop := by
  intro Γ _ _ h16 h20 hex
  have hEmb : FokamB.HasBEmb Γ := hex
  rcases FokamB.classify_abelian_16_19 Γ h16 h20 with
    h | h | h | h | h | h | h | h | h
  · rcases h with ⟨e⟩; exact no_emb_z16 (hEmb.of_addEquiv e)
  · rcases h with ⟨e⟩; exact no_emb_z82 (hEmb.of_addEquiv e)
  · rcases h with ⟨e⟩; exact no_emb_z44 (hEmb.of_addEquiv e)
  · rcases h with ⟨e⟩; exact no_emb_z422 (hEmb.of_addEquiv e)
  · rcases h with ⟨e⟩; exact no_emb_z2222 (hEmb.of_addEquiv e)
  · rcases h with ⟨e⟩; exact no_emb_z17 (hEmb.of_addEquiv e)
  · rcases h with ⟨e⟩; exact no_emb_z18 (hEmb.of_addEquiv e)
  · rcases h with ⟨e⟩; exact no_emb_z63 (hEmb.of_addEquiv e)
  · rcases h with ⟨e⟩; exact no_emb_z19 (hEmb.of_addEquiv e)
