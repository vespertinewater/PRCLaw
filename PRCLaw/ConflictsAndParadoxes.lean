/-
  PRCLaw/ConflictsAndParadoxes.lean
  Machine-Checked Discovery and Proofs of Structural Normative Conflicts, Priority Cycles,
  Domain Gaps, and Liquidation Impossibility in Literal/Naive Interpretations of the PRC Civil Code
  《民法典》动产担保竞存规则的规范矛盾、顺位循环悖论与清算不可能性定理
-/

import PRCLaw.CivilCodeSecurity

namespace PRCLaw.ConflictsAndParadoxes

open PRCLaw.CivilCodeSecurity

/-!
  =============================================================================
  1. Pathology I: Direct Normative Contradiction Between Literal Art. 403 and Art. 414(1)(2)
     第403条字面主观对抗规则与第414条第1款第2项客观登记优序规则的直接冲突
  =============================================================================
-/

/-- Canonical witness: Unregistered chattel mortgage A (created at t = 1). -/
def claimA_unreg : SecurityClaim := {
  id := 1
  label := "Creditor A (Unregistered Chattel Mortgage, t_contract=1)"
  kind := .chattelMortgage
  principal := 100
  contractTime := 1
  regTime := none
  delivTime := none
  pmsiRole := .none
  collateralAcqTime := 0
}

/-- Canonical witness: Subsequent registered chattel mortgage B (created & registered at t = 2),
    who knew of A's prior unregistered mortgage contract (mala fide). -/
def claimB_reg_malafide : SecurityClaim := {
  id := 2
  label := "Creditor B (Mala Fide Registered Chattel Mortgage, t_reg=2)"
  kind := .chattelMortgage
  principal := 100
  contractTime := 2
  regTime := some 2
  delivTime := none
  pmsiRole := .none
  collateralAcqTime := 0
}

/-- Canonical witness: Subsequent registered chattel mortgage C (created & registered at t = 3),
    who is bona fide with respect to unregistered A (only sees public registry showing B). -/
def claimC_reg_bonafide : SecurityClaim := {
  id := 3
  label := "Creditor C (Bona Fide Registered Chattel Mortgage, t_reg=3)"
  kind := .chattelMortgage
  principal := 100
  contractTime := 3
  regTime := some 3
  delivTime := none
  pmsiRole := .none
  collateralAcqTime := 0
}

/-- Epistemic environment where B knows of A (`env 2 1 = true`), while C does NOT know of A (`env 3 1 = false`). -/
def envBKnowsA : EpistemicEnv :=
  fun x y => if x == 2 && y == 1 then true else false

/-- Theorem 1 (Pathology I — Direct Statutory Conflict Between Literal Art. 403 and Art. 414(1)(2)):
    Under `envBKnowsA`, literal application of Art. 403 to competing mortgagees grants `A ≻ B`,
    whereas objective Art. 414(1)(2) grants `B ≻ A`. Consequently, no asymmetric priority relation `R`
    can simultaneously satisfy both `LiteralArt403Priority` and `Art414StrictPriority`. -/
theorem pathology1_art403_art414_contradiction :
    LiteralArt403Priority envBKnowsA claimA_unreg claimB_reg_malafide ∧
    Art414StrictPriority claimB_reg_malafide claimA_unreg := by
  constructor
  · simp [LiteralArt403Priority, isRegistrableKind, claimA_unreg, claimB_reg_malafide, envBKnowsA]
  · simp [Art414StrictPriority, isRegistrableKind, claimA_unreg, claimB_reg_malafide]

theorem no_asymmetric_union_art403_art414
    (R : SecurityClaim → SecurityClaim → Prop)
    (hAsymm : ∀ x y, R x y → ¬ R y x)
    (h403 : ∀ x y, LiteralArt403Priority envBKnowsA x y → R x y)
    (h414 : ∀ x y, Art414StrictPriority x y → R x y) :
    False := by
  have ⟨p1, p2⟩ := pathology1_art403_art414_contradiction
  exact hAsymm _ _ (h403 _ _ p1) (h414 _ _ p2)

/-!
  =============================================================================
  2. Pathology II: The Subjective Good-Faith 3-Party Priority Cycle (A ≻ B ≻ C ≻ A)
     主观善意修正方案诱发的三方顺位循环悖论（龙俊—高圣平—Gilmore循环定理）
  =============================================================================
-/

/-- Hypothetical Doctrinal Harmonization I ("Subjective Good-Faith Registration Priority"):
    Attempt to resolve Pathology I by modifying Art. 414(1)(2) so that a subsequent registered
    mortgagee beats an earlier unregistered mortgagee *only if* bona fide (`env c1.id c2.id = false`),
    while losing to the earlier unregistered mortgagee if mala fide (`env c2.id c1.id = true`). -/
def SubjectiveMortgagePriority (env : EpistemicEnv) (c1 c2 : SecurityClaim) : Prop :=
  isRegistrableKind c1.kind = true ∧
  isRegistrableKind c2.kind = true ∧
  ( -- (a) Both registered: earlier registration wins
    (∃ t1 t2, c1.regTime = some t1 ∧ c2.regTime = some t2 ∧ t1 < t2) ∨
    -- (b) c1 registered, c2 unregistered, and c1 is bona fide wrt c2
    (c1.regTime.isSome = true ∧ c2.regTime = none ∧ env c1.id c2.id = false) ∨
    -- (c) c1 unregistered, c2 registered later, and c2 is mala fide wrt c1
    (c1.regTime = none ∧ c2.regTime.isSome = true ∧ c1.contractTime < c2.contractTime ∧ env c2.id c1.id = true)
  )

/-- Theorem 2 (Pathology II — Subjective Good-Faith Induces a Strict 3-Cycle):
    Under `SubjectiveMortgagePriority`, creditors A (unregistered, t=1), B (registered t=2, mala fide wrt A),
    and C (registered t=3, bona fide wrt A) form a strict circular priority loop:
    `A ≻ B`, `B ≻ C`, and `C ≻ A`. -/
theorem pathology2_subjective_mortgage_3cycle :
    SubjectiveMortgagePriority envBKnowsA claimA_unreg claimB_reg_malafide ∧
    SubjectiveMortgagePriority envBKnowsA claimB_reg_malafide claimC_reg_bonafide ∧
    SubjectiveMortgagePriority envBKnowsA claimC_reg_bonafide claimA_unreg := by
  refine ⟨?_, ?_, ?_⟩
  · simp [SubjectiveMortgagePriority, isRegistrableKind, claimA_unreg, claimB_reg_malafide, envBKnowsA]
  · refine ⟨rfl, rfl, Or.inl ⟨2, 3, rfl, rfl, by decide⟩⟩
  · simp [SubjectiveMortgagePriority, isRegistrableKind, claimC_reg_bonafide, claimA_unreg, envBKnowsA]

/-!
  =============================================================================
  3. Pathology III (Original Discovery): The Cross-Security Art. 415 / SPC Art. 54 Gap
     and Universal Impossibility of Subjective Pledge Subordination
     第415条与《担保制度解释》第54条遗留漏洞：未登记抵押权与后设立恶意动产质权的跨担保循环定理
  =============================================================================
-/

/-- Witness: Mala fide chattel pledgee P taking possession/delivery at t = 2, knowing of A's
    prior unregistered mortgage at t = 1. (Note: SPC Interpretation Art. 54 enumerates buyers,
    lessees, execution creditors, and bankruptcy, omitting chattel pledgees!) -/
def claimP_pledge_malafide : SecurityClaim := {
  id := 2
  label := "Creditor P (Mala Fide Chattel Pledgee, t_deliv=2)"
  kind := .chattelPledge
  principal := 100
  contractTime := 2
  regTime := none
  delivTime := some 2
  pmsiRole := .none
  collateralAcqTime := 0
}

/-- Theorem 3a (Syntactic Domain Gap in Civil Code Art. 415):
    Because Art. 415 compares `regTime` of a mortgage against `delivTime` of a pledge,
    literal Art. 415 yields NEITHER `A ≻ P` NOR `P ≻ A` when mortgage `A` is unregistered (`regTime = none`). -/
theorem pathology3a_art415_unregistered_mortgage_gap :
    ¬ Art415LiteralTimePriority claimA_unreg claimP_pledge_malafide ∧
    ¬ Art415LiteralTimePriority claimP_pledge_malafide claimA_unreg := by
  constructor <;> simp [Art415LiteralTimePriority, isRegistrableKind, claimA_unreg, claimP_pledge_malafide]

/-- Theorem 3b (Cross-Security 3-Cycle Under Subjective Pledge Rule):
    Even when mortgage-vs-mortgage priority is strictly objective (`Art414StrictPriority`),
    if a court fills the Art. 415 / SPC Art. 54 gap by analogizing a mala fide pledgee `P` to a
    mala fide buyer/lessee under SPC Art. 54(1)–(2) (granting `A_unreg ≻ P`), then combining with
    a subsequent registered mortgagee `C` (`t_reg = 3`) creates the cross-security cycle:
      `A_unreg ≻ P` (by subjective Art. 403 / Art. 54 analogy),
      `P ≻ C_reg`   (by Art. 415 objective timestamp: `t_deliv(P)=2 < 3=t_reg(C)`),
      `C_reg ≻ A_unreg` (by Art. 414(1)(2) objective registration rule)! -/
theorem pathology3b_cross_security_pledge_3cycle :
    LiteralArt403Priority envBKnowsA claimA_unreg claimP_pledge_malafide ∧
    Art415LiteralTimePriority claimP_pledge_malafide claimC_reg_bonafide ∧
    Art414StrictPriority claimC_reg_bonafide claimA_unreg := by
  refine ⟨?_, ?_, ?_⟩
  · simp [LiteralArt403Priority, isRegistrableKind, claimA_unreg, claimP_pledge_malafide, envBKnowsA]
  · right
    refine ⟨rfl, rfl, 2, 3, rfl, rfl, by decide⟩
  · simp [Art414StrictPriority, isRegistrableKind, claimC_reg_bonafide, claimA_unreg]

/-- Theorem 3c (Universal Structural Necessity Theorem for Art. 415):
    Let `R` be ANY strict partial order (irreflexive and transitive) over `SecurityClaim` that
    faithfully implements `Art414StrictPriority` and `Art415LiteralTimePriority`.
    Then for ANY unregistered registrable security `mUnreg` and ANY validly delivered pledge `p`,
    `mUnreg` can NEVER outrank `p` (`¬ R mUnreg p`)!
    Proof idea: Construct a hypothetical future registered mortgage `mFuture` registered at `tDeliv + 1`;
    then `p ≻ mFuture` by Art. 415 and `mFuture ≻ mUnreg` by Art. 414(1)(2), so `mUnreg ≻ p` would violate acyclicity! -/
theorem art415_acyclic_closure_forbids_unreg_over_pledge
    (R : SecurityClaim → SecurityClaim → Prop)
    (hIrrefl : ∀ x, ¬ R x x)
    (hTrans : ∀ x y z, R x y → R y z → R x z)
    (h414 : ∀ x y, Art414StrictPriority x y → R x y)
    (h415 : ∀ x y, Art415LiteralTimePriority x y → R x y)
    (mUnreg p : SecurityClaim)
    (hMKind : isRegistrableKind mUnreg.kind = true)
    (hMUnreg : mUnreg.regTime = none)
    (hPKind : p.kind = .chattelPledge)
    (tDeliv : Timestamp)
    (hPDeliv : p.delivTime = some tDeliv) :
    ¬ R mUnreg p := by
  intro hMuP
  let mFuture : SecurityClaim := {
    id := mUnreg.id + p.id + 1
    label := "Hypothetical Subsequent Registered Mortgage"
    kind := .chattelMortgage
    principal := 1
    contractTime := tDeliv + 1
    regTime := some (tDeliv + 1)
    delivTime := none
    pmsiRole := .none
    collateralAcqTime := 0
  }
  have hPMf : R p mFuture := by
    apply h415
    right
    exact ⟨hPKind, rfl, tDeliv, tDeliv + 1, hPDeliv, rfl, Nat.lt_succ_self tDeliv⟩
  have hMfMu : R mFuture mUnreg := by
    apply h414
    refine ⟨rfl, hMKind, Or.inr ⟨rfl, hMUnreg⟩⟩
  have hCycle : R mUnreg mUnreg := hTrans _ _ _ (hTrans _ _ _ hMuP hPMf) hMfMu
  exact hIrrefl mUnreg hCycle

/-!
  =============================================================================
  4. Pathology IV: Dual PMSI Self-Referential Mutual Priority Under Literal Art. 416
     第416条与《担保制度解释》第57条双价款超级优先权（出卖人 vs 融资贷款人）互锁矛盾
  =============================================================================
-/

/-- Witness: Bank L finances 40% down-payment of equipment delivered to debtor at t = 10,
    registering a purchase-money chattel mortgage at t = 13 (within 10-day grace period). -/
def claimL_lenderPMSI : SecurityClaim := {
  id := 10
  label := "Bank L (Lender PMSI, SPC Art. 57(1)(2), t_reg=13 <= 10+10)"
  kind := .chattelMortgage
  principal := 40
  contractTime := 10
  regTime := some 13
  delivTime := none
  pmsiRole := .lender
  collateralAcqTime := 10
}

/-- Witness: Seller S defers 60% balance of the same equipment delivered at t = 10,
    retaining title / registering PMSI at t = 16 (also within 10-day grace period). -/
def claimS_sellerPMSI : SecurityClaim := {
  id := 11
  label := "Seller S (Seller PMSI, SPC Art. 57(1)(1), t_reg=16 <= 10+10)"
  kind := .retentionOfTitle
  principal := 60
  contractTime := 10
  regTime := some 16
  delivTime := none
  pmsiRole := .seller
  collateralAcqTime := 10
}

/-- Theorem 4 (Pathology IV — Literal Art. 416 Fails Asymmetry on Competing PMSIs):
    Both `claimL_lenderPMSI` and `claimS_sellerPMSI` satisfy every statutory requirement of
    Civil Code Art. 416 & SPC Interpretation Art. 57(1), and neither is a possessory lien.
    Literal Art. 416 ("优先于抵押物买受人的其他担保物权人受偿，但是留置权人除外") simultaneously
    entails `L ≻ S` and `S ≻ L`! -/
theorem pathology4_dual_pmsi_mutual_priority :
    Art416LiteralPriority claimL_lenderPMSI claimS_sellerPMSI ∧
    Art416LiteralPriority claimS_sellerPMSI claimL_lenderPMSI := by
  constructor
  · simp [Art416LiteralPriority, IsPerfectedPMSI, isPerfectedPMSIBool, isRegistrableKind,
          IsValidSecurity, claimL_lenderPMSI, claimS_sellerPMSI]
  · simp [Art416LiteralPriority, IsPerfectedPMSI, isPerfectedPMSIBool, isRegistrableKind,
          IsValidSecurity, claimL_lenderPMSI, claimS_sellerPMSI]

/-!
  =============================================================================
  5. Pathology V: Simultaneous Timestamp Granularity Tie & General Economic Impossibility Theorem
     同粒度时间戳竞存空白与顺位循环下的清算分配不可能性定理
  =============================================================================
-/

def claimM_t5 : SecurityClaim := {
  id := 20, label := "Mortgage Registered on Day 5", kind := .chattelMortgage,
  principal := 100, contractTime := 5, regTime := some 5, delivTime := none,
  pmsiRole := .none, collateralAcqTime := 0
}

def claimP_t5 : SecurityClaim := {
  id := 21, label := "Pledge Delivered on Day 5", kind := .chattelPledge,
  principal := 100, contractTime := 5, regTime := none, delivTime := some 5,
  pmsiRole := .none, collateralAcqTime := 0
}

/-- Theorem 5a (Simultaneous Publicity Gap in Art. 415):
    When registration and delivery occur within the same timestamp granule (`t = 5`),
    literal Art. 415 neither ranks `M ≻ P` nor `P ≻ M` (and lacks Art. 414(1)(3)'s pro rata clause). -/
theorem pathology5_simultaneous_timestamp_gap :
    ¬ Art415LiteralTimePriority claimM_t5 claimP_t5 ∧
    ¬ Art415LiteralTimePriority claimP_t5 claimM_t5 := by
  constructor <;> simp [Art415LiteralTimePriority, isRegistrableKind, claimM_t5, claimP_t5]

/-- Theorem 5b (Fundamental Economic Impossibility Theorem for Circular Priority):
    Suppose three claims with positive principals `d1, d2, d3 > 0` stand in a strict priority cycle
    `R 1 2`, `R 2 3`, `R 3 1`. Let `V` be ANY positive collateral liquidation proceeds that cannot
    pay all three claims in full (`0 < V` and `V < d1 + d2 + d3`).
    Then NO payout vector `(p1, p2, p3)` can simultaneously satisfy:
      1. Budget exhaustion: `p1 + p2 + p3 = V`
      2. Claim upper bounds: `p1 ≤ d1 ∧ p2 ≤ d2 ∧ p3 ≤ d3`
      3. Strict priority satisfaction ("senior paid in full before junior receives positive payout"):
         `(p2 > 0 → p1 = d1) ∧ (p3 > 0 → p2 = d2) ∧ (p1 > 0 → p3 = d3)`. -/
theorem cycle_waterfall_impossibility
    (d1 d2 d3 V p1 p2 p3 : Nat)
    (_hd1 : 0 < d1) (_hd2 : 0 < d2) (_hd3 : 0 < d3)
    (hVpos : 0 < V)
    (hVscarce : V < d1 + d2 + d3)
    (hBudget : p1 + p2 + p3 = V)
    (hPrio12 : 0 < p2 → p1 = d1)
    (hPrio23 : 0 < p3 → p2 = d2)
    (hPrio31 : 0 < p1 → p3 = d3) :
    False := by
  have hAtLeastOnePos : 0 < p1 ∨ 0 < p2 ∨ 0 < p3 := by
    omega
  rcases hAtLeastOnePos with hp1 | hp2 | hp3
  · have hp3 : p3 = d3 := hPrio31 hp1
    have hp2 : p2 = d2 := hPrio23 (by omega)
    have hp1Full : p1 = d1 := hPrio12 (by omega)
    omega
  · have hp1Full : p1 = d1 := hPrio12 hp2
    have hp3 : p3 = d3 := hPrio31 (by omega)
    have hp2Full : p2 = d2 := hPrio23 (by omega)
    omega
  · have hp2Full : p2 = d2 := hPrio23 hp3
    have hp1Full : p1 = d1 := hPrio12 (by omega)
    have hp3Full : p3 = d3 := hPrio31 (by omega)
    omega

end PRCLaw.ConflictsAndParadoxes
