/-
  PRCLaw/VerifiedRepair.lean
  Constructive Resolution: Three-Stage Separation & Stratified Lexicographic Priority Algebra (3S-SLPA)
  with Machine-Verified Meta-Theorems (Strict Weak Order, Arbitrary-k Acyclicity, Completeness,
  Statutory Fidelity, End-to-End n-Claim Waterfall Conservation & Senior-First Priority, and
  n-Creditor Art. 409(1) Contractual Subordination Carve-Out Soundness)
  三阶分离与分层字典序顺位代数（3S-SLPA）及端到端清算瀑布与顺位让与算子的形式化验证
-/

import PRCLaw.CivilCodeSecurity

namespace PRCLaw.VerifiedRepair

open PRCLaw.CivilCodeSecurity

/-!
  =============================================================================
  1. Stage 1 Verification: In Rem Encumbrance Extinguishment vs. Survival
     第一阶段（物权追及与涤除）：正常经营买受人（第404条、解释第56条）与一般受让人（解释第54条第1项）
  =============================================================================
-/

/-- Theorem S1-0 (Post-Transfer Security Cannot Retroactively Bind Prior Buyer): -/
theorem stage1_post_transfer_registrable_does_not_survive
    (env : EpistemicEnv) (c : SecurityClaim) (b : BuyerAcquisition)
    (hRegKind : isRegistrableKind c.kind = true)
    (hAfter : b.acquiredTime < c.contractTime) :
    encumbranceSurvivesTransfer env c b = false := by
  have hNotLe : ¬ (c.contractTime ≤ b.acquiredTime) := Nat.not_le_of_gt hAfter
  simp [encumbranceSurvivesTransfer, hRegKind, hNotLe]

/-- Theorem S1-A (Art. 404 BIOCB Super-Clears Even Prior Registered Mortgages): -/
theorem stage1_biocb_extinguishes_registered_mortgage
    (env : EpistemicEnv) (c : SecurityClaim) (b : BuyerAcquisition)
    (hRegKind : isRegistrableKind c.kind = true)
    (hBIOCB : isQualifiedBIOCB b = true) :
    encumbranceSurvivesTransfer env c b = false := by
  by_cases hLe : c.contractTime ≤ b.acquiredTime
  · simp [encumbranceSurvivesTransfer, hRegKind, hLe, hBIOCB]
  · simp [encumbranceSurvivesTransfer, hRegKind, hLe]

/-- Theorem S1-B (SPC Interpretation Art. 56(2) Production Equipment Exception): -/
theorem stage1_spc56_equipment_preserves_prior_registered_mortgage
    (env : EpistemicEnv) (c : SecurityClaim) (b : BuyerAcquisition)
    (hRegKind : isRegistrableKind c.kind = true)
    (hCreatedPrior : c.contractTime ≤ b.acquiredTime)
    (hEquip : b.isProductionEquipment = true)
    (hPoss : b.tookPossession = true)
    (tReg : Timestamp)
    (hReg : c.regTime = some tReg)
    (hPrior : tReg ≤ b.acquiredTime) :
    encumbranceSurvivesTransfer env c b = true := by
  have hNotBIOCB : isQualifiedBIOCB b = false := by
    simp [isQualifiedBIOCB, hEquip]
  simp [encumbranceSurvivesTransfer, hRegKind, hCreatedPrior, hNotBIOCB, hPoss, hReg, hPrior]

/-!
  =============================================================================
  2. Stage 2: Stratified Lexicographic Priority Algebra (3S-SLPA Stage 2)
     第二阶段（竞存债权人顺位排序）：结合设立效力（IsValidSecurity）的分层字典序顺位代数
  =============================================================================
-/

inductive PMSITiePolicy where
  | timeOrder
  | sellerFirst
  deriving DecidableEq, Repr

abbrev RankKey := Nat × Nat × Nat

/-- Map every security claim `c` to its canonical `RankKey` under `policy`, strictly enforcing
    statutory creation/attachment validity (`isValidSecurityBool`):
    - Tier 0 `(0, 0, 0)`: Valid Possessory Lien (`possessoryLien` with `delivTime.isSome`, Arts. 447, 456)
    - Tier 1 `(1, sub, tReg)`: Perfected PMSI within 10-day grace period (Art. 416, SPC Art. 57)
    - Tier 2 `(2, 0, tPub)`: Valid publicized non-PMSI security (Arts. 414(1)(1)–(2), 415, 429)
    - Tier 3 `(3, 0, 0)`: Valid unpublicized registrable security (Arts. 403, 414(1)(3))
    - Tier 4 `(4, 0, 0)`: Unattached / invalid claim (`!isValidSecurityBool c`, excluded from waterfall). -/
def rankKey (policy : PMSITiePolicy) (c : SecurityClaim) : RankKey :=
  if !isValidSecurityBool c then
    (4, 0, 0)
  else if c.kind == .possessoryLien then
    (0, 0, 0)
  else if isPerfectedPMSIBool c then
    let tReg := c.regTime.getD 0
    let sub := match policy with
      | .timeOrder => 0
      | .sellerFirst =>
          match c.pmsiRole with
          | .seller | .lessor => 0
          | _ => 1
    (1, sub, tReg)
  else
    match publicityTime c with
    | some tPub => (2, 0, tPub)
    | none      => (3, 0, 0)

def RankKeyLt (k1 k2 : RankKey) : Prop :=
  k1.1 < k2.1 ∨
  (k1.1 = k2.1 ∧ k1.2.1 < k2.2.1) ∨
  (k1.1 = k2.1 ∧ k1.2.1 = k2.2.1 ∧ k1.2.2 < k2.2.2)

instance decRankKeyLt (k1 k2 : RankKey) : Decidable (RankKeyLt k1 k2) := by
  unfold RankKeyLt
  infer_instance

theorem rankKeyLt_irrefl (k : RankKey) : ¬ RankKeyLt k k := by
  unfold RankKeyLt; omega

theorem rankKeyLt_asymm {k1 k2 : RankKey} (h : RankKeyLt k1 k2) : ¬ RankKeyLt k2 k1 := by
  unfold RankKeyLt at h ⊢; omega

theorem rankKeyLt_trans {k1 k2 k3 : RankKey} (h12 : RankKeyLt k1 k2) (h23 : RankKeyLt k2 k3) :
    RankKeyLt k1 k3 := by
  unfold RankKeyLt at h12 h23 ⊢; omega

def SLPAPriority (policy : PMSITiePolicy) (c1 c2 : SecurityClaim) : Prop :=
  RankKeyLt (rankKey policy c1) (rankKey policy c2)

def SLPAProRataEquiv (policy : PMSITiePolicy) (c1 c2 : SecurityClaim) : Prop :=
  rankKey policy c1 = rankKey policy c2

/-!
  =============================================================================
  3. Machine-Checked Order-Theoretic Soundness Theorems (Desiderata D1 & D2)
  =============================================================================
-/

theorem slpa_irrefl (policy : PMSITiePolicy) (c : SecurityClaim) :
    ¬ SLPAPriority policy c c :=
  rankKeyLt_irrefl _

theorem slpa_asymm (policy : PMSITiePolicy) {a b : SecurityClaim}
    (hab : SLPAPriority policy a b) : ¬ SLPAPriority policy b a :=
  rankKeyLt_asymm hab

theorem slpa_trans (policy : PMSITiePolicy) {a b c : SecurityClaim}
    (hab : SLPAPriority policy a b) (hbc : SLPAPriority policy b c) :
    SLPAPriority policy a c :=
  rankKeyLt_trans hab hbc

theorem slpa_no_3cycle (policy : PMSITiePolicy) (a b c : SecurityClaim) :
    ¬ (SLPAPriority policy a b ∧ SLPAPriority policy b c ∧ SLPAPriority policy c a) := by
  intro ⟨hab, hbc, hca⟩
  exact slpa_irrefl policy a (slpa_trans policy (slpa_trans policy hab hbc) hca)

inductive PriorityPath (policy : PMSITiePolicy) : SecurityClaim → SecurityClaim → Prop where
  | single {a b} : SLPAPriority policy a b → PriorityPath policy a b
  | step {a b c} : SLPAPriority policy a b → PriorityPath policy b c → PriorityPath policy a c

theorem priorityPath_implies_slpa (policy : PMSITiePolicy) {a b : SecurityClaim}
    (hp : PriorityPath policy a b) : SLPAPriority policy a b := by
  induction hp with
  | single h => exact h
  | step hab _ ih => exact slpa_trans policy hab ih

theorem slpa_no_k_cycle (policy : PMSITiePolicy) (a : SecurityClaim) :
    ¬ PriorityPath policy a a := by
  intro hp
  exact slpa_irrefl policy a (priorityPath_implies_slpa policy hp)

theorem slpa_trichotomy (policy : PMSITiePolicy) (a b : SecurityClaim) :
    SLPAPriority policy a b ∨ SLPAProRataEquiv policy a b ∨ SLPAPriority policy b a := by
  unfold SLPAPriority SLPAProRataEquiv RankKeyLt
  rcases hka : rankKey policy a with ⟨a1, a2, a3⟩
  rcases hkb : rankKey policy b with ⟨b1, b2, b3⟩
  by_cases h1 : a1 < b1
  · exact Or.inl (Or.inl h1)
  · by_cases h1' : b1 < a1
    · exact Or.inr (Or.inr (Or.inl h1'))
    · have he1 : a1 = b1 := by omega
      by_cases h2 : a2 < b2
      · exact Or.inl (Or.inr (Or.inl ⟨he1, h2⟩))
      · by_cases h2' : b2 < a2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he1.symm, h2'⟩)))
        · have he2 : a2 = b2 := by omega
          by_cases h3 : a3 < b3
          · exact Or.inl (Or.inr (Or.inr ⟨he1, he2, h3⟩))
          · by_cases h3' : b3 < a3
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨he1.symm, he2.symm, h3'⟩)))
            · have he3 : a3 = b3 := by omega
              exact Or.inr (Or.inl (by simp [he1, he2, he3]))

theorem slpa_equiv_refl (policy : PMSITiePolicy) (a : SecurityClaim) :
    SLPAProRataEquiv policy a a := rfl

theorem slpa_equiv_symm (policy : PMSITiePolicy) {a b : SecurityClaim}
    (h : SLPAProRataEquiv policy a b) : SLPAProRataEquiv policy b a := h.symm

theorem slpa_equiv_trans (policy : PMSITiePolicy) {a b c : SecurityClaim}
    (hab : SLPAProRataEquiv policy a b) (hbc : SLPAProRataEquiv policy b c) :
    SLPAProRataEquiv policy a c := hab.trans hbc

/-!
  =============================================================================
  4. Statutory Validity & Fidelity Theorems (证明 3S-SLPA 严格忠实于《民法典》各条款)
  =============================================================================
-/

theorem valid_claim_tier_lt_four (policy : PMSITiePolicy) (c : SecurityClaim)
    (hValid : IsValidSecurity c) : (rankKey policy c).1 < 4 := by
  unfold IsValidSecurity at hValid
  unfold rankKey
  simp [hValid]
  split
  · simp
  · split
    · simp
    · cases publicityTime c <;> simp

theorem slpa_valid_outranks_invalid (policy : PMSITiePolicy) (cValid cInvalid : SecurityClaim)
    (hValid : IsValidSecurity cValid)
    (hInvalid : isValidSecurityBool cInvalid = false) :
    SLPAPriority policy cValid cInvalid := by
  have hLt : (rankKey policy cValid).1 < 4 := valid_claim_tier_lt_four policy cValid hValid
  have hInvTier : (rankKey policy cInvalid).1 = 4 := by
    unfold rankKey; simp [hInvalid]
  unfold SLPAPriority RankKeyLt
  left; omega

theorem registrable_is_valid (c : SecurityClaim) (hReg : isRegistrableKind c.kind = true) :
    isValidSecurityBool c = true := by
  cases hk : c.kind <;> simp_all [isRegistrableKind, isValidSecurityBool]

/-- Fidelity to Art. 456 (with Art. 447 Possession Validity): -/
theorem slpa_fidelity_art456 (policy : PMSITiePolicy) (lien other : SecurityClaim)
    (hLien : lien.kind = .possessoryLien)
    (hLienValid : IsValidSecurity lien)
    (hOther : other.kind ≠ .possessoryLien) :
    SLPAPriority policy lien other := by
  unfold IsValidSecurity at hLienValid
  have hLKey : rankKey policy lien = (0, 0, 0) := by
    unfold rankKey; simp [hLienValid, hLien]
  have hOTier : 0 < (rankKey policy other).1 := by
    unfold rankKey
    cases hOV : isValidSecurityBool other
    · simp
    · simp [hOther]
      split
      · simp
      · cases publicityTime other <;> simp
  unfold SLPAPriority RankKeyLt
  rw [hLKey]
  left; exact hOTier

/-- Fidelity to Art. 416 & SPC Art. 57 (including Lex Specialis over Art. 415 Intervening Pledges): -/
theorem slpa_fidelity_art416 (policy : PMSITiePolicy) (pmsi other : SecurityClaim)
    (hPmsiNotLien : pmsi.kind ≠ .possessoryLien)
    (hPmsi : isPerfectedPMSIBool pmsi = true)
    (hOtherNotLien : other.kind ≠ .possessoryLien)
    (hOtherNotPmsi : isPerfectedPMSIBool other = false) :
    SLPAPriority policy pmsi other := by
  have hPV : isValidSecurityBool pmsi = true := perfectedPMSI_implies_valid pmsi hPmsi
  have hPTier : (rankKey policy pmsi).1 = 1 := by
    unfold rankKey; simp [hPV, hPmsiNotLien, hPmsi]
  have hOTier : 1 < (rankKey policy other).1 := by
    unfold rankKey
    cases hOV : isValidSecurityBool other
    · simp
    · simp [hOtherNotLien, hOtherNotPmsi]
      cases publicityTime other <;> simp
  unfold SLPAPriority RankKeyLt
  left; omega

/-- Fidelity to Art. 414(1)(1): Among non-PMSI registrable securities, earlier registration strictly wins. -/
theorem slpa_fidelity_art414_reg_time (policy : PMSITiePolicy) (m1 m2 : SecurityClaim)
    (hK1 : isRegistrableKind m1.kind = true)
    (hK2 : isRegistrableKind m2.kind = true)
    (hNP1 : isPerfectedPMSIBool m1 = false)
    (hNP2 : isPerfectedPMSIBool m2 = false)
    (t1 t2 : Timestamp)
    (hR1 : m1.regTime = some t1)
    (hR2 : m2.regTime = some t2)
    (hLt : t1 < t2) :
    SLPAPriority policy m1 m2 := by
  have hV1 : isValidSecurityBool m1 = true := registrable_is_valid m1 hK1
  have hV2 : isValidSecurityBool m2 = true := registrable_is_valid m2 hK2
  have hNL1 : m1.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK1; simp [isRegistrableKind] at hK1
  have hNL2 : m2.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK2; simp [isRegistrableKind] at hK2
  unfold SLPAPriority RankKeyLt rankKey publicityTime
  simp [hV1, hV2, hNL1, hNL2, hNP1, hNP2, hK1, hK2, hR1, hR2, hLt]

/-- Fidelity to Art. 414(1)(2): Any registered security strictly outranks any unregistered security. -/
theorem slpa_fidelity_art414_reg_over_unreg (policy : PMSITiePolicy) (mReg mUnreg : SecurityClaim)
    (hK1 : isRegistrableKind mReg.kind = true)
    (hK2 : isRegistrableKind mUnreg.kind = true)
    (tReg : Timestamp)
    (hR1 : mReg.regTime = some tReg)
    (hR2 : mUnreg.regTime = none) :
    SLPAPriority policy mReg mUnreg := by
  have hV1 : isValidSecurityBool mReg = true := registrable_is_valid mReg hK1
  have hV2 : isValidSecurityBool mUnreg = true := registrable_is_valid mUnreg hK2
  have hNL1 : mReg.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK1; simp [isRegistrableKind] at hK1
  have hNL2 : mUnreg.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK2; simp [isRegistrableKind] at hK2
  have hNP2 : isPerfectedPMSIBool mUnreg = false := by simp [isPerfectedPMSIBool, hR2]
  have hT1 : (rankKey policy mReg).1 ≤ 2 := by
    unfold rankKey publicityTime
    simp [hV1, hNL1, hK1, hR1]
    split <;> simp
  have hT2 : (rankKey policy mUnreg).1 = 3 := by
    unfold rankKey publicityTime
    simp [hV2, hNL2, hNP2, hK2, hR2]
  unfold SLPAPriority RankKeyLt
  left; omega

/-- Fidelity to Art. 414(1)(3): Any two unregistered registrable securities fall in the exact same pro-rata class. -/
theorem slpa_fidelity_art414_unreg_prorata (policy : PMSITiePolicy) (u1 u2 : SecurityClaim)
    (hK1 : isRegistrableKind u1.kind = true)
    (hK2 : isRegistrableKind u2.kind = true)
    (hR1 : u1.regTime = none)
    (hR2 : u2.regTime = none) :
    SLPAProRataEquiv policy u1 u2 := by
  have hV1 : isValidSecurityBool u1 = true := registrable_is_valid u1 hK1
  have hV2 : isValidSecurityBool u2 = true := registrable_is_valid u2 hK2
  have hNL1 : u1.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK1; simp [isRegistrableKind] at hK1
  have hNL2 : u2.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK2; simp [isRegistrableKind] at hK2
  have hNP1 : isPerfectedPMSIBool u1 = false := by simp [isPerfectedPMSIBool, hR1]
  have hNP2 : isPerfectedPMSIBool u2 = false := by simp [isPerfectedPMSIBool, hR2]
  unfold SLPAProRataEquiv rankKey publicityTime
  simp [hV1, hV2, hNL1, hNL2, hNP1, hNP2, hK1, hK2, hR1, hR2]

/-- Fidelity to Art. 415(a): Registered non-PMSI mortgage vs. delivered pledge ranks strictly by publicity timestamp. -/
theorem slpa_fidelity_art415_time_order (policy : PMSITiePolicy) (mReg p : SecurityClaim)
    (hMK : isRegistrableKind mReg.kind = true)
    (hNP : isPerfectedPMSIBool mReg = false)
    (tReg tDeliv : Timestamp)
    (hMR : mReg.regTime = some tReg)
    (hPK : p.kind = .chattelPledge)
    (hPD : p.delivTime = some tDeliv) :
    (tReg < tDeliv → SLPAPriority policy mReg p) ∧
    (tDeliv < tReg → SLPAPriority policy p mReg) ∧
    (tReg = tDeliv → SLPAProRataEquiv policy mReg p) := by
  have hV1 : isValidSecurityBool mReg = true := registrable_is_valid mReg hMK
  have hV2 : isValidSecurityBool p = true := by simp [isValidSecurityBool, hPK, hPD]
  have hNL1 : mReg.kind ≠ .possessoryLien := by intro hc; rw [hc] at hMK; simp [isRegistrableKind] at hMK
  have hCR : isRegistrableKind .chattelPledge = false := rfl
  have hNP2 : isPerfectedPMSIBool p = false := by simp [isPerfectedPMSIBool, hPK, hCR]
  refine ⟨?_, ?_, ?_⟩
  · intro hLt
    unfold SLPAPriority RankKeyLt rankKey publicityTime
    simp [hV1, hV2, hNL1, hPK, hCR, hNP, hNP2, hMR, hPD, hMK, hLt]
  · intro hLt
    unfold SLPAPriority RankKeyLt rankKey publicityTime
    simp [hV1, hV2, hNL1, hPK, hCR, hNP, hNP2, hMR, hPD, hMK, hLt]
  · intro hEq
    unfold SLPAProRataEquiv rankKey publicityTime
    simp [hV1, hV2, hNL1, hPK, hCR, hNP, hNP2, hMR, hPD, hMK, hEq]

/-- Fidelity to Art. 415(b) + Resolution of Pathology III: -/
theorem slpa_fidelity_art415_pledge_over_unreg (policy : PMSITiePolicy) (p mUnreg : SecurityClaim)
    (hPK : p.kind = .chattelPledge)
    (tDeliv : Timestamp)
    (hPD : p.delivTime = some tDeliv)
    (hMK : isRegistrableKind mUnreg.kind = true)
    (hMU : mUnreg.regTime = none) :
    SLPAPriority policy p mUnreg := by
  have hV1 : isValidSecurityBool p = true := by simp [isValidSecurityBool, hPK, hPD]
  have hV2 : isValidSecurityBool mUnreg = true := registrable_is_valid mUnreg hMK
  have hNL2 : mUnreg.kind ≠ .possessoryLien := by intro hc; rw [hc] at hMK; simp [isRegistrableKind] at hMK
  have hCR : isRegistrableKind .chattelPledge = false := rfl
  have hNP1 : isPerfectedPMSIBool p = false := by simp [isPerfectedPMSIBool, hPK, hCR]
  have hNP2 : isPerfectedPMSIBool mUnreg = false := by simp [isPerfectedPMSIBool, hMU]
  unfold SLPAPriority RankKeyLt rankKey publicityTime
  simp [hV1, hV2, hNL2, hPK, hCR, hNP1, hNP2, hPD, hMK, hMU]

/-- Resolution of Pathology IV-A under `.timeOrder`: -/
theorem slpa_resolves_dual_pmsi_timeOrder (p1 p2 : SecurityClaim)
    (hNL1 : p1.kind ≠ .possessoryLien)
    (hNL2 : p2.kind ≠ .possessoryLien)
    (hP1 : isPerfectedPMSIBool p1 = true)
    (hP2 : isPerfectedPMSIBool p2 = true)
    (t1 t2 : Timestamp)
    (hR1 : p1.regTime = some t1)
    (hR2 : p2.regTime = some t2)
    (hLt : t1 < t2) :
    SLPAPriority .timeOrder p1 p2 := by
  have hV1 : isValidSecurityBool p1 = true := perfectedPMSI_implies_valid p1 hP1
  have hV2 : isValidSecurityBool p2 = true := perfectedPMSI_implies_valid p2 hP2
  unfold SLPAPriority RankKeyLt rankKey
  simp [hV1, hV2, hNL1, hNL2, hP1, hP2, hR1, hR2, hLt]

/-- Resolution of Pathology IV-A under `.sellerFirst`: -/
theorem slpa_resolves_dual_pmsi_sellerFirst (sSeller lLender : SecurityClaim)
    (hSNL : sSeller.kind ≠ .possessoryLien)
    (hLNL : lLender.kind ≠ .possessoryLien)
    (hSP : isPerfectedPMSIBool sSeller = true)
    (hLP : isPerfectedPMSIBool lLender = true)
    (hSRole : sSeller.pmsiRole = .seller)
    (hLRole : lLender.pmsiRole = .lender) :
    SLPAPriority .sellerFirst sSeller lLender := by
  have hV1 : isValidSecurityBool sSeller = true := perfectedPMSI_implies_valid sSeller hSP
  have hV2 : isValidSecurityBool lLender = true := perfectedPMSI_implies_valid lLender hLP
  unfold SLPAPriority RankKeyLt rankKey
  simp [hV1, hV2, hSNL, hLNL, hSP, hLP, hSRole, hLRole]

/-!
  =============================================================================
  5. End-to-End Verified n-Claim Liquidation Waterfall Engine (Desideratum D3)
  =============================================================================
-/

def allocateTwoTiers (pool seniorDemand juniorDemand : Nat) : Nat × Nat :=
  let seniorPayout := if pool ≤ seniorDemand then pool else seniorDemand
  let rem := pool - seniorPayout
  let juniorPayout := if rem ≤ juniorDemand then rem else juniorDemand
  (seniorPayout, juniorPayout)

theorem waterfall_two_tier_conservation (pool seniorDemand juniorDemand : Nat) :
    let (pSen, pJun) := allocateTwoTiers pool seniorDemand juniorDemand
    pSen ≤ seniorDemand ∧
    pJun ≤ juniorDemand ∧
    pSen + pJun ≤ pool ∧
    (pool ≤ seniorDemand + juniorDemand → pSen + pJun = pool) := by
  by_cases h1 : pool ≤ seniorDemand
  · simp [allocateTwoTiers, h1]
  · by_cases h2 : pool - seniorDemand ≤ juniorDemand
    · simp [allocateTwoTiers, h1, h2]; omega
    · simp [allocateTwoTiers, h1, h2]; omega

theorem waterfall_two_tier_strict_priority (pool seniorDemand juniorDemand : Nat) :
    let (pSen, pJun) := allocateTwoTiers pool seniorDemand juniorDemand
    0 < pJun → pSen = seniorDemand := by
  by_cases h1 : pool ≤ seniorDemand
  · simp [allocateTwoTiers, h1]
  · simp [allocateTwoTiers, h1]

def proRataShare (pool totalPrincipal claimPrincipal : Nat) : Nat :=
  if totalPrincipal == 0 then 0
  else if totalPrincipal ≤ pool then claimPrincipal
  else (claimPrincipal * pool) / totalPrincipal

theorem proRataShare_le_principal (pool totalPrincipal claimPrincipal : Nat)
    (hPart : claimPrincipal ≤ totalPrincipal) :
    proRataShare pool totalPrincipal claimPrincipal ≤ claimPrincipal := by
  unfold proRataShare
  by_cases hZero : totalPrincipal == 0
  · simp [hZero]
  · simp [hZero]
    by_cases hFull : totalPrincipal ≤ pool
    · simp [hFull]
    · simp [hFull]
      have hLt : pool < totalPrincipal := by omega
      have hMul : claimPrincipal * pool ≤ claimPrincipal * totalPrincipal :=
        Nat.mul_le_mul_left claimPrincipal (Nat.le_of_lt hLt)
      have hPos : 0 < totalPrincipal := by
        cases totalPrincipal with
        | zero => simp at hZero
        | succ n => exact Nat.succ_pos n
      calc (claimPrincipal * pool) / totalPrincipal
        _ ≤ (claimPrincipal * totalPrincipal) / totalPrincipal := Nat.div_le_div_right hMul
        _ = claimPrincipal := Nat.mul_div_cancel claimPrincipal hPos

def insertClaimById (c : SecurityClaim) : List SecurityClaim → List SecurityClaim
  | [] => [c]
  | h :: t => if c.id ≤ h.id then c :: h :: t else h :: insertClaimById c t

def sortClaimsById : List SecurityClaim → List SecurityClaim
  | [] => []
  | c :: cs => insertClaimById c (sortClaimsById cs)

def sumPrincipals : List SecurityClaim → Nat
  | [] => 0
  | c :: cs => c.principal + sumPrincipals cs

theorem sumPrincipals_insertClaimById (c : SecurityClaim) (l : List SecurityClaim) :
    sumPrincipals (insertClaimById c l) = c.principal + sumPrincipals l := by
  induction l with
  | nil => simp [insertClaimById, sumPrincipals]
  | cons h t ih =>
      simp [insertClaimById]
      by_cases hle : c.id ≤ h.id
      · simp [hle, sumPrincipals]
      · simp [hle, sumPrincipals, ih]; omega

theorem sumPrincipals_sortClaimsById (l : List SecurityClaim) :
    sumPrincipals (sortClaimsById l) = sumPrincipals l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
      simp [sortClaimsById, sumPrincipals_insertClaimById, ih, sumPrincipals]

theorem mem_insertClaimById {x c : SecurityClaim} {l : List SecurityClaim}
    (h : x = c ∨ x ∈ l) : x ∈ insertClaimById c l := by
  induction l with
  | nil =>
      simp [insertClaimById]
      rcases h with rfl | hNil
      · rfl
      · simp at hNil
  | cons hd tl ih =>
      simp only [insertClaimById]
      by_cases hle : c.id ≤ hd.id
      · simp only [hle, ↓reduceIte]
        rcases h with rfl | hMem
        · simp
        · simp [hMem]
      · simp only [hle, ↓reduceIte]
        rcases h with rfl | hMem
        · exact List.mem_cons_of_mem hd (ih (Or.inl rfl))
        · simp at hMem
          rcases hMem with rfl | hInTl
          · simp
          · exact List.mem_cons_of_mem hd (ih (Or.inr hInTl))

theorem mem_sortClaimsById {x : SecurityClaim} {l : List SecurityClaim}
    (hx : x ∈ l) : x ∈ sortClaimsById l := by
  induction l with
  | nil => simp at hx
  | cons c cs ih =>
      simp only [sortClaimsById]
      simp at hx
      rcases hx with rfl | hInCs
      · exact mem_insertClaimById (Or.inl rfl)
      · exact mem_insertClaimById (Or.inr (ih hInCs))

structure PayoutRow where
  claimId : ClaimantId
  label : String
  key : RankKey
  principal : Amount
  payout : Amount
  deriving DecidableEq, Repr

def sumPayouts : List PayoutRow → Nat
  | [] => 0
  | r :: rs => r.payout + sumPayouts rs

theorem sumPayouts_append (l1 l2 : List PayoutRow) :
    sumPayouts (l1 ++ l2) = sumPayouts l1 + sumPayouts l2 := by
  induction l1 with
  | nil => simp [sumPayouts]
  | cons r rs ih => simp [sumPayouts, ih]; omega

def fullPayRows (k : RankKey) : List SecurityClaim → List PayoutRow
  | [] => []
  | c :: cs =>
      { claimId := c.id, label := c.label, key := k, principal := c.principal, payout := c.principal } ::
        fullPayRows k cs

theorem fullPayRows_spec (k : RankKey) (l : List SecurityClaim) :
    sumPayouts (fullPayRows k l) = sumPrincipals l ∧
    (∀ r ∈ fullPayRows k l, r.payout = r.principal ∧ r.key = k) := by
  induction l with
  | nil => simp [fullPayRows, sumPayouts, sumPrincipals]
  | cons c cs ih =>
      rcases ih with ⟨hSum, hAll⟩
      refine ⟨?_, ?_⟩
      · simp [fullPayRows, sumPayouts, sumPrincipals, hSum]
      · intro r hr
        simp [fullPayRows] at hr
        rcases hr with rfl | hMem
        · exact ⟨rfl, rfl⟩
        · exact hAll r hMem

def buildFloorPairs (pool totalD : Nat) : List SecurityClaim → List (SecurityClaim × Amount)
  | [] => []
  | c :: cs => (c, (c.principal * pool) / totalD) :: buildFloorPairs pool totalD cs

def sumPairShares : List (SecurityClaim × Amount) → Nat
  | [] => 0
  | (_, sh) :: rest => sh + sumPairShares rest

def countSlackPairs : List (SecurityClaim × Amount) → Nat
  | [] => 0
  | (c, sh) :: rest => (if sh < c.principal then 1 else 0) + countSlackPairs rest

def distributeRemainder (k : RankKey) : List (SecurityClaim × Amount) → Amount → List PayoutRow
  | [], _ => []
  | (c, sh) :: rest, r =>
      if 0 < r ∧ sh < c.principal then
        { claimId := c.id, label := c.label, key := k, principal := c.principal, payout := sh + 1 } ::
          distributeRemainder k rest (r - 1)
      else
        { claimId := c.id, label := c.label, key := k, principal := c.principal, payout := sh } ::
          distributeRemainder k rest r

theorem div_lt_self_of_lt {d pool totalD : Nat} (hd : 0 < d) (hLt : pool < totalD) :
    (d * pool) / totalD < d := by
  have hMulLt : d * pool < d * totalD := Nat.mul_lt_mul_of_pos_left hLt hd
  apply Classical.byContradiction
  intro hGe
  have hLe : d ≤ (d * pool) / totalD := Nat.le_of_not_lt hGe
  have h1 : totalD * d ≤ totalD * ((d * pool) / totalD) := Nat.mul_le_mul_left totalD hLe
  have h2 : totalD * ((d * pool) / totalD) ≤ d * pool := Nat.mul_div_le (d * pool) totalD
  rw [Nat.mul_comm totalD d] at h1
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hMulLt (Nat.le_trans h1 h2))

theorem buildFloorPairs_bounds (pool totalD : Nat) (hLt : pool < totalD) (l : List SecurityClaim) :
    (∀ p ∈ buildFloorPairs pool totalD l, p.2 ≤ p.1.principal) ∧
    totalD * sumPairShares (buildFloorPairs pool totalD l) ≤ sumPrincipals l * pool ∧
    sumPrincipals l * pool ≤
      totalD * (sumPairShares (buildFloorPairs pool totalD l) + countSlackPairs (buildFloorPairs pool totalD l)) := by
  have hTD : 0 < totalD := Nat.zero_lt_of_lt hLt
  induction l with
  | nil =>
      simp [buildFloorPairs, sumPairShares, countSlackPairs, sumPrincipals]
  | cons c cs ih =>
      rcases ih with ⟨hMemIH, hLowIH, hHighIH⟩
      have hShLe : (c.principal * pool) / totalD ≤ c.principal := by
        cases hc : c.principal with
        | zero => simp
        | succ m => exact Nat.le_of_lt (div_lt_self_of_lt (Nat.succ_pos m) hLt)
      have hMulDiv : totalD * ((c.principal * pool) / totalD) ≤ c.principal * pool :=
        Nat.mul_div_le (c.principal * pool) totalD
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp [buildFloorPairs] at hp
        rcases hp with rfl | hIn
        · exact hShLe
        · exact hMemIH p hIn
      · dsimp [buildFloorPairs, sumPairShares, sumPrincipals]
        calc totalD * ((c.principal * pool) / totalD + sumPairShares (buildFloorPairs pool totalD cs))
          _ = totalD * ((c.principal * pool) / totalD) + totalD * sumPairShares (buildFloorPairs pool totalD cs) :=
              Nat.left_distrib _ _ _
          _ ≤ c.principal * pool + sumPrincipals cs * pool := Nat.add_le_add hMulDiv hLowIH
          _ = (c.principal + sumPrincipals cs) * pool := (Nat.right_distrib _ _ _).symm
      · dsimp [buildFloorPairs, sumPairShares, countSlackPairs, sumPrincipals]
        cases hc : c.principal with
        | zero =>
            simp
            exact hHighIH
        | succ m =>
            have hd : 0 < m + 1 := Nat.succ_pos m
            have hShLt : ((m + 1) * pool) / totalD < m + 1 := div_lt_self_of_lt hd hLt
            have hDivMod : totalD * (((m + 1) * pool) / totalD) + ((m + 1) * pool) % totalD = (m + 1) * pool :=
              Nat.div_add_mod ((m + 1) * pool) totalD
            have hModLt : ((m + 1) * pool) % totalD < totalD :=
              Nat.mod_lt ((m + 1) * pool) hTD
            have hUpperC : (m + 1) * pool ≤ totalD * (((m + 1) * pool) / totalD + 1) := by
              calc (m + 1) * pool
                _ = totalD * (((m + 1) * pool) / totalD) + ((m + 1) * pool) % totalD := hDivMod.symm
                _ ≤ totalD * (((m + 1) * pool) / totalD) + totalD :=
                    Nat.add_le_add_left (Nat.le_of_lt hModLt) _
                _ = totalD * (((m + 1) * pool) / totalD + 1) := by rw [Nat.left_distrib, Nat.mul_one]
            simp [hShLt]
            have hAssoc :
                (((m + 1) * pool) / totalD + sumPairShares (buildFloorPairs pool totalD cs)) +
                  (1 + countSlackPairs (buildFloorPairs pool totalD cs)) =
                (((m + 1) * pool) / totalD + 1) +
                  (sumPairShares (buildFloorPairs pool totalD cs) + countSlackPairs (buildFloorPairs pool totalD cs)) := by
              ac_rfl
            rw [hAssoc, Nat.left_distrib, Nat.right_distrib]
            exact Nat.add_le_add hUpperC hHighIH

theorem distributeRemainder_spec (k : RankKey) (ps : List (SecurityClaim × Amount))
    (hPairsLe : ∀ p ∈ ps, p.2 ≤ p.1.principal) :
    ∀ r, r ≤ countSlackPairs ps →
      sumPayouts (distributeRemainder k ps r) = sumPairShares ps + r ∧
      (∀ row ∈ distributeRemainder k ps r, row.payout ≤ row.principal ∧ row.key = k) := by
  induction ps with
  | nil =>
      intro r hr
      simp [countSlackPairs] at hr
      subst hr
      simp [distributeRemainder, sumPayouts, sumPairShares]
  | cons p rest ih =>
      rcases p with ⟨c, sh⟩
      have hHeadLe : sh ≤ c.principal := hPairsLe (c, sh) (by simp)
      have hRestLe : ∀ q ∈ rest, q.2 ≤ q.1.principal := fun q hq => hPairsLe q (by simp [hq])
      intro r hr
      dsimp [countSlackPairs] at hr
      by_cases hrPos : 0 < r
      · by_cases hSlack : sh < c.principal
        · simp [hSlack] at hr
          have hrRest : r - 1 ≤ countSlackPairs rest := by omega
          rcases ih hRestLe (r - 1) hrRest with ⟨hSumIH, hRowIH⟩
          refine ⟨?_, ?_⟩
          · simp [distributeRemainder, hrPos, hSlack, sumPayouts, sumPairShares, hSumIH]
            omega
          · intro row hMem
            simp [distributeRemainder, hrPos, hSlack] at hMem
            rcases hMem with rfl | hIn
            · exact ⟨Nat.succ_le_of_lt hSlack, rfl⟩
            · exact hRowIH row hIn
        · simp [hSlack] at hr
          rcases ih hRestLe r hr with ⟨hSumIH, hRowIH⟩
          refine ⟨?_, ?_⟩
          · simp [distributeRemainder, hrPos, hSlack, sumPayouts, sumPairShares, hSumIH]
            ac_rfl
          · intro row hMem
            simp [distributeRemainder, hrPos, hSlack] at hMem
            rcases hMem with rfl | hIn
            · exact ⟨hHeadLe, rfl⟩
            · exact hRowIH row hIn
      · have hrZero : r = 0 := Nat.eq_zero_of_not_pos hrPos
        subst hrZero
        rcases ih hRestLe 0 (Nat.zero_le _) with ⟨hSumIH, hRowIH⟩
        refine ⟨?_, ?_⟩
        · simp [distributeRemainder, sumPayouts, sumPairShares, hSumIH]
        · intro row hMem
          simp [distributeRemainder] at hMem
          rcases hMem with rfl | hIn
          · exact ⟨hHeadLe, rfl⟩
          · exact hRowIH row hIn

def runBucketAllocation (pool : Amount) (bucket : List SecurityClaim) (k : RankKey) :
    List PayoutRow × Amount :=
  let sorted := sortClaimsById bucket
  let totalD := sumPrincipals sorted
  if totalD ≤ pool then
    (fullPayRows k sorted, pool - totalD)
  else
    let basePairs := buildFloorPairs pool totalD sorted
    let distributed := sumPairShares basePairs
    let rem := pool - distributed
    (distributeRemainder k basePairs rem, 0)

theorem runBucketAllocation_spec (pool : Amount) (bucket : List SecurityClaim) (k : RankKey) :
    let (rows, nextPool) := runBucketAllocation pool bucket k
    sumPayouts rows + nextPool = pool ∧
    (∀ r ∈ rows, r.payout ≤ r.principal ∧ r.key = k) ∧
    (0 < nextPool → ∀ r ∈ rows, r.payout = r.principal) := by
  unfold runBucketAllocation
  dsimp
  split
  · next hFull =>
      rcases fullPayRows_spec k (sortClaimsById bucket) with ⟨hSum, hAll⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hSum]; exact Nat.add_sub_of_le hFull
      · intro r hr
        rcases hAll r hr with ⟨hEq, hKey⟩
        exact ⟨Nat.le_of_eq hEq, hKey⟩
      · intro _ r hr
        exact (hAll r hr).1
  · next hNotFull =>
      have hLt : pool < sumPrincipals (sortClaimsById bucket) := Nat.lt_of_not_le hNotFull
      have hTD : 0 < sumPrincipals (sortClaimsById bucket) := Nat.zero_lt_of_lt hLt
      rcases buildFloorPairs_bounds pool (sumPrincipals (sortClaimsById bucket)) hLt (sortClaimsById bucket)
        with ⟨hPairsLe, hLow, hHigh⟩
      have hDistLePool :
          sumPairShares (buildFloorPairs pool (sumPrincipals (sortClaimsById bucket)) (sortClaimsById bucket)) ≤ pool := by
        apply Classical.byContradiction
        intro hNot
        have hGt := Nat.lt_of_not_le hNot
        have hMulGt := Nat.mul_lt_mul_of_pos_left hGt hTD
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hMulGt hLow)
      have hPoolLe :
          pool ≤
            sumPairShares (buildFloorPairs pool (sumPrincipals (sortClaimsById bucket)) (sortClaimsById bucket)) +
              countSlackPairs (buildFloorPairs pool (sumPrincipals (sortClaimsById bucket)) (sortClaimsById bucket)) := by
        apply Classical.byContradiction
        intro hNot
        have hGt := Nat.lt_of_not_le hNot
        have hMulGt := Nat.mul_lt_mul_of_pos_left hGt hTD
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hHigh hMulGt)
      have hRemLe :
          pool - sumPairShares (buildFloorPairs pool (sumPrincipals (sortClaimsById bucket)) (sortClaimsById bucket)) ≤
            countSlackPairs (buildFloorPairs pool (sumPrincipals (sortClaimsById bucket)) (sortClaimsById bucket)) :=
        Nat.sub_le_iff_le_add'.mpr hPoolLe
      rcases distributeRemainder_spec k _ hPairsLe _ hRemLe with ⟨hSumRem, hRowsRem⟩
      refine ⟨?_, hRowsRem, ?_⟩
      · simp [hSumRem, Nat.add_sub_of_le hDistLePool]
      · intro hZeroPos; cases hZeroPos

theorem fullPayRows_mem (k : RankKey) {c : SecurityClaim} {l : List SecurityClaim}
    (hc : c ∈ l) :
    ∃ r ∈ fullPayRows k l, r.claimId = c.id ∧ r.principal = c.principal ∧ r.key = k := by
  induction l with
  | nil => simp at hc
  | cons hd tl ih =>
      simp at hc
      rcases hc with rfl | hInTl
      · refine ⟨{ claimId := c.id, label := c.label, key := k, principal := c.principal, payout := c.principal }, ?_, rfl, rfl, rfl⟩
        simp [fullPayRows]
      · rcases ih hInTl with ⟨r, hrMem, hId, hPr, hK⟩
        exact ⟨r, List.mem_cons_of_mem _ hrMem, hId, hPr, hK⟩

theorem distributeRemainder_mem (k : RankKey) (pool totalD : Nat) :
    ∀ {l : List SecurityClaim} {c : SecurityClaim}, c ∈ l → ∀ rem,
      ∃ row ∈ distributeRemainder k (buildFloorPairs pool totalD l) rem,
        row.claimId = c.id ∧ row.principal = c.principal ∧ row.key = k := by
  intro l
  induction l with
  | nil => intro c hc; simp at hc
  | cons hd tl ih =>
      intro c hc rem
      simp only [buildFloorPairs, distributeRemainder]
      simp at hc
      rcases hc with rfl | hInTl
      · split
        · exact ⟨_, List.Mem.head _, rfl, rfl, rfl⟩
        · exact ⟨_, List.Mem.head _, rfl, rfl, rfl⟩
      · split
        · rcases ih hInTl (rem - 1) with ⟨row, hMem, hId, hPr, hK⟩
          exact ⟨row, List.mem_cons_of_mem _ hMem, hId, hPr, hK⟩
        · rcases ih hInTl rem with ⟨row, hMem, hId, hPr, hK⟩
          exact ⟨row, List.mem_cons_of_mem _ hMem, hId, hPr, hK⟩

theorem runBucketAllocation_mem (pool : Amount) (bucket : List SecurityClaim) (k : RankKey)
    {c : SecurityClaim} (hc : c ∈ bucket) :
    ∃ r ∈ (runBucketAllocation pool bucket k).1,
      r.claimId = c.id ∧ r.principal = c.principal ∧ r.key = k := by
  have hSortedMem : c ∈ sortClaimsById bucket := mem_sortClaimsById hc
  unfold runBucketAllocation
  dsimp only []
  split
  · exact fullPayRows_mem k hSortedMem
  · exact distributeRemainder_mem k pool (sumPrincipals (sortClaimsById bucket)) hSortedMem _

def insertUniqueKey (k : RankKey) : List RankKey → List RankKey
  | [] => [k]
  | h :: t =>
      if k == h then h :: t
      else if decide (RankKeyLt k h) then k :: h :: t
      else h :: insertUniqueKey k t

def sortedUniqueKeys (policy : PMSITiePolicy) (claims : List SecurityClaim) : List RankKey :=
  claims.foldl (fun acc c => insertUniqueKey (rankKey policy c) acc) []

theorem mem_insertUniqueKey_of {x k : RankKey} {l : List RankKey}
    (h : x = k ∨ x ∈ l) : x ∈ insertUniqueKey k l := by
  induction l with
  | nil =>
      rcases h with rfl | hNil
      · simp [insertUniqueKey]
      · simp at hNil
  | cons hd tl ih =>
      unfold insertUniqueKey
      split
      · next hEq =>
          have hkHd : k = hd := beq_iff_eq.mp hEq
          rcases h with rfl | hMem
          · simp [hkHd]
          · exact hMem
      · split
        · rcases h with rfl | hMem
          · simp
          · exact List.mem_cons_of_mem _ hMem
        · rcases h with rfl | hMem
          · exact List.mem_cons_of_mem hd (ih (Or.inl rfl))
          · simp at hMem
            rcases hMem with rfl | hInTl
            · simp
            · exact List.mem_cons_of_mem hd (ih (Or.inr hInTl))

theorem rankKey_mem_sortedUniqueKeys (policy : PMSITiePolicy) (claims : List SecurityClaim) :
    ∀ {c : SecurityClaim}, c ∈ claims → rankKey policy c ∈ sortedUniqueKeys policy claims := by
  unfold sortedUniqueKeys
  suffices ∀ acc (x : SecurityClaim), (rankKey policy x ∈ acc ∨ x ∈ claims) →
      rankKey policy x ∈ claims.foldl (fun a c => insertUniqueKey (rankKey policy c) a) acc by
    intro c hc
    exact this [] c (Or.inr hc)
  induction claims with
  | nil =>
      intro acc x hx
      rcases hx with hInAcc | hNil
      · exact hInAcc
      · simp at hNil
  | cons hd tl ih =>
      intro acc x hx
      simp only [List.foldl]
      apply ih
      rcases hx with hInAcc | hMem
      · exact Or.inl (mem_insertUniqueKey_of (Or.inr hInAcc))
      · simp at hMem
        rcases hMem with rfl | hInTl
        · exact Or.inl (mem_insertUniqueKey_of (Or.inl rfl))
        · exact Or.inr hInTl

theorem mem_insertUniqueKey {x k : RankKey} {l : List RankKey}
    (hx : x ∈ insertUniqueKey k l) : x = k ∨ x ∈ l := by
  induction l with
  | nil => simp [insertUniqueKey] at hx; exact Or.inl hx
  | cons h t ih =>
      unfold insertUniqueKey at hx
      split at hx
      · simp at hx
        rcases hx with rfl | hIn
        · exact Or.inr (by simp)
        · exact Or.inr (by simp [hIn])
      · split at hx
        · simp at hx
          rcases hx with rfl | rfl | hIn
          · exact Or.inl rfl
          · exact Or.inr (by simp)
          · exact Or.inr (by simp [hIn])
        · simp at hx
          rcases hx with rfl | hIn
          · exact Or.inr (by simp)
          · rcases ih hIn with rfl | hInT
            · exact Or.inl rfl
            · exact Or.inr (by simp [hInT])

theorem pairwise_insertUniqueKey (k : RankKey) (l : List RankKey)
    (hPair : List.Pairwise RankKeyLt l) :
    List.Pairwise RankKeyLt (insertUniqueKey k l) := by
  induction l with
  | nil => simp [insertUniqueKey]
  | cons h t ih =>
      rcases List.pairwise_cons.mp hPair with ⟨hAllT, hPairT⟩
      unfold insertUniqueKey
      split
      · exact hPair
      · next hNotEq =>
          have hNe : k ≠ h := fun hc => hNotEq (beq_iff_eq.mpr hc)
          split
          · next hLtDec =>
              have hLt : RankKeyLt k h := of_decide_eq_true hLtDec
              refine List.pairwise_cons.mpr ⟨?_, hPair⟩
              intro y hy
              simp at hy
              rcases hy with rfl | hyT
              · exact hLt
              · exact rankKeyLt_trans hLt (hAllT y hyT)
          · next hNotLtDec =>
              have hNotLt : ¬ RankKeyLt k h := fun hc => hNotLtDec (decide_eq_true hc)
              have hGt : RankKeyLt h k := by
                unfold RankKeyLt at hNotLt ⊢
                rcases k with ⟨k1, k2, k3⟩
                rcases h with ⟨h1, h2, h3⟩
                dsimp at hNotLt ⊢
                have hNotEqT : ¬(k1 = h1 ∧ k2 = h2 ∧ k3 = h3) := by
                  intro ⟨e1, e2, e3⟩; apply hNe; simp [e1, e2, e3]
                omega
              refine List.pairwise_cons.mpr ⟨?_, ih hPairT⟩
              intro y hy
              rcases mem_insertUniqueKey hy with rfl | hyT
              · exact hGt
              · exact hAllT y hyT

theorem pairwise_sortedUniqueKeys (policy : PMSITiePolicy) (claims : List SecurityClaim) :
    List.Pairwise RankKeyLt (sortedUniqueKeys policy claims) := by
  unfold sortedUniqueKeys
  suffices ∀ acc, List.Pairwise RankKeyLt acc →
      List.Pairwise RankKeyLt (claims.foldl (fun a c => insertUniqueKey (rankKey policy c) a) acc) by
    exact this [] List.Pairwise.nil
  induction claims with
  | nil => intro acc hAcc; exact hAcc
  | cons c cs ih =>
      intro acc hAcc
      simp [List.foldl]
      exact ih (insertUniqueKey (rankKey policy c) acc) (pairwise_insertUniqueKey _ acc hAcc)

def allocateAcrossKeys (policy : PMSITiePolicy) (eligible : List SecurityClaim) :
    List RankKey → Amount → List PayoutRow × Amount
  | [], remPool => ([], remPool)
  | k :: restKeys, remPool =>
      let bucket := eligible.filter (fun c => rankKey policy c == k)
      let (bRows, nextPool) := runBucketAllocation remPool bucket k
      let (restRows, finalPool) := allocateAcrossKeys policy eligible restKeys nextPool
      (bRows ++ restRows, finalPool)

def eligibleClaims
    (policy : PMSITiePolicy) (inBankruptcyOrExecution : Bool) (claims : List SecurityClaim) :
    List SecurityClaim :=
  let validClaims := claims.filter isValidSecurityBool
  if inBankruptcyOrExecution then
    validClaims.filter (fun c => (rankKey policy c).1 < 3)
  else
    validClaims

def executeSLPAWaterfall
    (policy : PMSITiePolicy)
    (inBankruptcyOrExecution : Bool)
    (collateralProceeds : Amount)
    (claims : List SecurityClaim) :
    List PayoutRow × Amount :=
  let eligible := eligibleClaims policy inBankruptcyOrExecution claims
  let keys := sortedUniqueKeys policy eligible
  allocateAcrossKeys policy eligible keys collateralProceeds

theorem allocateAcrossKeys_mem
    (policy : PMSITiePolicy) (eligible : List SecurityClaim)
    (keys : List RankKey) (pool : Amount)
    {c : SecurityClaim} (hElig : c ∈ eligible) (hKey : rankKey policy c ∈ keys) :
    ∃ r ∈ (allocateAcrossKeys policy eligible keys pool).1,
      r.claimId = c.id ∧ r.principal = c.principal ∧ r.key = rankKey policy c := by
  induction keys generalizing pool with
  | nil => simp at hKey
  | cons k rest ih =>
      rcases hBPair : runBucketAllocation pool (eligible.filter (fun x => rankKey policy x == k)) k with ⟨bRows, nextPool⟩
      rcases hRPair : allocateAcrossKeys policy eligible rest nextPool with ⟨restRows, finalPool⟩
      simp only [allocateAcrossKeys]
      rw [hBPair]
      dsimp only []
      rw [hRPair]
      dsimp only []
      by_cases hEqK : rankKey policy c = k
      · have hInFilter : c ∈ eligible.filter (fun x => rankKey policy x == k) := by
          simp [hElig, hEqK]
        have hBMem := runBucketAllocation_mem pool (eligible.filter (fun x => rankKey policy x == k)) k hInFilter
        rw [hBPair] at hBMem
        rcases hBMem with ⟨r, hrInB, hId, hPr, hRK⟩
        exact ⟨r, List.mem_append_left restRows hrInB, hId, hPr, hRK.trans hEqK.symm⟩
      · simp at hKey
        rcases hKey with hFalse | hInRest
        · exact False.elim (hEqK hFalse)
        · have hRMem := ih nextPool hInRest
          rw [hRPair] at hRMem
          rcases hRMem with ⟨r, hrInR, hId, hPr, hRK⟩
          exact ⟨r, List.mem_append_right bRows hrInR, hId, hPr, hRK⟩

theorem sumPayouts_pos_of_mem {r : PayoutRow} {rows : List PayoutRow}
    (hMem : r ∈ rows) (hPos : 0 < r.payout) : 0 < sumPayouts rows := by
  induction rows with
  | nil => simp at hMem
  | cons hd tl ih =>
      simp only [sumPayouts]
      simp at hMem
      rcases hMem with rfl | hInTl
      · exact Nat.lt_of_lt_of_le hPos (Nat.le_add_right _ _)
      · exact Nat.lt_of_lt_of_le (ih hInTl) (Nat.le_add_left _ _)

theorem allocateAcrossKeys_spec
    (policy : PMSITiePolicy) (eligible : List SecurityClaim)
    (keys : List RankKey) (hSorted : List.Pairwise RankKeyLt keys) (pool : Amount) :
    let (rows, finalPool) := allocateAcrossKeys policy eligible keys pool
    sumPayouts rows + finalPool = pool ∧
    (∀ r ∈ rows, r.payout ≤ r.principal ∧ r.key ∈ keys) ∧
    (0 < finalPool → ∀ r ∈ rows, r.payout = r.principal) ∧
    (∀ rSen ∈ rows, ∀ rJun ∈ rows, RankKeyLt rSen.key rJun.key → 0 < rJun.payout → rSen.payout = rSen.principal) := by
  induction keys generalizing pool with
  | nil =>
      simp [allocateAcrossKeys, sumPayouts]
  | cons k rest ih =>
      rcases List.pairwise_cons.mp hSorted with ⟨hKBeforeRest, hSortedRest⟩
      have hB := runBucketAllocation_spec pool (eligible.filter (fun c => rankKey policy c == k)) k
      rcases hBPair : runBucketAllocation pool (eligible.filter (fun c => rankKey policy c == k)) k with ⟨bRows, nextPool⟩
      rw [hBPair] at hB
      rcases hB with ⟨hBSum, hBBound, hBExhaust⟩
      have hRest := ih hSortedRest nextPool
      rcases hRPair : allocateAcrossKeys policy eligible rest nextPool with ⟨restRows, finalPool⟩
      rw [hRPair] at hRest
      rcases hRest with ⟨hRSum, hRBound, hRExhaust, hRSenior⟩
      simp only [allocateAcrossKeys]
      rw [hBPair]
      dsimp only []
      rw [hRPair]
      dsimp only []
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [sumPayouts_append]; omega
      · intro r hr
        rcases List.mem_append.mp hr with hInB | hInR
        · rcases hBBound r hInB with ⟨hLe, hKey⟩
          exact ⟨hLe, by simp [hKey]⟩
        · rcases hRBound r hInR with ⟨hLe, hKeyInRest⟩
          exact ⟨hLe, by simp [hKeyInRest]⟩
      · intro hFinalPos r hr
        have hNextPos : 0 < nextPool := by
          rw [← hRSum]
          exact Nat.lt_of_lt_of_le hFinalPos (Nat.le_add_left _ _)
        rcases List.mem_append.mp hr with hInB | hInR
        · exact hBExhaust hNextPos r hInB
        · exact hRExhaust hFinalPos r hInR
      · intro rSen hSenMem rJun hJunMem hKeyLt hJunPos
        rcases List.mem_append.mp hSenMem with hSenB | hSenR
        · rcases List.mem_append.mp hJunMem with hJunB | hJunR
          · have hK1 : rSen.key = k := (hBBound rSen hSenB).2
            have hK2 : rJun.key = k := (hBBound rJun hJunB).2
            rw [hK1, hK2] at hKeyLt
            exact False.elim (rankKeyLt_irrefl k hKeyLt)
          · have hRestSumPos : 0 < sumPayouts restRows := sumPayouts_pos_of_mem hJunR hJunPos
            have hNextPos : 0 < nextPool := by
              rw [← hRSum]
              exact Nat.lt_of_lt_of_le hRestSumPos (Nat.le_add_right _ _)
            exact hBExhaust hNextPos rSen hSenB
        · rcases List.mem_append.mp hJunMem with hJunB | hJunR
          · have hK1 : rSen.key ∈ rest := (hRBound rSen hSenR).2
            have hK2 : rJun.key = k := (hBBound rJun hJunB).2
            have hKLtSen : RankKeyLt k rSen.key := hKBeforeRest rSen.key hK1
            rw [hK2] at hKeyLt
            exact False.elim (rankKeyLt_asymm hKLtSen hKeyLt)
          · exact hRSenior rSen hSenR rJun hJunR hKeyLt hJunPos

/-- Theorem W-Main (End-to-End n-Claim Soundness & Completeness of `executeSLPAWaterfall` — Desideratum D3): -/
theorem executeSLPAWaterfall_soundness
    (policy : PMSITiePolicy) (bk : Bool) (V : Amount) (claims : List SecurityClaim) :
    let (rows, remPool) := executeSLPAWaterfall policy bk V claims
    sumPayouts rows + remPool = V ∧
    (∀ r ∈ rows, r.payout ≤ r.principal) ∧
    (0 < remPool → ∀ r ∈ rows, r.payout = r.principal) ∧
    (∀ rSen ∈ rows, ∀ rJun ∈ rows, RankKeyLt rSen.key rJun.key → 0 < rJun.payout → rSen.payout = rSen.principal) ∧
    (∀ c ∈ eligibleClaims policy bk claims,
      ∃ r ∈ rows, r.claimId = c.id ∧ r.principal = c.principal ∧ r.key = rankKey policy c) := by
  unfold executeSLPAWaterfall
  dsimp
  let eligible := eligibleClaims policy bk claims
  let keys := sortedUniqueKeys policy eligible
  have hSorted : List.Pairwise RankKeyLt keys := pairwise_sortedUniqueKeys policy eligible
  have hSpec := allocateAcrossKeys_spec policy eligible keys hSorted V
  rcases hRes : allocateAcrossKeys policy eligible keys V with ⟨rows, remPool⟩
  rw [hRes] at hSpec
  rcases hSpec with ⟨hSum, hBound, hExh, hSen⟩
  refine ⟨hSum, fun r hr => (hBound r hr).1, hExh, hSen, ?_⟩
  intro c hc
  have hKeyIn : rankKey policy c ∈ keys := rankKey_mem_sortedUniqueKeys policy eligible hc
  have hMem := allocateAcrossKeys_mem policy eligible keys V hc hKeyIn
  rw [hRes] at hMem
  exact hMem

/-- Dependent Proof-Carrying Certificate Bundle for Verified Waterfall Execution: -/
structure CertifiedWaterfallAllocation (V : Amount) (eligible : List SecurityClaim := []) where
  rows : List PayoutRow
  remPool : Amount
  hConservation : sumPayouts rows + remPool = V
  hBounded : ∀ r ∈ rows, r.payout ≤ r.principal
  hExhaustion : 0 < remPool → ∀ r ∈ rows, r.payout = r.principal
  hSeniorFirst : ∀ rSen ∈ rows, ∀ rJun ∈ rows,
    RankKeyLt rSen.key rJun.key → 0 < rJun.payout → rSen.payout = rSen.principal
  hComplete : ∀ c ∈ eligible, ∃ r ∈ rows, r.claimId = c.id ∧ r.principal = c.principal

def runCertifiedSLPAWaterfall
    (policy : PMSITiePolicy) (bk : Bool) (V : Amount) (claims : List SecurityClaim) :
    CertifiedWaterfallAllocation V (eligibleClaims policy bk claims) :=
  let res := executeSLPAWaterfall policy bk V claims
  let h := executeSLPAWaterfall_soundness policy bk V claims
  { rows := res.1
    remPool := res.2
    hConservation := h.1
    hBounded := h.2.1
    hExhaustion := h.2.2.1
    hSeniorFirst := h.2.2.2.1
    hComplete := fun c hc => by
      rcases h.2.2.2.2 c hc with ⟨r, hr, hId, hPr, _⟩
      exact ⟨r, hr, hId, hPr⟩ }

/-!
  =============================================================================
  6. Stage 3: Contractual Subordination & Relative Carve-Out Algebra (Desideratum D4)
     《民法典》第409条第1款：任意 n 债权人列表上的相对份额置换算子与非不利影响不变量证明
  =============================================================================
-/

def NaiveSubordFlip (c1 c3 : SecurityClaim) (R : SecurityClaim → SecurityClaim → Prop)
    (x y : SecurityClaim) : Prop :=
  if x.id == c3.id && y.id == c1.id then True
  else if x.id == c1.id && y.id == c3.id then False
  else R x y

theorem naive_subordination_flip_induces_3cycle
    (R : SecurityClaim → SecurityClaim → Prop)
    (c1 c2 c3 : SecurityClaim)
    (h12Id : c1.id ≠ c2.id) (h23Id : c2.id ≠ c3.id) (h13Id : c1.id ≠ c3.id)
    (h12 : R c1 c2) (h23 : R c2 c3) :
    NaiveSubordFlip c1 c3 R c3 c1 ∧
    NaiveSubordFlip c1 c3 R c1 c2 ∧
    NaiveSubordFlip c1 c3 R c2 c3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [NaiveSubordFlip]
  · simp [NaiveSubordFlip, h13Id, h23Id, h12]
  · simp [NaiveSubordFlip, Ne.symm h12Id, Ne.symm h13Id, h23]

def art409CarveOutSwap (d3 p1 p2 p3 : Nat) : Nat × Nat × Nat :=
  let combined := p1 + p3
  let p3' := if combined ≤ d3 then combined else d3
  let p1' := combined - p3'
  (p1', p2, p3')

theorem art409_carveout_soundness
    (d1 d2 d3 p1 p2 p3 : Nat)
    (hp1 : p1 ≤ d1) (hp2 : p2 ≤ d2) (hp3 : p3 ≤ d3) :
    let (p1', p2', p3') := art409CarveOutSwap d3 p1 p2 p3
    p2' = p2 ∧
    p1' + p2' + p3' = p1 + p2 + p3 ∧
    (p1' ≤ d1 ∧ p2' ≤ d2 ∧ p3' ≤ d3) ∧
    (0 < p1' → p3' = d3) := by
  by_cases h : p1 + p3 ≤ d3
  · simp [art409CarveOutSwap, h, hp2]; omega
  · simp [art409CarveOutSwap, h, hp2]; omega

def findRowById (cid : ClaimantId) : List PayoutRow → Option PayoutRow
  | [] => none
  | r :: rs => if r.claimId = cid then some r else findRowById cid rs

def applyArt409Subordination (senId junId : ClaimantId) (rows : List PayoutRow) : List PayoutRow :=
  if senId = junId then rows
  else
    match findRowById senId rows, findRowById junId rows with
    | some rSen, some rJun =>
        let swapped := art409CarveOutSwap rJun.principal rSen.payout 0 rJun.payout
        rows.map fun r =>
          if r.claimId = senId then { r with payout := swapped.1 }
          else if r.claimId = junId then { r with payout := swapped.2.2 }
          else r
    | _, _ => rows

def isBystanderRow (senId junId : ClaimantId) (r : PayoutRow) : Bool :=
  decide (r.claimId ≠ senId) && decide (r.claimId ≠ junId)

/-- Theorem A409-3a (Universal Non-Adverse Invariance Across Arbitrary n-Creditor Lists): -/
theorem art409_n_creditor_non_adverse
    (senId junId : ClaimantId) (rows : List PayoutRow) :
    (applyArt409Subordination senId junId rows).filter (isBystanderRow senId junId) =
    rows.filter (isBystanderRow senId junId) := by
  unfold applyArt409Subordination
  split
  · rfl
  · cases findRowById senId rows with
    | none => rfl
    | some rSen =>
        cases findRowById junId rows with
        | none => rfl
        | some rJun =>
            dsimp only []
            induction rows with
            | nil => rfl
            | cons hd tl ih =>
                simp only [List.map]
                by_cases h1 : hd.claimId = senId
                · simp [h1, List.filter, isBystanderRow, ih]
                · simp only [h1, ↓reduceIte]
                  by_cases h2 : hd.claimId = junId
                  · simp [h2, List.filter, isBystanderRow, ih]
                  · simp [h1, h2, List.filter, isBystanderRow, ih]

theorem findRowById_mem {cid : ClaimantId} {rows : List PayoutRow} {res : PayoutRow}
    (h : findRowById cid rows = some res) : res ∈ rows ∧ res.claimId = cid := by
  induction rows with
  | nil => simp [findRowById] at h
  | cons hd tl ih =>
      unfold findRowById at h
      by_cases hEq : hd.claimId = cid
      · simp [hEq] at h
        subst h
        exact ⟨by simp, hEq⟩
      · simp [hEq] at h
        rcases ih h with ⟨hIn, hId⟩
        exact ⟨by simp [hIn], hId⟩

theorem findRowById_unique_of_nodup {cid : ClaimantId} {rows : List PayoutRow} {r1 r2 : PayoutRow}
    (hPair : List.Pairwise (fun a b => a.claimId ≠ b.claimId) rows)
    (hFind : findRowById cid rows = some r1)
    (hMem : r2 ∈ rows) (hId2 : r2.claimId = cid) :
    r2 = r1 := by
  induction rows with
  | nil => simp at hMem
  | cons hd tl ih =>
      rcases List.pairwise_cons.mp hPair with ⟨hHdNe, hPairTl⟩
      unfold findRowById at hFind
      simp at hMem
      by_cases hEq : hd.claimId = cid
      · simp [hEq] at hFind
        subst hFind
        rcases hMem with rfl | hInTl
        · rfl
        · exfalso; exact hHdNe r2 hInTl (hEq.trans hId2.symm)
      · simp [hEq] at hFind
        rcases hMem with rfl | hInTl
        · exfalso; exact hEq hId2
        · exact ih hPairTl hFind hInTl

theorem findRowById_none_of_forall_ne (cid : ClaimantId) (l : List PayoutRow)
    (hAllNe : ∀ x ∈ l, x.claimId ≠ cid) :
    findRowById cid l = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      unfold findRowById
      have hxNe : x.claimId ≠ cid := hAllNe x (by simp)
      simp [hxNe]
      exact ih (fun y hy => hAllNe y (by simp [hy]))

def optPayout : Option PayoutRow → Nat
  | some r => r.payout
  | none   => 0

def optConst (v : Nat) : Option PayoutRow → Nat
  | some _ => v
  | none   => 0

theorem sumPayouts_swap_two_unique
    (senId junId : ClaimantId) (hNe : senId ≠ junId)
    (pSen' pJun' : Amount) (rows : List PayoutRow)
    (hPair : List.Pairwise (fun a b => a.claimId ≠ b.claimId) rows) :
    sumPayouts (rows.map fun r =>
      if r.claimId = senId then { r with payout := pSen' }
      else if r.claimId = junId then { r with payout := pJun' }
      else r) +
      optPayout (findRowById senId rows) +
      optPayout (findRowById junId rows) =
    sumPayouts rows +
      optConst pSen' (findRowById senId rows) +
      optConst pJun' (findRowById junId rows) := by
  induction rows with
  | nil => simp [sumPayouts, findRowById, optPayout, optConst]
  | cons hd tl ih =>
      rcases List.pairwise_cons.mp hPair with ⟨hHdNe, hPairTl⟩
      have hSubIH := ih hPairTl
      unfold findRowById
      simp only [List.map]
      by_cases h1 : hd.claimId = senId
      · have hNone1 : findRowById senId tl = none :=
          findRowById_none_of_forall_ne senId tl (fun y hy hEq => hHdNe y hy (h1.trans hEq.symm))
        simp only [h1, ↓reduceIte]
        have hNot2 : senId ≠ junId := hNe
        simp only [hNot2, ↓reduceIte, sumPayouts, optPayout, optConst]
        rw [hNone1] at hSubIH
        simp only [optPayout, optConst] at hSubIH
        omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : hd.claimId = junId
        · have hNone2 : findRowById junId tl = none :=
            findRowById_none_of_forall_ne junId tl (fun y hy hEq => hHdNe y hy (h2.trans hEq.symm))
          simp only [h2, ↓reduceIte, sumPayouts, optPayout, optConst]
          rw [hNone2] at hSubIH
          simp only [optPayout, optConst] at hSubIH
          omega
        · simp only [h2, ↓reduceIte, sumPayouts]
          omega

theorem forall_ne_of_findRowById_none {cid : ClaimantId} {l : List PayoutRow}
    (h : findRowById cid l = none) : ∀ x ∈ l, x.claimId ≠ cid := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons hd tl ih =>
      unfold findRowById at h
      by_cases hEq : hd.claimId = cid
      · simp [hEq] at h
      · simp [hEq] at h
        intro x hx
        simp at hx
        rcases hx with rfl | hIn
        · exact hEq
        · exact ih h x hIn

/-- Theorem A409-3b (Full n-Creditor Conservation, Claim Upper-Bound & Bilateral Priority Soundness — Desideratum D4): -/
theorem art409_n_creditor_soundness
    (senId junId : ClaimantId) (rows : List PayoutRow)
    (hUniqueIds : List.Pairwise (fun a b => a.claimId ≠ b.claimId) rows)
    (hBounded : ∀ r ∈ rows, r.payout ≤ r.principal) :
    let rows' := applyArt409Subordination senId junId rows
    sumPayouts rows' = sumPayouts rows ∧
    (∀ r' ∈ rows', r'.payout ≤ r'.principal) ∧
    (senId ≠ junId → ∀ rSen' ∈ rows', ∀ rJun' ∈ rows',
      rSen'.claimId = senId → rJun'.claimId = junId →
      0 < rSen'.payout → rJun'.payout = rJun'.principal) := by
  dsimp
  unfold applyArt409Subordination
  by_cases hSame : senId = junId
  · simp [hSame]
    exact hBounded
  · simp only [hSame, ↓reduceIte]
    cases hFSen : findRowById senId rows with
    | none =>
        refine ⟨rfl, hBounded, ?_⟩
        intro _ rSen' hMemSen _ _ hIdSen _
        exact False.elim (forall_ne_of_findRowById_none hFSen rSen' hMemSen hIdSen)
    | some rSen =>
        cases hFJun : findRowById junId rows with
        | none =>
            refine ⟨rfl, hBounded, ?_⟩
            intro _ _ _ rJun' hMemJun _ hIdJun _
            exact False.elim (forall_ne_of_findRowById_none hFJun rJun' hMemJun hIdJun)
        | some rJun =>
            dsimp only []
            rcases findRowById_mem hFSen with ⟨hSenMem, _⟩
            rcases findRowById_mem hFJun with ⟨hJunMem, _⟩
            have hSenLe : rSen.payout ≤ rSen.principal := hBounded rSen hSenMem
            have hJunLe : rJun.payout ≤ rJun.principal := hBounded rJun hJunMem
            have h3 := art409_carveout_soundness rSen.principal 0 rJun.principal rSen.payout 0 rJun.payout
              hSenLe (Nat.zero_le 0) hJunLe
            rcases hSwapTuple : art409CarveOutSwap rJun.principal rSen.payout 0 rJun.payout with ⟨pSen', pMid', pJun'⟩
            rw [hSwapTuple] at h3
            dsimp only [] at h3 ⊢
            rcases h3 with ⟨hpMid, hSum3, ⟨hSen'Le, _, hJun'Le⟩, hBilatPrio⟩
            refine ⟨?_, ?_, ?_⟩
            · have hSwap := sumPayouts_swap_two_unique senId junId hSame pSen' pJun' rows hUniqueIds
              rw [hFSen, hFJun] at hSwap
              simp only [optPayout, optConst] at hSwap
              omega
            · intro r' hr'
              rcases List.mem_map.mp hr' with ⟨r, hrMem, hEqR⟩
              by_cases h1 : r.claimId = senId
              · simp only [h1, ↓reduceIte] at hEqR
                have hSameRow : r = rSen :=
                  findRowById_unique_of_nodup hUniqueIds hFSen hrMem h1
                rw [← hEqR, hSameRow]
                exact hSen'Le
              · simp only [h1, ↓reduceIte] at hEqR
                by_cases h2 : r.claimId = junId
                · simp only [h2, ↓reduceIte] at hEqR
                  have hSameRow : r = rJun :=
                    findRowById_unique_of_nodup hUniqueIds hFJun hrMem h2
                  rw [← hEqR, hSameRow]
                  exact hJun'Le
                · simp only [h2, ↓reduceIte] at hEqR
                  rw [← hEqR]
                  exact hBounded r hrMem
            · intro _ rSen' hrSen' rJun' hrJun' hIdSen' hIdJun' hPosSen'
              rcases List.mem_map.mp hrSen' with ⟨r1, hr1Mem, hEq1⟩
              have hr1Id : r1.claimId = senId := by
                by_cases c1 : r1.claimId = senId
                · exact c1
                · simp only [c1, ↓reduceIte] at hEq1
                  by_cases c2 : r1.claimId = junId
                  · simp only [c2, ↓reduceIte] at hEq1; rw [← hEq1] at hIdSen'; exact c2.trans hIdSen'
                  · simp only [c2, ↓reduceIte] at hEq1; rw [← hEq1] at hIdSen'; exact hIdSen'
              simp only [hr1Id, ↓reduceIte] at hEq1
              rw [← hEq1] at hPosSen'
              have hpJunFull : pJun' = rJun.principal := hBilatPrio hPosSen'
              rcases List.mem_map.mp hrJun' with ⟨r2, hr2Mem, hEq2⟩
              have hr2Id : r2.claimId = junId := by
                by_cases c1 : r2.claimId = senId
                · simp only [c1, ↓reduceIte] at hEq2; rw [← hEq2] at hIdJun'; exact c1.trans hIdJun'
                · simp only [c1, ↓reduceIte] at hEq2
                  by_cases c2 : r2.claimId = junId
                  · exact c2
                  · simp only [c2, ↓reduceIte] at hEq2; rw [← hEq2] at hIdJun'; exact hIdJun'
              have hr2NotSen : r2.claimId ≠ senId := fun hc => hSame (hc.symm.trans hr2Id)
              have hr2EqJun : r2 = rJun := findRowById_unique_of_nodup hUniqueIds hFJun hr2Mem hr2Id
              simp only [hr2NotSen, ↓reduceIte] at hEq2
              simp only [hr2Id, ↓reduceIte] at hEq2
              rw [← hEq2, hr2EqJun]
              exact hpJunFull

end PRCLaw.VerifiedRepair
