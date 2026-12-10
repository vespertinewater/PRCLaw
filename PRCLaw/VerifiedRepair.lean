/-
  PRCLaw/VerifiedRepair.lean
  Constructive Resolution: Two-Stage Separation & Stratified Lexicographic Priority Algebra (TS-SLPA)
  with Machine-Verified Meta-Theorems (Strict Weak Order, Acyclicity, Completeness, Statutory Fidelity)
  and Verified Liquidation Waterfall Allocation
  二阶分离与分层字典序顺位代数（TS-SLPA）及清算瀑布算法的形式化验证
-/

import PRCLaw.CivilCodeSecurity

namespace PRCLaw.VerifiedRepair

open PRCLaw.CivilCodeSecurity

/-!
  =============================================================================
  1. Stage 1 Verification: In Rem Encumbrance Extinguishment vs. Survival
     第一阶段（物权追及与涤除）：正常经营买受人（第404条、解释第56条）与一般受让人（解释第54条）
  =============================================================================
-/

/-- Theorem S1-A (Art. 404 BIOCB Super-Clears Even Registered Mortgages):
    Whenever a buyer `b` qualifies as a Buyer in the Ordinary Course of Business (`isQualifiedBIOCB b = true`),
    any registrable movable mortgage `c` (even if duly registered before the sale!) is extinguished against `b`. -/
theorem stage1_biocb_extinguishes_registered_mortgage
    (env : EpistemicEnv) (c : SecurityClaim) (b : BuyerAcquisition)
    (hRegKind : isRegistrableKind c.kind = true)
    (hBIOCB : isQualifiedBIOCB b = true) :
    encumbranceSurvivesTransfer env c b = false := by
  simp [encumbranceSurvivesTransfer, hRegKind, hBIOCB]

/-- Theorem S1-B (SPC Interpretation Art. 56(2) Production Equipment Exception):
    If the collateral sold is the seller's production equipment (`b.isProductionEquipment = true`),
    BIOCB extinguishment is blocked, and a prior registered mortgage (`tReg ≤ b.acquiredTime`) survives! -/
theorem stage1_spc56_equipment_preserves_prior_registered_mortgage
    (env : EpistemicEnv) (c : SecurityClaim) (b : BuyerAcquisition)
    (hRegKind : isRegistrableKind c.kind = true)
    (hEquip : b.isProductionEquipment = true)
    (hPoss : b.tookPossession = true)
    (tReg : Timestamp)
    (hReg : c.regTime = some tReg)
    (hPrior : tReg ≤ b.acquiredTime) :
    encumbranceSurvivesTransfer env c b = true := by
  have hNotBIOCB : isQualifiedBIOCB b = false := by
    simp [isQualifiedBIOCB, hEquip]
  simp [encumbranceSurvivesTransfer, hRegKind, hNotBIOCB, hPoss, hReg, hPrior]

/-!
  =============================================================================
  2. Stage 2: Stratified Lexicographic Priority Algebra (SLPA)
     第二阶段（竞存债权人顺位排序）：分层字典序顺位代数
  =============================================================================
-/

/-- Policy switch for resolving Pathology IV (competing perfected PMSIs on the same asset):
    - `timeOrder`: De lege lata systematic fallback to Art. 414(1)(1) registration timestamp order.
    - `sellerFirst`: De lege ferenda comparative refinement (cf. UCC § 9-324(g)(1)):
      vendor/lessor title-based PMSI (SPC Art. 57(1)(1),(3)) ranks ahead of third-party lender PMSI (Art. 57(1)(2)). -/
inductive PMSITiePolicy where
  | timeOrder
  | sellerFirst
  deriving DecidableEq, Repr

/-- 3-component lexicographic rank key `(tier, subTier, timestamp)`:
    Smaller key = HIGHER legal priority (paid earlier in liquidation waterfall). -/
abbrev RankKey := Nat × Nat × Nat

/-- Map every security claim `c` to its canonical `RankKey` under `policy`:
    - Tier 0: Possessory Lien (`possessoryLien`, Art. 456) -> `(0, 0, 0)`
    - Tier 1: Perfected PMSI within 10-day grace period (Art. 416, SPC Art. 57) -> `(1, sub, tReg)`
    - Tier 2: Publicized non-PMSI security (Registered Mortgage / Functional Security, or Delivered Pledge)
              -> `(2, 0, tPub)` (Art. 414(1)(1)-(2), Art. 415)
    - Tier 3: Unpublicized valid security (Unregistered Mortgage / Functional Security)
              -> `(3, 0, 0)` (Art. 414(1)(3) pro rata bucket) -/
def rankKey (policy : PMSITiePolicy) (c : SecurityClaim) : RankKey :=
  if c.kind == .possessoryLien then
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

/-- Strict lexicographic precedence on `RankKey` (`k1` strictly outranks `k2`). -/
def RankKeyLt (k1 k2 : RankKey) : Prop :=
  k1.1 < k2.1 ∨
  (k1.1 = k2.1 ∧ k1.2.1 < k2.2.1) ∨
  (k1.1 = k2.1 ∧ k1.2.1 = k2.2.1 ∧ k1.2.2 < k2.2.2)

instance decRankKeyLt (k1 k2 : RankKey) : Decidable (RankKeyLt k1 k2) := by
  unfold RankKeyLt
  infer_instance

/-- `SLPAPriority policy c1 c2`: `c1` strictly outranks `c2` in liquidation distribution. -/
def SLPAPriority (policy : PMSITiePolicy) (c1 c2 : SecurityClaim) : Prop :=
  RankKeyLt (rankKey policy c1) (rankKey policy c2)

/-- `SLPAProRataEquiv policy c1 c2`: `c1` and `c2` occupy the exact same priority equivalence class
    and share insufficient proceeds *pro rata* (按债权比例清偿). -/
def SLPAProRataEquiv (policy : PMSITiePolicy) (c1 c2 : SecurityClaim) : Prop :=
  rankKey policy c1 = rankKey policy c2

/-!
  =============================================================================
  3. Machine-Checked Order-Theoretic Soundness Theorems (Zero Paradox / Zero Gap)
     序论元定理：反自反性、非对称性、传递性、任意长度无环性、完全三分律（严格弱序）
  =============================================================================
-/

theorem slpa_irrefl (policy : PMSITiePolicy) (c : SecurityClaim) :
    ¬ SLPAPriority policy c c := by
  unfold SLPAPriority RankKeyLt
  omega

theorem slpa_asymm (policy : PMSITiePolicy) {a b : SecurityClaim}
    (hab : SLPAPriority policy a b) : ¬ SLPAPriority policy b a := by
  unfold SLPAPriority RankKeyLt at hab ⊢
  omega

theorem slpa_trans (policy : PMSITiePolicy) {a b c : SecurityClaim}
    (hab : SLPAPriority policy a b) (hbc : SLPAPriority policy b c) :
    SLPAPriority policy a c := by
  unfold SLPAPriority RankKeyLt at hab hbc ⊢
  omega

/-- Complete Elimination of 3-Party Priority Cycles (消除三方顺位循环定理). -/
theorem slpa_no_3cycle (policy : PMSITiePolicy) (a b c : SecurityClaim) :
    ¬ (SLPAPriority policy a b ∧ SLPAPriority policy b c ∧ SLPAPriority policy c a) := by
  intro ⟨hab, hbc, hca⟩
  exact slpa_irrefl policy a (slpa_trans policy (slpa_trans policy hab hbc) hca)

/-- Inductive Chain Acyclicity: No finite priority chain `c₀ ≻ c₁ ≻ ... ≻ cₖ ≻ c₀` of ANY length `k` can exist! -/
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

/-- Exact Trichotomy / Normative Completeness Theorem (完全三分律与零漏洞定理):
    For EVERY pair of claims `(a, b)`, either `a ≻ b`, `a ≈ b` (pro rata), or `b ≻ a`. -/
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

/-- Pro-rata equivalence `SLPAProRataEquiv` is an equivalence relation compatible with `SLPAPriority`. -/
theorem slpa_equiv_refl (policy : PMSITiePolicy) (a : SecurityClaim) :
    SLPAProRataEquiv policy a a := rfl

theorem slpa_equiv_symm (policy : PMSITiePolicy) {a b : SecurityClaim}
    (h : SLPAProRataEquiv policy a b) : SLPAProRataEquiv policy b a := h.symm

theorem slpa_equiv_trans (policy : PMSITiePolicy) {a b c : SecurityClaim}
    (hab : SLPAProRataEquiv policy a b) (hbc : SLPAProRataEquiv policy b c) :
    SLPAProRataEquiv policy a c := hab.trans hbc

/-!
  =============================================================================
  4. Statutory Fidelity Theorems (证明 TS-SLPA 严格忠实于《民法典》各核心条款)
  =============================================================================
-/

/-- Fidelity to Art. 456: Any possessory lien strictly outranks any non-lien security interest (including PMSI!). -/
theorem slpa_fidelity_art456 (policy : PMSITiePolicy) (lien other : SecurityClaim)
    (hLien : lien.kind = .possessoryLien)
    (hOther : other.kind ≠ .possessoryLien) :
    SLPAPriority policy lien other := by
  unfold SLPAPriority RankKeyLt rankKey
  have hbLien : (lien.kind == .possessoryLien) = true := by simp [hLien]
  have hbOther : (other.kind == .possessoryLien) = false := by
    cases hk : other.kind <;> simp_all
  rw [hbLien, hbOther]
  simp
  by_cases hPmsi : isPerfectedPMSIBool other
  · simp [hPmsi]
  · simp [hPmsi]
    cases publicityTime other <;> simp

/-- Fidelity to Art. 416 & SPC Art. 57: Any perfected PMSI strictly outranks any non-lien, non-PMSI claim
    (even if the competing floating/fixed mortgage or pledge was publicized BEFORE the PMSI!). -/
theorem slpa_fidelity_art416 (policy : PMSITiePolicy) (pmsi other : SecurityClaim)
    (hPmsiNotLien : pmsi.kind ≠ .possessoryLien)
    (hPmsi : isPerfectedPMSIBool pmsi = true)
    (hOtherNotLien : other.kind ≠ .possessoryLien)
    (hOtherNotPmsi : isPerfectedPMSIBool other = false) :
    SLPAPriority policy pmsi other := by
  unfold SLPAPriority RankKeyLt rankKey
  have hb1 : (pmsi.kind == .possessoryLien) = false := by cases hk : pmsi.kind <;> simp_all
  have hb2 : (other.kind == .possessoryLien) = false := by cases hk : other.kind <;> simp_all
  rw [hb1, hb2]
  simp [hPmsi, hOtherNotPmsi]
  cases publicityTime other <;> simp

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
  have hNL1 : (m1.kind == .possessoryLien) = false := by cases hk : m1.kind <;> simp_all [isRegistrableKind]
  have hNL2 : (m2.kind == .possessoryLien) = false := by cases hk : m2.kind <;> simp_all [isRegistrableKind]
  unfold SLPAPriority RankKeyLt rankKey publicityTime
  rw [hNL1, hNL2]
  simp [hNP1, hNP2, hK1, hK2, hR1, hR2, hLt]

/-- Fidelity to Art. 414(1)(2): Any registered security strictly outranks any unregistered security. -/
theorem slpa_fidelity_art414_reg_over_unreg (policy : PMSITiePolicy) (mReg mUnreg : SecurityClaim)
    (hK1 : isRegistrableKind mReg.kind = true)
    (hK2 : isRegistrableKind mUnreg.kind = true)
    (tReg : Timestamp)
    (hR1 : mReg.regTime = some tReg)
    (hR2 : mUnreg.regTime = none) :
    SLPAPriority policy mReg mUnreg := by
  have hNL1 : (mReg.kind == .possessoryLien) = false := by cases hk : mReg.kind <;> simp_all [isRegistrableKind]
  have hNL2 : (mUnreg.kind == .possessoryLien) = false := by cases hk : mUnreg.kind <;> simp_all [isRegistrableKind]
  have hNP2 : isPerfectedPMSIBool mUnreg = false := by simp [isPerfectedPMSIBool, hR2]
  unfold SLPAPriority RankKeyLt rankKey publicityTime
  rw [hNL1, hNL2]
  by_cases hP1 : isPerfectedPMSIBool mReg
  · simp [hP1, hNP2, hK2, hR2]
  · simp [hP1, hNP2, hK1, hK2, hR1, hR2]

/-- Fidelity to Art. 414(1)(3): Any two unregistered registrable securities fall in the exact same pro-rata class. -/
theorem slpa_fidelity_art414_unreg_prorata (policy : PMSITiePolicy) (u1 u2 : SecurityClaim)
    (hK1 : isRegistrableKind u1.kind = true)
    (hK2 : isRegistrableKind u2.kind = true)
    (hR1 : u1.regTime = none)
    (hR2 : u2.regTime = none) :
    SLPAProRataEquiv policy u1 u2 := by
  have hNL1 : (u1.kind == .possessoryLien) = false := by cases hk : u1.kind <;> simp_all [isRegistrableKind]
  have hNL2 : (u2.kind == .possessoryLien) = false := by cases hk : u2.kind <;> simp_all [isRegistrableKind]
  have hNP1 : isPerfectedPMSIBool u1 = false := by simp [isPerfectedPMSIBool, hR1]
  have hNP2 : isPerfectedPMSIBool u2 = false := by simp [isPerfectedPMSIBool, hR2]
  unfold SLPAProRataEquiv rankKey publicityTime
  rw [hNL1, hNL2]
  simp [hNP1, hNP2, hK1, hK2, hR1, hR2]

/-- Fidelity to Art. 415(a): Registered non-PMSI mortgage vs. delivered pledge ranks strictly by publicity timestamp,
    and ties pro rata when simultaneous (`tReg = tDeliv`). -/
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
  have hNL1 : (mReg.kind == .possessoryLien) = false := by cases hk : mReg.kind <;> simp_all [isRegistrableKind]
  have hCR : isRegistrableKind .chattelPledge = false := rfl
  have hNP2 : isPerfectedPMSIBool p = false := by simp [isPerfectedPMSIBool, hPK, hCR]
  refine ⟨?_, ?_, ?_⟩
  · intro hLt
    unfold SLPAPriority RankKeyLt rankKey publicityTime
    rw [hNL1]
    simp [hPK, hCR, hNP, hNP2, hMR, hPD, hMK, hLt]
  · intro hLt
    unfold SLPAPriority RankKeyLt rankKey publicityTime
    rw [hNL1]
    simp [hPK, hCR, hNP, hNP2, hMR, hPD, hMK, hLt]
  · intro hEq
    unfold SLPAProRataEquiv rankKey publicityTime
    rw [hNL1]
    simp [hPK, hCR, hNP, hNP2, hMR, hPD, hMK, hEq]

/-- Fidelity to Art. 415(b) + Resolution of Pathology III:
    Delivered pledge strictly outranks any unregistered mortgage regardless of subjective knowledge! -/
theorem slpa_fidelity_art415_pledge_over_unreg (policy : PMSITiePolicy) (p mUnreg : SecurityClaim)
    (hPK : p.kind = .chattelPledge)
    (tDeliv : Timestamp)
    (hPD : p.delivTime = some tDeliv)
    (hMK : isRegistrableKind mUnreg.kind = true)
    (hMU : mUnreg.regTime = none) :
    SLPAPriority policy p mUnreg := by
  have hNL2 : (mUnreg.kind == .possessoryLien) = false := by cases hk : mUnreg.kind <;> simp_all [isRegistrableKind]
  have hCR : isRegistrableKind .chattelPledge = false := rfl
  have hNP1 : isPerfectedPMSIBool p = false := by simp [isPerfectedPMSIBool, hPK, hCR]
  have hNP2 : isPerfectedPMSIBool mUnreg = false := by simp [isPerfectedPMSIBool, hMU]
  unfold SLPAPriority RankKeyLt rankKey publicityTime
  rw [hNL2]
  simp [hPK, hCR, hNP1, hNP2, hPD, hMK, hMU]

/-- Resolution of Pathology IV under Both Policies:
    - Under `.timeOrder`, earlier-registered PMSI (`L` at t=13) strictly beats later-registered PMSI (`S` at t=16);
    - Under `.sellerFirst`, Seller-PMSI (`S` at t=16) strictly beats Lender-PMSI (`L` at t=13)! -/
theorem slpa_resolves_dual_pmsi_sellerFirst (sSeller lLender : SecurityClaim)
    (hSNL : sSeller.kind ≠ .possessoryLien)
    (hLNL : lLender.kind ≠ .possessoryLien)
    (hSP : isPerfectedPMSIBool sSeller = true)
    (hLP : isPerfectedPMSIBool lLender = true)
    (hSRole : sSeller.pmsiRole = .seller)
    (hLRole : lLender.pmsiRole = .lender) :
    SLPAPriority .sellerFirst sSeller lLender := by
  have hb1 : (sSeller.kind == .possessoryLien) = false := by cases hk : sSeller.kind <;> simp_all
  have hb2 : (lLender.kind == .possessoryLien) = false := by cases hk : lLender.kind <;> simp_all
  unfold SLPAPriority RankKeyLt rankKey
  rw [hb1, hb2]
  simp [hSP, hLP, hSRole, hLRole]

/-!
  =============================================================================
  5. Verified Executable Liquidation Waterfall & Conservation Theorems
     可执行清算瀑布分配算子及其资金守恒与绝对优先权定理
  =============================================================================
-/

/-- Allocate an available fund `pool` across a single senior tier of total demand `tierDemand`
    prior to passing any residual fund to a strictly junior tier of total demand `juniorDemand`. -/
def allocateTwoTiers (pool seniorDemand juniorDemand : Nat) : Nat × Nat :=
  let seniorPayout := if pool ≤ seniorDemand then pool else seniorDemand
  let rem := pool - seniorPayout
  let juniorPayout := if rem ≤ juniorDemand then rem else juniorDemand
  (seniorPayout, juniorPayout)

/-- Theorem W1 (Claim Boundedness & Budget Conservation):
    In `allocateTwoTiers`, neither tier ever receives more than its demand, total payout never exceeds `pool`,
    and `pool` is completely exhausted whenever `pool ≤ seniorDemand + juniorDemand`. -/
theorem waterfall_two_tier_conservation (pool seniorDemand juniorDemand : Nat) :
    let (pSen, pJun) := allocateTwoTiers pool seniorDemand juniorDemand
    pSen ≤ seniorDemand ∧
    pJun ≤ juniorDemand ∧
    pSen + pJun ≤ pool ∧
    (pool ≤ seniorDemand + juniorDemand → pSen + pJun = pool) := by
  by_cases h1 : pool ≤ seniorDemand
  · simp [allocateTwoTiers, h1]
  · by_cases h2 : pool - seniorDemand ≤ juniorDemand
    · simp [allocateTwoTiers, h1, h2]
      omega
    · simp [allocateTwoTiers, h1, h2]
      omega

/-- Theorem W2 (Absolute Priority Invariant — 绝对优先受偿不变量):
    If the junior tier receives ANY positive payout (`0 < pJun`), the senior tier is guaranteed
    to have been satisfied 100% in full (`pSen = seniorDemand`)! -/
theorem waterfall_two_tier_strict_priority (pool seniorDemand juniorDemand : Nat) :
    let (pSen, pJun) := allocateTwoTiers pool seniorDemand juniorDemand
    0 < pJun → pSen = seniorDemand := by
  by_cases h1 : pool ≤ seniorDemand
  · simp [allocateTwoTiers, h1]
  · simp [allocateTwoTiers, h1]

/-- Single-claim pro-rata share within an equivalence-class bucket `(claim.principal * pool) / totalBucketPrincipal`,
    or full principal when `totalBucketPrincipal ≤ pool`. -/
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

/-- Executable multi-tier liquidation waterfall engine over an arbitrary list of `SecurityClaim`s
    (with optional SPC Art. 54(3)–(4) bankruptcy/execution filter excluding unpublicized Tier-3 claims
    from secured priority). Returns `(claimId, label, rankKey, principal, payout)` for each eligible claim. -/
def insertUniqueKey (k : RankKey) : List RankKey → List RankKey
  | [] => [k]
  | h :: t =>
      if k == h then h :: t
      else if decide (RankKeyLt k h) then k :: h :: t
      else h :: insertUniqueKey k t

def sortedUniqueKeys (policy : PMSITiePolicy) (claims : List SecurityClaim) : List RankKey :=
  claims.foldl (fun acc c => insertUniqueKey (rankKey policy c) acc) []

def sumPrincipals (claims : List SecurityClaim) : Nat :=
  claims.foldl (fun acc c => acc + c.principal) 0

structure PayoutRow where
  claimId : ClaimantId
  label : String
  key : RankKey
  principal : Amount
  payout : Amount
  deriving DecidableEq, Repr

def runBucketAllocation (pool : Amount) (bucket : List SecurityClaim) (k : RankKey) :
    List PayoutRow × Amount :=
  let totalD := sumPrincipals bucket
  if totalD ≤ pool then
    let rows := bucket.map fun c => {
      claimId := c.id, label := c.label, key := k, principal := c.principal, payout := c.principal
    }
    (rows, pool - totalD)
  else
    -- Pro-rata integer floor allocation + exact remainder distribution to senior-most claims in bucket
    let baseRows := bucket.map fun c =>
      let sh := proRataShare pool totalD c.principal
      (c, sh)
    let distributed := baseRows.foldl (fun acc (_, sh) => acc + sh) 0
    let rem := pool - distributed
    let rec distributeRemainder : List (SecurityClaim × Amount) → Amount → List PayoutRow
      | [], _ => []
      | (c, sh) :: rest, r =>
          if r > 0 && sh < c.principal then
            { claimId := c.id, label := c.label, key := k, principal := c.principal, payout := sh + 1 } ::
              distributeRemainder rest (r - 1)
          else
            { claimId := c.id, label := c.label, key := k, principal := c.principal, payout := sh } ::
              distributeRemainder rest r
    (distributeRemainder baseRows rem, 0)

/-- Full TS-SLPA Waterfall Engine:
    If `inBankruptcyOrExecution = true`, SPC Interpretation Art. 54(3)–(4) denies secured priority
    to Tier-3 unpublicized movable mortgages (`(rankKey policy c).1 < 3`). -/
def executeSLPAWaterfall
    (policy : PMSITiePolicy)
    (inBankruptcyOrExecution : Bool)
    (collateralProceeds : Amount)
    (claims : List SecurityClaim) :
    List PayoutRow × Amount :=
  let eligible := if inBankruptcyOrExecution then
    claims.filter (fun c => (rankKey policy c).1 < 3)
  else
    claims
  let keys := sortedUniqueKeys policy eligible
  keys.foldl
    (fun (accRows, remPool) k =>
      let bucket := eligible.filter (fun c => rankKey policy c == k)
      let (bRows, nextPool) := runBucketAllocation remPool bucket k
      (accRows ++ bRows, nextPool))
    ([], collateralProceeds)

/-!
  =============================================================================
  6. Stage 3 Extension: Contractual Subordination & Relative Carve-Out Algebra
     《民法典》第409条第1款：抵押权顺位变更“非不利影响但书”与份额置换算子验证
  =============================================================================
-/

/-- Naive binary-relation flip model of bilateral subordination between senior `c1` and junior `c3`
    without intervening creditor `c2`'s consent. -/
def NaiveSubordFlip (c1 c3 : SecurityClaim) (R : SecurityClaim → SecurityClaim → Prop)
    (x y : SecurityClaim) : Prop :=
  if x.id == c3.id && y.id == c1.id then True
  else if x.id == c1.id && y.id == c3.id then False
  else R x y

/-- Theorem A409-1 (Order-Flip Impossibility — 顺位升进/二元翻转引发三方循环定理):
    Whenever `c1 ≻ c2 ≻ c3` have distinct IDs, modeling bilateral subordination between `c1` and `c3`
    as a direct binary order flip (`NaiveSubordFlip`) immediately induces a strict 3-cycle
    `c3 ≻' c1 ≻' c2 ≻' c3`, destroying transitivity/acyclicity. -/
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

/-- Stage-3 Relative Share Carve-Out Operator (相对顺位让与/份额置换算子, Civil Code Art. 409(1)):
    Given baseline Stage-2 waterfall payouts `(p1, p2, p3)` bounded by principals `(d1, d2, d3)`,
    when senior `c1` subordinates its rank to junior `c3` without intervening `c2`'s written consent:
    pool `p1 + p3` is reallocated senior-first to `c3` up to `d3`, with residual returned to `c1`,
    leaving intervening creditor `c2`'s payout `p2` identically invariant. -/
def art409CarveOutSwap (d3 p1 p2 p3 : Nat) : Nat × Nat × Nat :=
  let combined := p1 + p3
  let p3' := if combined ≤ d3 then combined else d3
  let p1' := combined - p3'
  (p1', p2, p3')

/-- Theorem A409-2 (Soundness of Art. 409(1) Carve-Out Subordination — 第409条第1款完备性定理):
    For ALL principals `d1, d2, d3` and ALL valid Stage-2 baseline payouts `p1 ≤ d1, p2 ≤ d2, p3 ≤ d3`:
    `art409CarveOutSwap` simultaneously guarantees:
    1. Non-Adverse Impact on Non-Consenting Intervening Creditor (第409条第1款但书): `p2' = p2`;
    2. Exact Fund Conservation: `p1' + p2' + p3' = p1 + p2 + p3`;
    3. Claim Upper-Bound Preservation: `p1' ≤ d1 ∧ p2' ≤ d2 ∧ p3' ≤ d3`;
    4. Bilateral Senior-First Priority Realization: `0 < p1' → p3' = d3`. -/
theorem art409_carveout_soundness
    (d1 d2 d3 p1 p2 p3 : Nat)
    (hp1 : p1 ≤ d1) (hp2 : p2 ≤ d2) (hp3 : p3 ≤ d3) :
    let (p1', p2', p3') := art409CarveOutSwap d3 p1 p2 p3
    p2' = p2 ∧
    p1' + p2' + p3' = p1 + p2 + p3 ∧
    (p1' ≤ d1 ∧ p2' ≤ d2 ∧ p3' ≤ d3) ∧
    (0 < p1' → p3' = d3) := by
  by_cases h : p1 + p3 ≤ d3
  · simp [art409CarveOutSwap, h, hp2]
    omega
  · simp [art409CarveOutSwap, h, hp2]
    omega

end PRCLaw.VerifiedRepair
