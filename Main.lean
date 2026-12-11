/-
  Main.lean
  Executable Computational Adjudication & Waterfall Demonstration Suite (`lake exe prclaw_demo`)
  基于 Lean 4 形式化验证的中国《民法典》动产担保竞存典型案例计算实验套件
-/

import PRCLaw

open PRCLaw.CivilCodeSecurity
open PRCLaw.ConflictsAndParadoxes
open PRCLaw.VerifiedRepair

def printWaterfall (title : String) (proceeds : Amount) (res : List PayoutRow × Amount) : IO Unit := do
  IO.println s!"=================================================================="
  IO.println s!"Case: {title}"
  IO.println s!"Collateral Auction Proceeds: {proceeds} (10,000 RMB units)"
  IO.println s!"------------------------------------------------------------------"
  for r in res.1 do
    IO.println s!"  [RankKey {repr r.key}] ID={r.claimId} | {r.label}"
    IO.println s!"      Principal = {r.principal}  -->  Verified Payout = {r.payout}"
  IO.println s!"  Residual Debtor Estate Return: {res.2}"
  IO.println s!"==================================================================\n"

def main : IO Unit := do
  IO.println "PRCLaw Lean 4 Formal Verification & Computational Adjudication Suite"
  IO.println "All theorems verified by the Lean 4 kernel with ZERO `sorry` axioms.\n"

  -- Case 1: 4-tier competition (Floating Mortgage t=1 vs Perfected Equipment PMSI t=15 vs Repair Lien t=30 vs Unregistered Mortgage t=2)
  let cFloat : SecurityClaim := {
    id := 101, label := "Bank A (Registered Floating Mortgage, Art. 396/403, t_reg=1)",
    kind := .floatingMortgage, principal := 200, contractTime := 1, regTime := some 1,
    delivTime := none, pmsiRole := .none, collateralAcqTime := 0
  }
  let cUnreg : SecurityClaim := {
    id := 102, label := "Supplier B (Unregistered Chattel Mortgage, Art. 403, t_contract=2)",
    kind := .chattelMortgage, principal := 80, contractTime := 2, regTime := none,
    delivTime := none, pmsiRole := .none, collateralAcqTime := 0
  }
  let cPMSI : SecurityClaim := {
    id := 103, label := "Vendor C (Retention-of-Title PMSI, Art. 416/641, acq=10, t_reg=15 <= 20)",
    kind := .retentionOfTitle, principal := 150, contractTime := 10, regTime := some 15,
    delivTime := none, pmsiRole := .seller, collateralAcqTime := 10
  }
  let cLien : SecurityClaim := {
    id := 104, label := "Repair Workshop D (Possessory Lien, Art. 456, t_deliv=30)",
    kind := .possessoryLien, principal := 30, contractTime := 30, regTime := none,
    delivTime := some 30, pmsiRole := .none, collateralAcqTime := 0
  }
  let res1 := executeSLPAWaterfall .sellerFirst false 300 [cFloat, cUnreg, cPMSI, cLien]
  printWaterfall "Scenario 1: Four-Tier Competition (Lien > PMSI > Earlier Floating Mortgage > Unregistered)" 300 res1

  -- Case 2: Resolving Pathology III (Unregistered Mortgage A vs Mala Fide Pledge P vs Registered Mortgage C)
  let res2 := executeSLPAWaterfall .timeOrder false 150 [claimA_unreg, claimP_pledge_malafide, claimC_reg_bonafide]
  printWaterfall "Scenario 2: Resolving Cross-Security Cycle (Art. 415 Pledge P > Reg Mortgage C > Unreg Mortgage A)" 150 res2

  -- Case 3A vs 3B: Resolving Pathology IV (Dual PMSI: Bank Lender PMSI t_reg=13 vs Seller PMSI t_reg=16 on proceeds=80)
  let res3a := executeSLPAWaterfall .timeOrder false 80 [claimL_lenderPMSI, claimS_sellerPMSI]
  printWaterfall "Scenario 3A: Dual PMSI under De Lege Lata Policy (.timeOrder / Art. 414(1)(1) Fallback)" 80 res3a

  let res3b := executeSLPAWaterfall .sellerFirst false 80 [claimL_lenderPMSI, claimS_sellerPMSI]
  printWaterfall "Scenario 3B: Dual PMSI under De Lege Ferenda Policy (.sellerFirst / Comparative Vendor Priority)" 80 res3b

  -- Case 4: Simultaneous Registration & Delivery Tie + Two Unregistered Mortgages in Bankruptcy vs Non-Bankruptcy
  let cUnreg2 : SecurityClaim := {
    id := 22, label := "Unregistered Financial Lease E (Art. 745, principal=300)",
    kind := .financialLease, principal := 300, contractTime := 4, regTime := none,
    delivTime := none, pmsiRole := .none, collateralAcqTime := 0
  }
  let res4_nonBk := executeSLPAWaterfall .timeOrder false 260 [claimM_t5, claimP_t5, claimA_unreg, cUnreg2]
  printWaterfall "Scenario 4A: Simultaneous Mortgage/Pledge Tie (t=5) + Unregistered Pro-Rata (Non-Bankruptcy)" 260 res4_nonBk

  let res4_bk := executeSLPAWaterfall .timeOrder true 260 [claimM_t5, claimP_t5, claimA_unreg, cUnreg2]
  printWaterfall "Scenario 4B: Same Claims in Bankruptcy (SPC Art. 54(4) Excludes Unregistered Claims from Priority)" 260 res4_bk

  -- Case 5: Stage 1 Transfer Filter (Art. 404 BIOCB Inventory vs SPC Art. 56(2) Production Equipment)
  let buyerInventory : BuyerAcquisition := {
    buyerId := 901, acquiredTime := 20, inSellerOrdinaryBusiness := true,
    paidReasonablePrice := true, tookPossession := true,
    excessiveQuantity := false, isProductionEquipment := false, forSecurityPurpose := false
  }
  let buyerEquipment : BuyerAcquisition := {
    buyerId := 902, acquiredTime := 20, inSellerOrdinaryBusiness := true,
    paidReasonablePrice := true, tookPossession := true,
    excessiveQuantity := false, isProductionEquipment := true, forSecurityPurpose := false
  }
  IO.println "=================================================================="
  IO.println "Scenario 5: Stage-1 In Rem Encumbrance Survival Filter (Art. 404 & SPC Art. 56)"
  IO.println s!"  Registered Floating Mortgage survives ordinary inventory sale (Art. 404): {encumbranceSurvivesTransfer envBKnowsA cFloat buyerInventory}"
  IO.println s!"  Registered Floating Mortgage survives production equipment sale (SPC Art. 56(2)): {encumbranceSurvivesTransfer envBKnowsA cFloat buyerEquipment}"
  IO.println "==================================================================\n"

  -- Case 6: Stage 3 Contractual Rank Subordination Carve-Out (Civil Code Art. 409(1))
  -- M1 (d1=100, t_reg=1) ≻ M2 (d2=100, t_reg=2) ≻ M3 (d3=60 or 150, t_reg=3), proceeds V=180
  -- Baseline Stage-2 payouts: (100, 80, 0). M1 subordinates to M3 without M2's written consent.
  let subCaseA := art409CarveOutSwap 150 100 80 0
  let subCaseB := art409CarveOutSwap 60 100 80 0
  IO.println "=================================================================="
  IO.println "Scenario 6: Stage-3 Contractual Subordination Carve-Out (Art. 409(1) Non-Adverse Proviso)"
  IO.println s!"  Baseline Stage-2 Payouts (V=180, d1=100, d2=100): (p1=100, p2=80, p3=0)"
  IO.println s!"  Case 6A (d3=150, M1 -> M3 swap): (p1'={subCaseA.1}, p2'={subCaseA.2.1} [invariant], p3'={subCaseA.2.2})"
  IO.println s!"  Case 6B (d3=60,  M1 -> M3 swap): (p1'={subCaseB.1}, p2'={subCaseB.2.1} [invariant], p3'={subCaseB.2.2})"
  IO.println "==================================================================\n"

  -- Case 7: Proof-Carrying n-Creditor Waterfall + n-Creditor Stage-3 Subordination (`runCertifiedSLPAWaterfall` + `applyArt409Subordination`)
  let cert1 := runCertifiedSLPAWaterfall .sellerFirst false 300 [cFloat, cUnreg, cPMSI, cLien]
  let postSubRows := applyArt409Subordination 103 102 cert1.rows
  printWaterfall "Scenario 7: n-Creditor Stage-3 Carve-Out (Vendor C [ID=103] Subordinates to Supplier B [ID=102]; Workshop D & Bank A Invariant)" 300 (postSubRows, cert1.remPool)
