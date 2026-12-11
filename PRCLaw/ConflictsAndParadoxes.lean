/-
  PRCLaw/ConflictsAndParadoxes.lean
  Machine-Checked Discovery and Proofs of Structural Normative Conflicts, Priority Cycles,
  Domain Gaps, and Arbitrary-k Liquidation Impossibility in Literal/Naive Interpretations
  of the PRC Civil Code
  《民法典》动产担保竞存规则的规范矛盾、顺位循环悖论与任意 k 环清算不可能性定理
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
  ( (∃ t1 t2, c1.regTime = some t1 ∧ c2.regTime = some t2 ∧ t1 < t2) ∨
    (c1.regTime.isSome = true ∧ c2.regTime = none ∧ env c1.id c2.id = false) ∨
    (c1.regTime = none ∧ c2.regTime.isSome = true ∧ c1.contractTime < c2.contractTime ∧ env c2.id c1.id = true) )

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
    prior unregistered mortgage at t = 1. (SPC Interpretation Art. 54 omits chattel pledgees.) -/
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

/-- Theorem 3b (Cross-Security 3-Cycle Under Subjective Pledge Rule): -/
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
    `mUnreg` can NEVER outrank `p` (`¬ R mUnreg p`). -/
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
  4. Pathology IV (a & b): Dual-PMSI Mutual Priority & Art. 415 vs. Art. 416 Grace-Window Clash
     第416条双价款超级优先权互锁矛盾及10日宽限期内介入动产质权的跨条文冲突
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

/-- Witness: Intervening pledgee P_grace taking delivery at t = 12 during the buyer's 10-day PMSI grace window
    (before Seller S registers PMSI at t = 16 <= 10 + 10). -/
def claimP_intervening_pledge : SecurityClaim := {
  id := 12
  label := "Intervening Pledgee P_grace (Delivered at t=12 during 10-day PMSI grace window)"
  kind := .chattelPledge
  principal := 50
  contractTime := 12
  regTime := none
  delivTime := some 12
  pmsiRole := .none
  collateralAcqTime := 10
}

/-- Theorem 4a (Pathology IV-A — Literal Art. 416 Fails Asymmetry on Competing PMSIs): -/
theorem pathology4_dual_pmsi_mutual_priority :
    Art416LiteralPriority claimL_lenderPMSI claimS_sellerPMSI ∧
    Art416LiteralPriority claimS_sellerPMSI claimL_lenderPMSI := by
  constructor
  · simp [Art416LiteralPriority, IsPerfectedPMSI, isPerfectedPMSIBool, isRegistrableKind,
          IsValidSecurity, isValidSecurityBool, claimL_lenderPMSI, claimS_sellerPMSI]
  · simp [Art416LiteralPriority, IsPerfectedPMSI, isPerfectedPMSIBool, isRegistrableKind,
          IsValidSecurity, isValidSecurityBool, claimL_lenderPMSI, claimS_sellerPMSI]

/-- Theorem 4b (Pathology IV-B — Unstratified Art. 415 vs. Art. 416 Grace-Window Clash):
    When a buyer takes delivery at t = 10, pledges and delivers possession to `P_grace` at t = 12,
    and vendor `S` registers its PMSI at t = 16 (within Art. 416's 10-day grace window),
    literal Art. 415 ranks `P_grace ≻ S` (`t_deliv = 12 < 16 = t_reg`), whereas literal Art. 416
    ranks `S ≻ P_grace` (since Art. 416 carves out only lienholders, not pledgees),
    proving that Art. 415 MUST be domain-restricted to non-PMSI claims via lex specialis! -/
theorem pathology4b_art415_art416_pmsi_pledge_conflict :
    Art415LiteralTimePriority claimP_intervening_pledge claimS_sellerPMSI ∧
    Art416LiteralPriority claimS_sellerPMSI claimP_intervening_pledge := by
  constructor
  · right
    refine ⟨rfl, rfl, 12, 16, rfl, rfl, by decide⟩
  · simp [Art416LiteralPriority, IsPerfectedPMSI, isPerfectedPMSIBool, isRegistrableKind,
          IsValidSecurity, isValidSecurityBool, claimS_sellerPMSI, claimP_intervening_pledge]

/-!
  =============================================================================
  5. Pathology V: Simultaneous Timestamp Granularity Tie & Arbitrary-k Cycle Liquidation Impossibility
     同粒度时间戳竞存空白与任意长度 k 顺位循环下的清算分配不可能性定理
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

/-- Theorem 5a (Simultaneous Publicity Gap in Art. 415): -/
theorem pathology5_simultaneous_timestamp_gap :
    ¬ Art415LiteralTimePriority claimM_t5 claimP_t5 ∧
    ¬ Art415LiteralTimePriority claimP_t5 claimM_t5 := by
  constructor <;> simp [Art415LiteralTimePriority, isRegistrableKind, claimM_t5, claimP_t5]

/-- Sum a function `f : Nat → Nat` over indices `0, 1, ..., k - 1`. -/
def sumCycle (k : Nat) (f : Nat → Nat) : Nat :=
  match k with
  | 0     => 0
  | m + 1 => sumCycle m f + f m

theorem sumCycle_eq_of_forall_eq (k : Nat) (f g : Nat → Nat)
    (hEq : ∀ i, i < k → f i = g i) :
    sumCycle k f = sumCycle k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp [sumCycle]
      have h1 : sumCycle m f = sumCycle m g := ih (fun i hi => hEq i (Nat.lt_succ_of_lt hi))
      have h2 : f m = g m := hEq m (Nat.lt_succ_self m)
      omega

theorem exists_pos_of_sumCycle_pos (k : Nat) (p : Nat → Nat)
    (hPos : 0 < sumCycle k p) :
    ∃ i, i < k ∧ 0 < p i := by
  induction k with
  | zero => simp [sumCycle] at hPos
  | succ m ih =>
      simp [sumCycle] at hPos
      by_cases hpm : 0 < p m
      · exact ⟨m, Nat.lt_succ_self m, hpm⟩
      · have hSumM : 0 < sumCycle m p := by omega
        rcases ih hSumM with ⟨i, hi, hpi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩

/-- Successor index `(i + 1) mod k` along a directed `k`-cycle `0 ≻ 1 ≻ ... ≻ (k-1) ≻ 0`. -/
def nextInCycle (k i : Nat) : Nat :=
  if i + 1 < k then i + 1 else 0

/-- Predecessor index `(i - 1) mod k` along a directed `k`-cycle (`k ≥ 1`). -/
def prevInCycle (k i : Nat) : Nat :=
  match i with
  | 0     => k - 1
  | j + 1 => j

theorem prevInCycle_lt {k i : Nat} (hk : 0 < k) (hi : i < k) :
    prevInCycle k i < k := by
  cases i with
  | zero => simp [prevInCycle]; omega
  | succ j => simp [prevInCycle]; omega

theorem next_of_prevInCycle {k i : Nat} (hk : 0 < k) (hi : i < k) :
    nextInCycle k (prevInCycle k i) = i := by
  cases i with
  | zero =>
      dsimp [prevInCycle, nextInCycle]
      split <;> omega
  | succ j =>
      dsimp [prevInCycle, nextInCycle]
      split <;> omega

/-- Iterated predecessor `s` steps backward around a `k`-cycle from `start`. -/
def iterPrev (k start s : Nat) : Nat :=
  match s with
  | 0     => start
  | m + 1 => prevInCycle k (iterPrev k start m)

theorem iterPrev_lt {k start : Nat} (hk : 0 < k) (hStart : start < k) (s : Nat) :
    iterPrev k start s < k := by
  induction s with
  | zero => exact hStart
  | succ m ih => exact prevInCycle_lt hk ih

/-- Backward cyclic propagation lemma: if `0 < p start`, then after walking `s + 1` steps
    backward around `0 ≻ 1 ≻ ... ≻ k-1 ≻ 0` under senior-first payment, EVERY visited creditor
    is paid 100% of its positive principal `d` (and hence also has positive payout!). -/
theorem k_cycle_backward_propagation
    {k : Nat} (hk : 0 < k) (d p : Nat → Nat)
    (hdPos : ∀ i, i < k → 0 < d i)
    (hSeniorFirst : ∀ i, i < k → 0 < p (nextInCycle k i) → p i = d i)
    {start : Nat} (hStart : start < k) (hpStart : 0 < p start) :
    ∀ s, 0 < p (iterPrev k start s) ∧ p (prevInCycle k (iterPrev k start s)) = d (prevInCycle k (iterPrev k start s)) := by
  intro s
  induction s with
  | zero =>
      simp [iterPrev]
      have hPrevLt : prevInCycle k start < k := prevInCycle_lt hk hStart
      have hNext : nextInCycle k (prevInCycle k start) = start := next_of_prevInCycle hk hStart
      have hFull : p (prevInCycle k start) = d (prevInCycle k start) := by
        apply hSeniorFirst (prevInCycle k start) hPrevLt
        rw [hNext]
        exact hpStart
      exact ⟨hpStart, hFull⟩
  | succ m ih =>
      rcases ih with ⟨_, hFullPrev⟩
      have hCur : iterPrev k start (m + 1) = prevInCycle k (iterPrev k start m) := rfl
      have hCurLt : iterPrev k start (m + 1) < k := iterPrev_lt hk hStart (m + 1)
      have hCurPos : 0 < p (iterPrev k start (m + 1)) := by
        rw [hCur, hFullPrev]
        exact hdPos _ hCurLt
      have hPrev2Lt : prevInCycle k (iterPrev k start (m + 1)) < k := prevInCycle_lt hk hCurLt
      have hNext2 : nextInCycle k (prevInCycle k (iterPrev k start (m + 1))) = iterPrev k start (m + 1) :=
        next_of_prevInCycle hk hCurLt
      have hFull2 : p (prevInCycle k (iterPrev k start (m + 1))) = d (prevInCycle k (iterPrev k start (m + 1))) := by
        apply hSeniorFirst _ hPrev2Lt
        rw [hNext2]
        exact hCurPos
      exact ⟨hCurPos, hFull2⟩

/-- Explicit witness that walking backward `(start + k - 1 - j) % k` steps reaches any target `j < k`. -/
theorem iterPrev_surjective {k start j : Nat} (hk : 0 < k) (hStart : start < k) (hj : j < k) :
    ∃ s, prevInCycle k (iterPrev k start s) = j := by
  -- Helper: for any `x < k` and `t ≤ x`, `iterPrev k x t = x - t`
  have hSub : ∀ x, x < k → ∀ t, t ≤ x → iterPrev k x t = x - t := by
    intro x _ t
    induction t with
    | zero => intro _; simp [iterPrev]
    | succ m ih =>
        intro hm
        have hm' : m ≤ x := by omega
        have hEq : iterPrev k x m = x - m := ih hm'
        have hPos : 0 < x - m := by omega
        simp [iterPrev, hEq]
        cases hxm : x - m with
        | zero => omega
        | succ u => dsimp [prevInCycle]; omega
  by_cases hLe : j < start
  · -- Walk `start - 1 - j` steps to reach `j + 1`, then one `prevInCycle` hits `j`!
    refine ⟨start - 1 - j, ?_⟩
    have ht : start - 1 - j ≤ start := by omega
    rw [hSub start hStart (start - 1 - j) ht]
    have hDiff : start - (start - 1 - j) = j + 1 := by omega
    rw [hDiff]
    rfl
  · -- First walk `start` steps to `0`, one `prevInCycle` wraps to `k - 1`, then walk `(k - 1) - j` steps!
    by_cases hTop : j = k - 1
    · refine ⟨start, ?_⟩
      rw [hSub start hStart start (Nat.le_refl start)]
      simp [prevInCycle, hTop]
    · -- Walk `start + 1` steps to reach `k - 1`, then `(k - 1 - 1 - j)` more steps!
      have hStepToTop : iterPrev k start (start + 1) = k - 1 := by
        simp [iterPrev]
        rw [hSub start hStart start (Nat.le_refl start)]
        simp [prevInCycle]
      have hAdd : ∀ s1 s2, iterPrev k start (s1 + s2) = iterPrev k (iterPrev k start s1) s2 := by
        intro s1 s2
        induction s2 with
        | zero => simp [iterPrev]
        | succ m ih =>
            have : s1 + (m + 1) = (s1 + m) + 1 := by omega
            rw [this]
            simp [iterPrev, ih]
      let remSteps := (k - 1) - 1 - j
      refine ⟨(start + 1) + remSteps, ?_⟩
      rw [hAdd (start + 1) remSteps, hStepToTop]
      have hTopLt : k - 1 < k := by omega
      have hRemLe : remSteps ≤ k - 1 := by omega
      rw [hSub (k - 1) hTopLt remSteps hRemLe]
      have hDiff2 : (k - 1) - remSteps = j + 1 := by omega
      rw [hDiff2]
      rfl

/-- Theorem 5b (Arbitrary-k Cycle Economic Liquidation Impossibility Theorem):
    For ANY cycle length `k ≥ 1` (covering 2-cycles in P1/P4, 3-cycles in P2/P3/NaiveSubord, and
    arbitrary `k`-cycles), positive principals `d(0), ..., d(k-1) > 0`, and ANY scarce positive
    pool `0 < V < ∑_{i=0}^{k-1} d(i)` allocated to the cycle:
    NO payout vector `p` can satisfy both budget exhaustion (`∑_{i=0}^{k-1} p(i) = V`) and
    cyclic senior-first priority (`∀ i < k, p((i+1) mod k) > 0 → p(i) = d(i)`). -/
theorem k_cycle_waterfall_impossibility
    (k : Nat) (hk : 0 < k)
    (d p : Nat → Nat) (V : Nat)
    (hdPos : ∀ i, i < k → 0 < d i)
    (hVpos : 0 < V)
    (hVscarce : V < sumCycle k d)
    (hBudget : sumCycle k p = V)
    (hSeniorFirst : ∀ i, i < k → 0 < p (nextInCycle k i) → p i = d i) :
    False := by
  have hSumPos : 0 < sumCycle k p := by omega
  rcases exists_pos_of_sumCycle_pos k p hSumPos with ⟨start, hStart, hpStart⟩
  have hAllFull : ∀ j, j < k → p j = d j := by
    intro j hj
    rcases iterPrev_surjective hk hStart hj with ⟨s, hs⟩
    have hProp := (k_cycle_backward_propagation hk d p hdPos hSeniorFirst hStart hpStart s).2
    rw [hs] at hProp
    exact hProp
  have hSumEq : sumCycle k p = sumCycle k d := sumCycle_eq_of_forall_eq k p d hAllFull
  omega

/-- Corollary 5c (3-Party Special Case Preserved for Direct Compatibility): -/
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
  let d : Nat → Nat := fun i => if i == 0 then d1 else if i == 1 then d2 else d3
  let p : Nat → Nat := fun i => if i == 0 then p1 else if i == 1 then p2 else p3
  have hSumD : sumCycle 3 d = d1 + d2 + d3 := by simp [sumCycle, d]
  have hSumP : sumCycle 3 p = p1 + p2 + p3 := by simp [sumCycle, p]
  apply k_cycle_waterfall_impossibility 3 (by decide) d p V
  · intro i hi
    match i with
    | 0 => simp [d]; exact _hd1
    | 1 => simp [d]; exact _hd2
    | 2 => simp [d]; exact _hd3
    | n + 3 => omega
  · exact hVpos
  · rw [hSumD]; exact hVscarce
  · rw [hSumP]; exact hBudget
  · intro i hi
    match i with
    | 0 => simp [nextInCycle, p, d]; exact hPrio12
    | 1 => simp [nextInCycle, p, d]; exact hPrio23
    | 2 => simp [nextInCycle, p, d]; exact hPrio31
    | n + 3 => omega

end PRCLaw.ConflictsAndParadoxes
