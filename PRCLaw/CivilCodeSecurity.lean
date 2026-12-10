/-
  PRCLaw/CivilCodeSecurity.lean
  Formalization of the PRC Civil Code (2020) Movable & Functional Security Interest System
  and the SPC Judicial Interpretation on Security Systems (Fa Shi [2020] No. 28)
  《中华人民共和国民法典》动产与权利担保体系及《最高人民法院民法典担保制度解释》形式化模型
-/

namespace PRCLaw.CivilCodeSecurity

abbrev ClaimantId := Nat
abbrev Timestamp := Nat
abbrev Amount := Nat

/-- Taxonomy of movable security interests under the PRC Civil Code's "functionalist + formalist" hybrid system:
    - Typical non-possessory mortgages: `chattelMortgage` (Art. 395, 403), `floatingMortgage` (Art. 396, 403)
    - Functional / atypical registrable securities assimilated via Art. 414(2):
      `retentionOfTitle` (所有权保留, Art. 641–643), `financialLease` (融资租赁, Art. 745)
    - Possessory contractual security: `chattelPledge` (动产质权, Art. 425, 429)
    - Statutory possessory super-priority security: `possessoryLien` (留置权, Art. 447, 456) -/
inductive SecurityKind where
  | chattelMortgage   -- 一般动产抵押权（第395、403条）
  | floatingMortgage  -- 动产浮动抵押权（第396、403、404条）
  | retentionOfTitle  -- 所有权保留担保权益（第641条、第414条第2款）
  | financialLease    -- 融资租赁出租人担保权益（第745条、第414条第2款）
  | chattelPledge     -- 动产质权（第425、429条）
  | possessoryLien    -- 动产留置权（第447、456条）
  deriving DecidableEq, Repr

/-- Purchase-Money Security Interest (价款债权抵押权 / 购置款超级优先权) role under Civil Code Art. 416
    and SPC Security System Interpretation Art. 57(1)(1)–(3). -/
inductive PMSIRole where
  | none    -- 普通非购置款担保债权
  | seller  -- 第57条第1款第1项：设立抵押权或保留所有权的出卖人
  | lender  -- 第57条第1款第2项：为价款支付提供融资的债权人
  | lessor  -- 第57条第1款第3项：融资租赁合同的出租人
  deriving DecidableEq, Repr

/-- Whether a `SecurityKind` belongs to the registrable non-possessory security family
    governed by Civil Code Art. 403/641/745 and Art. 414(1)–(2). -/
def isRegistrableKind : SecurityKind → Bool
  | .chattelMortgage  => true
  | .floatingMortgage => true
  | .retentionOfTitle => true
  | .financialLease   => true
  | .chattelPledge    => false
  | .possessoryLien   => false

/-- Formal record of a security claim on a specific movable collateral item of the debtor. -/
structure SecurityClaim where
  id : ClaimantId
  label : String
  kind : SecurityKind
  principal : Amount
  contractTime : Timestamp         -- 担保合同生效时间（第403条设立时点）
  regTime : Option Timestamp       -- 统一动产和权利担保登记时间（未登记则为 none）
  delivTime : Option Timestamp     -- 占有移转/交付时间（质权设立时点第429条，留置权占有时点第447条）
  pmsiRole : PMSIRole              -- 是否系购置价款担保（第416条、解释第57条）
  collateralAcqTime : Timestamp    -- 债务人（买受人/承租人）取得标的物交付的时间（用于计算10日宽限期）
  deriving DecidableEq, Repr

/-- Subjective epistemic relation `EpistemicEnv x y`:
    `true` iff claimant `x`, at the time of acquiring/perfecting `x`'s right, knew or ought to have known
    ("知道或者应当知道", i.e. mala fide / 非善意) of `y`'s prior unpublicized security contract. -/
abbrev EpistemicEnv := ClaimantId → ClaimantId → Bool

/-- Good faith predicate ("善意"): `x` is bona fide with respect to `y` iff `x` did NOT know of `y`'s prior contract. -/
def IsBonaFide (env : EpistemicEnv) (x y : ClaimantId) : Prop :=
  env x y = false

/-- Validity (Creation / Attachment, 设立效力) under the PRC Civil Code:
    - Registrable movable securities take effect upon contract effectiveness (Art. 403, 641, 745).
    - Chattel pledges take effect upon delivery of possession (Art. 429: "质权自出质人交付质押财产时设立").
    - Possessory liens require lawful possession of the debtor's movable (Art. 447). -/
def IsValidSecurity (c : SecurityClaim) : Prop :=
  match c.kind with
  | .chattelMortgage | .floatingMortgage | .retentionOfTitle | .financialLease => True
  | .chattelPledge  => c.delivTime.isSome
  | .possessoryLien => c.delivTime.isSome

/-- Civil Code Art. 416 & SPC Interpretation Art. 57:
    Perfected Purchase-Money Security Interest (已依法在标的物交付后10日内办理登记的购置款超级优先权).
    Requires:
    1. Registrable non-possessory security kind;
    2. Purchase-money / acquisition-financing purpose (`pmsiRole ≠ .none`);
    3. Registration completed within 10 days after the debtor took delivery (`tReg ≤ collateralAcqTime + 10`). -/
def isPerfectedPMSIBool (c : SecurityClaim) : Bool :=
  isRegistrableKind c.kind &&
  (c.pmsiRole != .none) &&
  match c.regTime with
  | some tReg => decide (tReg ≤ c.collateralAcqTime + 10)
  | none      => false

def IsPerfectedPMSI (c : SecurityClaim) : Prop :=
  isPerfectedPMSIBool c = true

/-- Publicity timestamp (`Option Timestamp`):
    - For registrable securities: `c.regTime`
    - For possessory pledges and liens: `c.delivTime` -/
def publicityTime (c : SecurityClaim) : Option Timestamp :=
  if isRegistrableKind c.kind then c.regTime else c.delivTime

/-!
  =============================================================================
   Transferee & Buyer in Ordinary Course of Business (BIOCB) Rules
  《民法典》第403条、第404条及《担保制度解释》第54条第1-2项、第56条
  =============================================================================
-/

/-- Acquisition of collateral by a third-party buyer/transferee. -/
structure BuyerAcquisition where
  buyerId : ClaimantId
  acquiredTime : Timestamp
  inSellerOrdinaryBusiness : Bool  -- 出卖人正常经营活动中（第404条）
  paidReasonablePrice : Bool       -- 已经支付合理价款（第404条）
  tookPossession : Bool            -- 并取得抵押财产/占有（第404条、解释第54条第1项）
  excessiveQuantity : Bool         -- 解释第56条第1项除外：购买商品数量明显超过一般买受人
  isProductionEquipment : Bool     -- 解释第56条第2项除外：购买出卖人的生产设备
  forSecurityPurpose : Bool        -- 解释第56条第3项除外：订立买卖合同的目的在于担保
  deriving DecidableEq, Repr

/-- Qualified Buyer in the Ordinary Course of Business (正常经营活动买受人, Art. 404 + SPC Art. 56):
    Satisfies Art. 404 positive elements AND triggers NONE of SPC Art. 56's three exclusions. -/
def isQualifiedBIOCB (b : BuyerAcquisition) : Bool :=
  b.inSellerOrdinaryBusiness &&
  b.paidReasonablePrice &&
  b.tookPossession &&
  !b.excessiveQuantity &&
  !b.isProductionEquipment &&
  !b.forSecurityPurpose

/-- Whether a movable security encumbrance `c` survives against buyer `b` (追及效力存续判定)
    under Civil Code Art. 403, Art. 404, and SPC Interpretation Art. 54(1) & Art. 56:
    1. If `c` is a registrable movable security established prior to transfer:
       - Against a qualified BIOCB (`isQualifiedBIOCB b = true`), even a *registered* mortgage
         cannot be asserted (Art. 404: "以动产抵押的，不得对抗正常经营活动中已经支付合理价款并取得抵押财产的买受人").
       - Against a non-BIOCB buyer who took possession:
         * If `c` was registered prior to `b.acquiredTime`, `c` survives (`true`).
         * If `c` was unregistered at `b.acquiredTime`, `c` survives iff the mortgagee proves `b` knew
           or ought to have known of the mortgage contract (`env b.buyerId c.id = true`, SPC Art. 54(1)). -/
def encumbranceSurvivesTransfer (env : EpistemicEnv) (c : SecurityClaim) (b : BuyerAcquisition) : Bool :=
  if isRegistrableKind c.kind then
    if isQualifiedBIOCB b then
      false
    else if !b.tookPossession then
      true
    else
      match c.regTime with
      | some tReg =>
          if tReg ≤ b.acquiredTime then true else env b.buyerId c.id
      | none =>
          env b.buyerId c.id
  else
    true

/-!
  =============================================================================
   Individual Statutory Priority Predicates (Literal / Clause-by-Clause Encoding)
  =============================================================================
-/

/-- Naive Literal Reading of Art. 403 applied to competing creditors ("未经登记，不得对抗善意第三人"):
    If `c1` is an earlier-created unregistered chattel mortgage (`c1.contractTime < c2.contractTime`,
    `c1.regTime = none`) and `c2` is a *mala fide* subsequent third-party creditor (`env c2.id c1.id = true`,
    i.e., NOT a bona fide third party), then `c1`'s earlier property right IS opposable against `c2`,
    yielding `c1 ≻ c2`. Conversely, if `c2` is bona fide and publicized, `c2 ≻ c1`. -/
def LiteralArt403Priority (env : EpistemicEnv) (c1 c2 : SecurityClaim) : Prop :=
  isRegistrableKind c1.kind = true ∧
  c1.regTime = none ∧
  c1.contractTime < c2.contractTime ∧
  env c2.id c1.id = true

/-- Civil Code Art. 414(1)(1)–(2) & (2) Objective Priority among Registrable Security Interests:
    (1) Both registered: earlier registration strictly prevails (`t1 < t2`);
    (2) Registered strictly prevails over unregistered (`c1.regTime.isSome ∧ c2.regTime = none`),
        WITHOUT any subjective good-faith requirement! -/
def Art414StrictPriority (c1 c2 : SecurityClaim) : Prop :=
  isRegistrableKind c1.kind = true ∧
  isRegistrableKind c2.kind = true ∧
  ((∃ t1 t2, c1.regTime = some t1 ∧ c2.regTime = some t2 ∧ t1 < t2) ∨
   (c1.regTime.isSome = true ∧ c2.regTime = none))

/-- Civil Code Art. 414(1)(3): Two unregistered registrable securities rank equally (pro rata). -/
def Art414ProRata (c1 c2 : SecurityClaim) : Prop :=
  isRegistrableKind c1.kind = true ∧
  isRegistrableKind c2.kind = true ∧
  c1.regTime = none ∧
  c2.regTime = none

/-- Civil Code Art. 415 Literal Text ("同一财产既设立抵押权又设立质权的，按照登记、交付的时间先后确定清偿顺序"):
    Compares registration timestamp of a mortgage/registrable security with delivery timestamp of a pledge. -/
def Art415LiteralTimePriority (c1 c2 : SecurityClaim) : Prop :=
  ((isRegistrableKind c1.kind = true ∧ c2.kind = .chattelPledge ∧
    ∃ tReg tDeliv, c1.regTime = some tReg ∧ c2.delivTime = some tDeliv ∧ tReg < tDeliv) ∨
   (c1.kind = .chattelPledge ∧ isRegistrableKind c2.kind = true ∧
    ∃ tDeliv tReg, c1.delivTime = some tDeliv ∧ c2.regTime = some tReg ∧ tDeliv < tReg))

/-- Civil Code Art. 416 Literal Text ("该抵押权人优先于抵押物买受人的其他担保物权人受偿，但是留置权人除外"):
    Any perfected PMSI (`IsPerfectedPMSI c1`) ranks ahead of any other distinct security claim `c2`
    on the buyer's collateral, provided `c2` is not a possessory lien (`c2.kind ≠ .possessoryLien`). -/
def Art416LiteralPriority (c1 c2 : SecurityClaim) : Prop :=
  c1.id ≠ c2.id ∧
  IsPerfectedPMSI c1 ∧
  IsValidSecurity c2 ∧
  c2.kind ≠ .possessoryLien

/-- Civil Code Art. 456 ("同一动产上已经设立抵押权或者质权，该动产又被留置的，留置权人优先受偿"):
    A valid possessory lien outranks any non-lien security interest. -/
def Art456LienPriority (c1 c2 : SecurityClaim) : Prop :=
  c1.kind = .possessoryLien ∧
  IsValidSecurity c1 ∧
  c2.kind ≠ .possessoryLien ∧
  IsValidSecurity c2

end PRCLaw.CivilCodeSecurity
