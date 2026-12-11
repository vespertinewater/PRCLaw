/-
  PRCLaw/CivilCodeSecurity.lean
  Formalization of Movable and Functional Security Interests in the PRC Civil Code (2020)
  and the Supreme People's Court Judicial Interpretation on Security Systems (Fa Shi [2020] No. 28)
  《中华人民共和国民法典》（2020）动产与权利担保顺位规则及《最高人民法院民法典担保制度司法解释》形式化建模
-/

namespace PRCLaw.CivilCodeSecurity

abbrev ClaimantId := Nat
abbrev Timestamp  := Nat
abbrev Amount     := Nat

/-- Statutory and functional movable security types recognized under the PRC Civil Code:
    - `chattelMortgage`: Typical movable mortgage (动产抵押权, Arts. 395, 403)
    - `floatingMortgage`: Enterprise floating mortgage (动产浮动抵押权, Arts. 396, 403, 404)
    - `retentionOfTitle`: Seller's retention of title (所有权保留买卖出卖人担保权益, Arts. 641–643, 414(2))
    - `financialLease`: Lessor's title in financial lease (融资租赁出租人担保权益, Arts. 745, 414(2))
    - `chattelPledge`: Possessory pledge of movables (动产质权, Arts. 425, 429)
    - `possessoryLien`: Statutory possessory lien (留置权, Arts. 447, 456) -/
inductive SecurityKind where
  | chattelMortgage
  | floatingMortgage
  | retentionOfTitle
  | financialLease
  | chattelPledge
  | possessoryLien
  deriving DecidableEq, Repr

/-- Purchase-Money Security Interest (PMSI / 价款债权抵押权或购置款担保权) financing role
    under Civil Code Art. 416 and SPC Security Interpretation Art. 57(1):
    - `none`: General non-purchase-money debt
    - `seller`: Credit seller / retention-of-title vendor (出卖人价款担保, SPC Interp. Art. 57(1)(1))
    - `lender`: Third-party acquisition financier / bank (为价款支付提供融资的贷款人, SPC Interp. Art. 57(1)(2))
    - `lessor`: Financial leasing lessor (融资租赁出租人, SPC Interp. Art. 57(1)(3)) -/
inductive PMSIRole where
  | none
  | seller
  | lender
  | lessor
  deriving DecidableEq, Repr

/-- Registrable non-possessory movable securities subject to the Unified Movable Financing Registry
    under Civil Code Art. 414(2) and SPC Security Interpretation Arts. 54, 66, 67. -/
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

/-- Computable Boolean check for statutory attachment / creation validity (设立效力):
    - Registrable movable securities attach upon contract effectiveness (Arts. 403, 641, 745).
    - Chattel pledges attach only upon delivery of possession (Art. 429: "质权自出质人交付质押财产时设立").
    - Possessory liens require lawful possession of the debtor's movable (Arts. 447, 457). -/
def isValidSecurityBool (c : SecurityClaim) : Bool :=
  match c.kind with
  | .chattelMortgage | .floatingMortgage | .retentionOfTitle | .financialLease => true
  | .chattelPledge  => c.delivTime.isSome
  | .possessoryLien => c.delivTime.isSome

/-- Propositional attachment / creation validity under the PRC Civil Code. -/
def IsValidSecurity (c : SecurityClaim) : Prop :=
  isValidSecurityBool c = true

/-- Dependent refinement subtype of legally attached security claims (`{ c : SecurityClaim // IsValidSecurity c }`),
    statically ruling out undelivered chattel pledges (Art. 429) and non-possessory liens (Art. 447). -/
abbrev ValidSecurityClaim := { c : SecurityClaim // IsValidSecurity c }

/-- Civil Code Art. 416 & SPC Interpretation Art. 57:
    Perfected Purchase-Money Security Interest (已依法在标的物交付后10日内办理登记的购置款超级优先权). -/
def isPerfectedPMSIBool (c : SecurityClaim) : Bool :=
  isRegistrableKind c.kind &&
  (c.pmsiRole != .none) &&
  match c.regTime with
  | some tReg => decide (tReg ≤ c.collateralAcqTime + 10)
  | none      => false

def IsPerfectedPMSI (c : SecurityClaim) : Prop :=
  isPerfectedPMSIBool c = true

/-- Perfected PMSI claims are automatically valid registrable securities. -/
theorem perfectedPMSI_implies_valid (c : SecurityClaim) (h : isPerfectedPMSIBool c = true) :
    IsValidSecurity c := by
  unfold isPerfectedPMSIBool at h
  unfold IsValidSecurity isValidSecurityBool
  cases hk : c.kind <;> simp_all [isRegistrableKind]

/-- Publicity timestamp (`Option Timestamp`):
    - For registrable securities: `c.regTime`
    - For possessory pledges and liens: `c.delivTime` -/
def publicityTime (c : SecurityClaim) : Option Timestamp :=
  if isRegistrableKind c.kind then c.regTime else c.delivTime

/-!
  =============================================================================
   Transferee & Buyer in Ordinary Course of Business (BIOCB) Rules
  《民法典》第403条、第404条及《担保制度解释》第54条第1项、第56条
  =============================================================================
-/

/-- Acquisition of collateral ownership by a third-party buyer/transferee (受让人, Art. 404 & SPC Art. 54(1)). -/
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

/-- Whether a movable security encumbrance `c` survives against buyer `b` (物权追及效力存续判定)
    under Civil Code Art. 403, Art. 404, and SPC Interpretation Art. 54(1) & Art. 56:
    1. Pre-transfer attachment precondition: a security right created *after* the debtor already
       transferred ownership/possession (`b.acquiredTime < attachmentTime`) cannot bind buyer `b`.
    2. If `c` is a prior registrable movable security (`c.contractTime ≤ b.acquiredTime`):
       - Against a qualified BIOCB (`isQualifiedBIOCB b = true`), even a *registered* mortgage
         is extinguished (Art. 404).
       - Against a non-BIOCB buyer who took possession:
         * If `c` was registered on or before `b.acquiredTime`, `c` survives (`true`).
         * Otherwise, `c` survives iff buyer `b` acted with notice (`env b.buyerId c.id = true`, SPC Art. 54(1)).
    3. If `c` is a possessory pledge or lien, it survives iff validly attached by delivery/possession
       on or before `b.acquiredTime`. -/
def encumbranceSurvivesTransfer (env : EpistemicEnv) (c : SecurityClaim) (b : BuyerAcquisition) : Bool :=
  if isRegistrableKind c.kind then
    if decide (c.contractTime ≤ b.acquiredTime) then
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
      false
  else
    match c.delivTime with
    | some tDeliv => decide (tDeliv ≤ b.acquiredTime)
    | none        => false

/-!
  =============================================================================
   Individual Statutory Priority Predicates (Literal / Clause-by-Clause Encoding)
  =============================================================================
-/

/-- Naive Literal Reading of Art. 403 applied to competing creditors ("未经登记，不得对抗善意第三人"):
    If `c1` is an earlier-created unregistered chattel mortgage (`c1.contractTime < c2.contractTime`,
    `c1.regTime = none`) and `c2` is a *mala fide* subsequent third-party creditor (`env c2.id c1.id = true`),
    then `c1`'s earlier property right is asserted against `c2` (`c1 ≻ c2`). -/
def LiteralArt403Priority (env : EpistemicEnv) (c1 c2 : SecurityClaim) : Prop :=
  isRegistrableKind c1.kind = true ∧
  c1.regTime = none ∧
  c1.contractTime < c2.contractTime ∧
  env c2.id c1.id = true

/-- Civil Code Art. 414(1)(1)–(2) & (2) Objective Priority among Registrable Security Interests:
    (1) Both registered: earlier registration strictly prevails (`t1 < t2`);
    (2) Registered strictly prevails over unregistered (`c1.regTime.isSome ∧ c2.regTime = none`),
        without any subjective good-faith requirement. -/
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
    Any perfected PMSI (`IsPerfectedPMSI c1`) ranks ahead of any other distinct valid security claim `c2`
    on the buyer's collateral, provided `c2` is not a possessory lien (`c2.kind ≠ .possessoryLien`). -/
def Art416LiteralPriority (c1 c2 : SecurityClaim) : Prop :=
  c1.id ≠ c2.id ∧
  IsPerfectedPMSI c1 ∧
  IsValidSecurity c2 ∧
  c2.kind ≠ .possessoryLien

/-- Civil Code Art. 456 ("同一动产上已经设立抵押权或者质权，该动产又被留置的，留置权人优先受偿"):
    A valid possessory lien outranks any valid non-lien security interest. -/
def Art456LienPriority (c1 c2 : SecurityClaim) : Prop :=
  c1.kind = .possessoryLien ∧
  IsValidSecurity c1 ∧
  c2.kind ≠ .possessoryLien ∧
  IsValidSecurity c2

end PRCLaw.CivilCodeSecurity
