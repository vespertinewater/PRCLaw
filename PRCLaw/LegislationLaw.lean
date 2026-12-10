/-
  PRCLaw/LegislationLaw.lean
  Formalization of the PRC Legislation Law (2023 Amendment, Chapter V, Articles 98–106 & 119)
  《中华人民共和国立法法》（2023年修正）第五章“适用与备案审查”规范层级与冲突裁决代数
-/

namespace PRCLaw.LegislationLaw

/-- Enacting state organs under the PRC constitutional and legislative framework. -/
inductive EnactingOrgan where
  | npc                -- 全国人民代表大会
  | npcStandingComm    -- 全国人民代表大会常务委员会
  | stateCouncil       -- 国务院
  | ministry           -- 国务院各部、委员会等（部门规章制定机关）
  | provincialCongress -- 省、自治区、直辖市人大及其常委会
  | municipalCongress  -- 设区的市、自治州人大及其常委会
  | provincialGov      -- 省、自治区、直辖市人民政府
  | municipalGov       -- 设区的市、自治州人民政府
  | spc                -- 最高人民法院（司法解释制定机关，《立法法》第119条）
  deriving DecidableEq, Repr

/-- Formal categories of legal norms in the PRC legal order. -/
inductive NormCategory where
  | constitution           -- 宪法（《立法法》第98条）
  | nationalStatute        -- 法律（《立法法》第99条）
  | adminRegulation        -- 行政法规（《立法法》第99、100条）
  | localRegulationProv    -- 省级地方性法规（《立法法》第100条）
  | localRegulationMuni    -- 设区的市地方性法规
  | departmentalRule       -- 部门规章（《立法法》第101、106条）
  | localGovRuleProv       -- 省级地方政府规章（《立法法》第100、101条）
  | localGovRuleMuni       -- 设区的市地方政府规章
  | judicialInterpretation -- 最高人民法院司法解释（《立法法》第119条，须符合法律规定）
  deriving DecidableEq, Repr

/-- Subject-matter specificity lattice node: smaller depth = more general, larger = more specific,
    tagged by branch so unrelated domains are not falsely comparable. -/
structure ScopeDomain where
  branch : Nat
  specificityDepth : Nat
  deriving DecidableEq, Repr

/-- Strict specificity relation (`n1` is strictly more specific than `n2` on the same legal matter). -/
def StrictlyMoreSpecific (s1 s2 : ScopeDomain) : Prop :=
  s1.branch = s2.branch ∧ s2.specificityDepth < s1.specificityDepth

/-- Representation of an individual legal norm provision. -/
structure LegalNorm where
  id : Nat
  title : String
  organ : EnactingOrgan
  category : NormCategory
  enactedAt : Nat       -- Timestamp (e.g., YYYYMMDD)
  scope : ScopeDomain
  deriving DecidableEq, Repr

/-- Strict hierarchical superiority (`Lex Superior`, 《立法法》第98—100条、第119条):
    `LexSuperior c1 c2` holds iff category `c1` strictly outranks `c2` by constitutional hierarchy.
    Crucially, Local Regulations (`localRegulation*`) and Departmental Rules (`departmentalRule`)
    do NOT strictly dominate one another (Art. 106(2)), nor do Departmental Rules and Local Gov Rules
    (Art. 101: "部门规章之间、部门规章与地方政府规章之间具有同等效力"). -/
def CategorySuperior : NormCategory → NormCategory → Prop
  | .constitution, c => c ≠ .constitution
  | .nationalStatute, c =>
      c = .adminRegulation ∨ c = .localRegulationProv ∨ c = .localRegulationMuni ∨
      c = .departmentalRule ∨ c = .localGovRuleProv ∨ c = .localGovRuleMuni ∨
      c = .judicialInterpretation
  | .adminRegulation, c =>
      c = .localRegulationProv ∨ c = .localRegulationMuni ∨
      c = .departmentalRule ∨ c = .localGovRuleProv ∨ c = .localGovRuleMuni
  | .localRegulationProv, c =>
      c = .localRegulationMuni ∨ c = .localGovRuleProv ∨ c = .localGovRuleMuni
  | .localRegulationMuni, c =>
      c = .localGovRuleMuni
  | .localGovRuleProv, c =>
      c = .localGovRuleMuni
  | .departmentalRule, _ => False
  | .localGovRuleMuni, _ => False
  | .judicialInterpretation, _ => False

/-- Theorem 1 (Irreflexivity of PRC Normative Hierarchy): No norm category outranks itself. -/
theorem categorySuperior_irrefl (c : NormCategory) : ¬ CategorySuperior c c := by
  cases c <;> simp [CategorySuperior]

/-- Theorem 2 (Transitivity of PRC Normative Hierarchy, Art. 98–100):
    `Lex Superior` defines a strict partial order (poset) across PRC norm categories. -/
theorem categorySuperior_trans {a b c : NormCategory}
    (hab : CategorySuperior a b) (hbc : CategorySuperior b c) :
    CategorySuperior a c := by
  cases a <;> cases b <;> cases c <;> simp [CategorySuperior] at hab hbc ⊢

/-- Theorem 3 (Asymmetry of PRC Normative Hierarchy):
    If `a` outranks `b`, `b` can never outrank `a`. -/
theorem categorySuperior_asymm {a b : NormCategory}
    (hab : CategorySuperior a b) : ¬ CategorySuperior b a := by
  intro hba
  exact categorySuperior_irrefl a (categorySuperior_trans hab hba)

/-- Theorem 4 (Antichain Theorem I — Local Regulation vs. Departmental Rule, 《立法法》第106条第1款第2项):
    Provincial local regulations and State Council departmental rules are mutually incomparable
    under `Lex Superior`, necessitating the two-stage State Council / NPCSC institutional ruling mechanism. -/
theorem localReg_deptRule_antichain :
    ¬ CategorySuperior .localRegulationProv .departmentalRule ∧
    ¬ CategorySuperior .departmentalRule .localRegulationProv := by
  simp [CategorySuperior]

/-- Theorem 5 (Antichain Theorem II — Departmental Rule vs. Local Government Rule, 《立法法》第101条、第106条第1款第3项):
    Departmental rules and local government rules possess co-equal hierarchical rank (incomparable under strict superiority). -/
theorem deptRule_localGovRule_antichain :
    ¬ CategorySuperior .departmentalRule .localGovRuleProv ∧
    ¬ CategorySuperior .localGovRuleProv .departmentalRule := by
  simp [CategorySuperior]

/-- Same-organ internal meta-rule 1: `Lex Specialis` (《立法法》第103条前半句:
    "同一机关制定的……特别规定与一般规定不一致的，适用特别规定"). -/
def LexSpecialis (n1 n2 : LegalNorm) : Prop :=
  n1.organ = n2.organ ∧ n1.category = n2.category ∧ StrictlyMoreSpecific n1.scope n2.scope

/-- Same-organ internal meta-rule 2: `Lex Posterior` (《立法法》第103条后半句:
    "同一机关制定的……新的规定与旧的规定不一致的，适用新的规定"). -/
def LexPosterior (n1 n2 : LegalNorm) : Prop :=
  n1.organ = n2.organ ∧ n1.category = n2.category ∧ n2.enactedAt < n1.enactedAt

/-- Naive union of `Lex Specialis` and `Lex Posterior` without meta-priority between them. -/
def NaiveInternalDominates (n1 n2 : LegalNorm) : Prop :=
  LexSpecialis n1 n2 ∨ LexPosterior n1 n2

/-- Theorem 6 (Cross-Conflict Indeterminacy / Asymmetry Failure — 《立法法》第105条、第106条第1款第1项形式化证明):
    There exist pairs of norms `(n_old_spec, n_new_gen)` enacted by the exact same organ (`npcStandingComm`)
    where `LexSpecialis` strictly selects `n_old_spec` while `LexPosterior` strictly selects `n_new_gen`.
    Consequently, `NaiveInternalDominates` fails asymmetry, proving mathematically why an external
    institutional adjudication operator (NPCSC under Art. 105(1) or State Council under Art. 105(2)) is required. -/
theorem new_general_old_special_cross_conflict :
    ∃ (nOldSpec nNewGen : LegalNorm),
      nOldSpec.organ = nNewGen.organ ∧
      nOldSpec.category = nNewGen.category ∧
      LexSpecialis nOldSpec nNewGen ∧
      LexPosterior nNewGen nOldSpec ∧
      (NaiveInternalDominates nOldSpec nNewGen ∧ NaiveInternalDominates nNewGen nOldSpec) := by
  let nOldSpec : LegalNorm := {
    id := 1
    title := "Prior Special Statutory Provision"
    organ := .npcStandingComm
    category := .nationalStatute
    enactedAt := 20150101
    scope := { branch := 1, specificityDepth := 2 }
  }
  let nNewGen : LegalNorm := {
    id := 2
    title := "Subsequent General Statutory Provision"
    organ := .npcStandingComm
    category := .nationalStatute
    enactedAt := 20200528
    scope := { branch := 1, specificityDepth := 1 }
  }
  refine ⟨nOldSpec, nNewGen, rfl, rfl, ?_, ?_, ?_⟩
  · simp [LexSpecialis, StrictlyMoreSpecific, nOldSpec, nNewGen]
  · simp [LexPosterior, nOldSpec, nNewGen]
  · constructor
    · left; simp [LexSpecialis, StrictlyMoreSpecific, nOldSpec, nNewGen]
    · right; simp [LexPosterior, nOldSpec, nNewGen]

/-- Institutional routing decision required by Articles 98–106 of the PRC Legislation Law. -/
inductive ConflictResolutionOutcome where
  | applyFirst                 -- First norm prevails deterministically
  | applySecond                -- Second norm prevails deterministically
  | referToNPCSC               -- 提请全国人大常委会裁决（第105条第1款、第106条第2款）
  | referToStateCouncil        -- 国务院裁决（第105条第2款、第106条第1款第3项）
  | stateCouncilOpinionOrNPCSC -- 国务院提出意见或提请全国人大常委会裁决（第106条第1款第2项）
  | referToEnactingOrgan       -- 由制定机关裁决（第106条第1款第1项）
  | unresolvedSameTimeSameSpec -- 同法同时同层级同特定度：体系内真矛盾（需教义学限缩或修法）
  deriving DecidableEq, Repr

/-- Theorem 7 (Intra-Codification Theorem — 同法典内部规范冲突定理):
    When two articles belong to the same codified statute enacted simultaneously (e.g., PRC Civil Code,
    adopted 2020-05-28, `n1.enactedAt = n2.enactedAt`), `LexPosterior` is vacuous (`¬ LexPosterior n1 n2`
    and `¬ LexPosterior n2 n1`). Thus consistency within a single code depends *exclusively* on
    strict domain specialization (`LexSpecialis`) or scope partitioning! -/
theorem intra_code_posterior_vacuous (n1 n2 : LegalNorm)
    (hSameTime : n1.enactedAt = n2.enactedAt) :
    ¬ LexPosterior n1 n2 ∧ ¬ LexPosterior n2 n1 := by
  constructor
  · intro ⟨_, _, hlt⟩
    rw [hSameTime] at hlt
    exact Nat.lt_irrefl _ hlt
  · intro ⟨_, _, hlt⟩
    rw [hSameTime] at hlt
    exact Nat.lt_irrefl _ hlt

end PRCLaw.LegislationLaw
