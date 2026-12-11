# PRCLaw: Machine-Checked Jurisprudence for Codified Priority Statutes in Lean 4
# 中国成文法规范体系与比较担保顺位制度的 Lean 4 交互式定理证明

**Author / 作者**: **Chenhao Ke (柯晨皓)** — Sun Yat-sen University, Shenzhen Campus (中山大学深圳校区)  
**E-mail**: `kechh6@mail2.sysu.edu.cn` · **ORCID**: [0009-0007-6829-549X](https://orcid.org/0009-0007-6829-549X)  
**Toolchain**: Lean 4 (`leanprover/lean4:v4.36.0`) · **Scale**: **2,591 LOC · 91 Theorems · 91 Definitions/Types**  
**Verification Status**: 100% Kernel-Checked · Zero `sorry` · Zero Custom Axioms · Zero External Dependencies

---

This repository contains **`PRCLaw`**, a self-contained Lean 4 mechanization of Chinese statutory conflict meta-rules (*PRC Legislation Law*, 2023 Amendment, Arts. 98–106 & 119), movable and functional security priority rules (*PRC Civil Code*, 2020, Arts. 395–396, 403–404, 409(1), 414–416, 429, 447, 456, 641, 745; *SPC Security System Interpretation*, Fa Shi [2020] No. 28, Arts. 54, 56–57), and comparative global priority recording archetypes (Pure-Race, Common-Law Race-Notice, and hybrid Franco-Japanese / functional systems), accompanied by complete publication packages for **ICAIL 2027** (ACM `sigconf`), **Springer Nature *Artificial Intelligence and Law***, and **《交大法学》 (*SJTU Law Review*)**.

## 1. Repository Structure / 项目目录结构

- **`PRCLaw/LegislationLaw.lean`** *(189 LOC, 7 theorems)* — Macro-level poset algebra of the *PRC Legislation Law* (2023 Amendment):
  - Strict partial order of constitutional/statutory norm hierarchy (`categorySuperior_irrefl`, `categorySuperior_trans`, `categorySuperior_asymm`).
  - Institutional antichain theorems (`localReg_deptRule_antichain`, `deptRule_localGovRule_antichain`) explaining dual State Council / NPCSC referral mechanisms (Art. 106).
  - Cross-conflict asymmetry failure (`new_general_old_special_cross_conflict`) and intra-codification vacuity of *lex posterior* (`intra_code_posterior_vacuous`).
- **`PRCLaw/CivilCodeSecurity.lean`** *(237 LOC, 1 theorem, 24 defs/types)* — Micro-level ontology of PRC movable and functional securities, possession attachment validity guard (`isValidSecurityBool`, `IsValidSecurity`, dependent refinement subtype `ValidSecurityClaim`), Art. 416 PMSI 10-day grace-period super-priority (`perfectedPMSI_implies_valid`), Art. 404 / SPC Art. 56 BIOCB exclusions, and six standalone clause-level priority predicates.
- **`PRCLaw/ConflictsAndParadoxes.lean`** *(513 LOC, 18 theorems)* — Machine-checked proofs of six structural statutory pathologies and two universal impossibility theorems:
  - **Pathologies I & II**: Direct clash between literal Art. 403 and Art. 414(1)(2) (`pathology1_art403_art414_contradiction`), and 3-party Condorcet–Gilmore circularity under good-faith-conditioned filing (`pathology2_subjective_mortgage_3cycle`).
  - **Pathology III**: Discovery of the Art. 415 / SPC Art. 54 possessory-pledge gap and the **Universal Acyclicity Necessity Theorem** (`art415_acyclic_closure_forbids_unreg_over_pledge`), proving that *no* strict partial order extending Arts. 414 and 415 can rank an unregistered chattel mortgage ahead of a delivered pledge.
  - **Pathologies IVa, IVb & V**: Dual-PMSI mutual priority deadlock (`pathology4_dual_pmsi_mutual_priority`), Art. 415 vs. Art. 416 10-day grace-window pledge collision (`pathology4b_art415_art416_pmsi_pledge_conflict`), same-granule timestamp tie gap (`pathology5_simultaneous_timestamp_gap`), and the **Arbitrary-$k$ Cycle Economic Liquidation Impossibility Theorem** (`k_cycle_waterfall_impossibility`, for all $k \ge 1$).
- **`PRCLaw/VerifiedRepair.lean`** *(1,405 LOC, 62 theorems)* — Constructive resolution via **3S-SLPA (Three-Stage Separation & Stratified Lexicographic Priority Algebra)**:
  - **Stage 1**: Pre-transfer *in rem* encumbrance survival filter (`stage1_post_transfer_registrable_does_not_survive`, `stage1_biocb_extinguishes_registered_mortgage`, `stage1_spc56_equipment_preserves_prior_registered_mortgage`).
  - **Stage 2**: $\mathbb{N}^3$ objective lexicographic ranking (`slpa_no_k_cycle`, `slpa_trichotomy`, `slpa_valid_outranks_invalid`, `slpa_fidelity_*`) and end-to-end $n$-claim certified integer waterfall (`executeSLPAWaterfall_soundness`, `CertifiedWaterfallAllocation`, `runCertifiedSLPAWaterfall`).
  - **Stage 3**: *Civil Code* Art. 409(1) $n$-creditor contractual rank subordination carve-out operator (`applyArt409Subordination`, `art409_n_creditor_non_adverse`, `art409_n_creditor_soundness`).
- **`PRCLaw/ComparativeRegimes.lean`** *(135 LOC, 3 theorems)* — Comparative order-theoretic generalization across global recording archetypes:
  - **Theorem C1** (`epistemic_objective_mixing_impossibility`): Universal impossibility of mixing objective inter-registrant publicity timing with bad-faith subordination to unrecorded claims.
  - **Theorem C2** (`race_notice_dilemma`): Common-Law Race-Notice recording statutes fail Strict Weak Ordering under both first-in-time fallback and no-fallback strict ordering.
  - **Theorem C3** (`pure_race_strict_weak_order`): Pure-Race notice-filing satisfies all strict weak order axioms unconditionally.
- **`Main.lean`** *(107 LOC)* — Executable computational adjudication benchmark suite (`lake exe prclaw_demo`) across seven canonical litigation scenarios (Scenarios 1–7).
- **`papers/`** — Complete conference and bilingual journal manuscripts (real-name editions + double-blind submission packages):
  - `papers/icail2027_paper_blind.pdf` (Double-Blind Review Submission, 9 pp.) · `papers/icail2027_paper.pdf` (Named Camera-Ready / Preprint Edition, 9 pp.) — **ICAIL 2027** (ACM `acmart` `sigconf`, $\le 10$ pp. incl. references).
  - `papers/english_paper.pdf` (Full Named Edition) · `papers/english_paper_blind.pdf` (Blinded Review Manuscript) · `papers/english_title_page.pdf` (Separate Title Page) — **Springer Nature *Artificial Intelligence and Law*** (`spbasic` Author-Year).
  - `papers/chinese_paper.pdf` (实名完整版) · `papers/chinese_paper_blind.pdf` (双盲匿名审稿正文) · `papers/chinese_title_page.pdf` (独立作者信息页) — **《交大法学》 (*SJTU Law Review*)**.

## 2. Build & Reproduction / 编译与复现命令

```bash
# 1. Verify all 91 Lean 4 theorems in the trusted kernel (0 sorry, 0 custom axioms)
lake build

# 2. Run the executable computational adjudication & waterfall benchmark suite (Scenarios 1–7)
lake exe prclaw_demo
```

## 3. License

Released under the [MIT License](LICENSE).
