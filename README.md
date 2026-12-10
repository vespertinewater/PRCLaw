# PRCLaw: Machine-Checked Jurisprudence for Codified Chinese Law in Lean 4
# 中国成文法规范体系的 Lean 4 交互式定理证明（《立法法》与《民法典》动产担保体系）

**Author / 作者**: **Chenhao Ke (柯晨皓)** — Sun Yat-sen University, Shenzhen Campus (中山大学深圳校区)  
**E-mail**: `kechh6@mail2.sysu.edu.cn` · **ORCID**: [0009-0007-6829-549X](https://orcid.org/0009-0007-6829-549X)  
**Toolchain**: Lean 4 (`leanprover/lean4:v4.36.0`) · **Verification Status**: 100% Kernel-Checked, Zero `sorry`, Zero Custom Axioms

---

This repository contains **`PRCLaw`**, a self-contained dependent-type formalization of Chinese statutory conflict meta-rules (*PRC Legislation Law*, 2023 Amendment, Arts. 98–106 & 119) and movable/functional security priority rules (*PRC Civil Code*, 2020, Arts. 395–396, 403–404, 409(1), 414–416, 429, 447, 456, 641, 745; *SPC Security System Interpretation*, Fa Shi [2020] No. 28, Arts. 54, 56–57) in **Lean 4**, together with bilingual academic manuscripts formatted for **《交大法学》 (*SJTU Law Review*)** and **Springer Nature *Artificial Intelligence and Law***.

## 1. Repository Structure / 项目目录结构

- **`PRCLaw/LegislationLaw.lean`** — Macro-level poset algebra of the *PRC Legislation Law* (2023 Amendment):
  - Strict partial order of constitutional/statutory norm hierarchy (`categorySuperior_irrefl`, `categorySuperior_trans`, `categorySuperior_asymm`).
  - Institutional antichain theorems (`localReg_deptRule_antichain`, `deptRule_localGovRule_antichain`) explaining dual State Council / NPCSC referral mechanisms (Art. 106).
  - Cross-conflict asymmetry failure (`new_general_old_special_cross_conflict`) and intra-codification vacuity of *lex posterior* (`intra_code_posterior_vacuous`).
- **`PRCLaw/CivilCodeSecurity.lean`** — Micro-level dependent-type ontology of PRC movable and functional securities (typical/floating chattel mortgages, retention of title, financial leases, chattel pledges, possessory liens, Art. 416 PMSI 10-day grace-period super-priority, and Art. 404 / SPC Art. 56 BIOCB exclusions).
- **`PRCLaw/ConflictsAndParadoxes.lean`** — Machine-checked proofs of five structural statutory pathologies and two general impossibility theorems:
  - **Pathology I & II**: Direct clash between literal Art. 403 and Art. 414(1)(2) (`pathology1_art403_art414_contradiction`), and 3-party Condorcet–Gilmore circularity under good-faith-conditioned filing (`pathology2_subjective_mortgage_3cycle`).
  - **Pathology III**: Discovery of the Art. 415 / SPC Art. 54 possessory-pledge gap and the **Universal Acyclicity Necessity Theorem** (`art415_acyclic_closure_forbids_unreg_over_pledge`), proving that *no* strict partial order extending Arts. 414 and 415 can rank an unregistered chattel mortgage ahead of a delivered pledge.
  - **Pathology IV & V**: Dual-PMSI mutual priority deadlock (`pathology4_dual_pmsi_mutual_priority`), same-granule timestamp tie gap (`pathology5_simultaneous_timestamp_gap`), and the **Economic Liquidation Impossibility Theorem** (`cycle_waterfall_impossibility`).
- **`PRCLaw/VerifiedRepair.lean`** — Constructive resolution via **3S-SLPA (Three-Stage Separation & Stratified Lexicographic Priority Algebra)**:
  - **Stage 1**: *In rem* encumbrance survival filter (`stage1_biocb_extinguishes_registered_mortgage`, `stage1_spc56_equipment_preserves_prior_registered_mortgage`).
  - **Stage 2**: $\mathbb{N}^3$ objective lexicographic waterfall (`slpa_no_k_cycle`, `slpa_trichotomy`, `slpa_fidelity_*`, `waterfall_two_tier_conservation`, `waterfall_two_tier_strict_priority`).
  - **Stage 3**: *Civil Code* Art. 409(1) contractual rank subordination carve-out algebra (`naive_subordination_flip_induces_3cycle`, `art409_carveout_soundness`).
- **`Main.lean`** — Executable computational adjudication benchmark suite (`lake exe prclaw_demo`) across six canonical litigation scenarios (Scenarios 1–6).
- **`papers/`** — Complete bilingual journal manuscripts (real-name editions + double-blind submission packages):
  - `papers/chinese_paper.pdf` (实名完整版) · `papers/chinese_paper_blind.pdf` (双盲匿名审稿正文) · `papers/chinese_title_page.pdf` (独立作者信息页) — **《交大法学》 (*SJTU Law Review*)** format.
  - `papers/english_paper.pdf` (Full Named Edition) · `papers/english_paper_blind.pdf` (Blinded Review Manuscript) · `papers/english_title_page.pdf` (Separate Title Page) — **Springer Nature *Artificial Intelligence and Law*** (`spbasic` Author-Year) format.

## 2. Build & Reproduction / 编译与复现命令

```bash
# 1. Verify all Lean 4 proofs in the trusted kernel (0 sorry, 0 custom axioms)
lake build

# 2. Run the executable computational adjudication & waterfall benchmark suite (Scenarios 1–6)
lake exe prclaw_demo
```

## 3. License

Released under the [MIT License](LICENSE).
