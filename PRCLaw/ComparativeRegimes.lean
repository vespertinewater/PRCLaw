/-
  PRCLaw/ComparativeRegimes.lean
  Parametric Order-Theoretic Generalization Across Global Recording and Secured-Transactions Archetypes:
  1. Pure-Race Notice Filing (UCC Article 9 / UNCITRAL Model Law / 3S-SLPA Stage 2)
  2. Common-Law Race-Notice Recording Statutes (First-in-Time Fallback vs. Strict Incomparability)
  3. Civilian Subjective Opposability (Franco-Japanese Civil Code Art. 177 / Pre-SPC-54 PRC Art. 403)
  跨法系担保与物权公示对抗模式的序论一般化不可能性与唯一严格弱序定理
-/

import PRCLaw.CivilCodeSecurity

namespace PRCLaw.ComparativeRegimes

open PRCLaw.CivilCodeSecurity

/-- Abstract comparative claim over a single asset across recording/filing jurisdictions. -/
structure CompClaim where
  id : ClaimantId
  contractTime : Timestamp      -- Creation / attachment timestamp
  pubTime : Option Timestamp    -- Filing, recording, or possessory delivery timestamp
  deriving DecidableEq, Repr

/-!
  =============================================================================
  1. General Epistemic-Objective Mixing Impossibility Theorem
     主观知情对抗与客观公示时间混同的一般不可能性定理
  =============================================================================
-/

/-- Theorem C1 (General Epistemic-Objective Mixing Impossibility Theorem):
    NO epistemic-indexed family of strict partial orders `R env` (irreflexive and transitive for each
    fixed epistemic notice graph `env`) over `CompClaim` can simultaneously satisfy:
    - (A1) Objective Time Priority among Publicized Claims: `t1 < t2 → R env x y`;
    - (A2) Bona Fide Publicized Beats Earlier Unpublicized: `env x.id y.id = false → R env x y`;
    - (A3) Earlier Unpublicized Opposes Mala Fide Publicized: `env x.id y.id = true → R env y x`. -/
theorem epistemic_objective_mixing_impossibility
    (R : EpistemicEnv → CompClaim → CompClaim → Prop)
    (hIrrefl : ∀ env x, ¬ R env x x)
    (hTrans : ∀ env x y z, R env x y → R env y z → R env x z)
    (hObjTime : ∀ env x y t1 t2, x.pubTime = some t1 → y.pubTime = some t2 → t1 < t2 → R env x y)
    (hBonaFide : ∀ env x y tPub, x.pubTime = some tPub → y.pubTime = none →
      y.contractTime < x.contractTime → env x.id y.id = false → R env x y)
    (hMalaFide : ∀ env x y tPub, x.pubTime = some tPub → y.pubTime = none →
      y.contractTime < x.contractTime → env x.id y.id = true → R env y x) :
    False := by
  let env : EpistemicEnv := fun x y => if x == 2 && y == 1 then true else false
  let cA : CompClaim := { id := 1, contractTime := 1, pubTime := none }
  let cB : CompClaim := { id := 2, contractTime := 2, pubTime := some 2 }
  let cC : CompClaim := { id := 3, contractTime := 3, pubTime := some 3 }
  have hAB : R env cA cB := hMalaFide env cB cA 2 rfl rfl (by decide) rfl
  have hBC : R env cB cC := hObjTime env cB cC 2 3 rfl rfl (by decide)
  have hCA : R env cC cA := hBonaFide env cC cA 3 rfl rfl (by decide) rfl
  exact hIrrefl env cA (hTrans env _ _ _ (hTrans env _ _ _ hAB hBC) hCA)

/-!
  =============================================================================
  2. Common-Law Race-Notice Recording Archetype Fails Strict Weak Ordering
     英美法“登记—善意双要件主义”（Race-Notice）无法构成严格弱序的二难定理
  =============================================================================
-/

/-- Variant B1: Common-Law Race-Notice with First-in-Time Baseline Fallback (`nemo dat` baseline). -/
def RaceNoticeWithFallback (env : EpistemicEnv) (x y : CompClaim) : Prop :=
  ( y.contractTime < x.contractTime ∧ env x.id y.id = false ∧
    match x.pubTime, y.pubTime with
    | some _, none     => True
    | some tx, some ty => tx < ty
    | none, _          => False ) ∨
  ( x.contractTime < y.contractTime ∧
    ¬ (env y.id x.id = false ∧
       match y.pubTime, x.pubTime with
       | some _, none     => True
       | some ty, some tx => ty < tx
       | none, _          => False) )

/-- Variant B2: Strict Race-Notice Without Fallback. -/
def StrictRaceNoticeNoFallback (env : EpistemicEnv) (x y : CompClaim) : Prop :=
  (∃ tx ty, x.pubTime = some tx ∧ y.pubTime = some ty ∧ tx < ty) ∨
  (x.pubTime.isSome = true ∧ y.pubTime = none ∧ env x.id y.id = false)

/-- Incomparability / indifference relation `x ~ y` induced by a strict relation `R`. -/
def Incomparable {α : Type} (R : α → α → Prop) (x y : α) : Prop :=
  ¬ R x y ∧ ¬ R y x

/-- Theorem C2 (The Race-Notice Strict-Weak-Order Dilemma):
    Common-Law Race-Notice fails to yield a Strict Weak Order under BOTH doctrinal variants:
    (1) With first-in-time baseline fallback, `(A_unrec, B_mal_rec, C_bf_rec)` forms a 3-cycle `A ≻ B ≻ C ≻ A`;
    (2) Without fallback, `A ~ B` are incomparable while `B ≻ C` and `C ≻ A`, violating negative transitivity. -/
theorem race_notice_dilemma :
    let env : EpistemicEnv := fun x y => if x == 2 && y == 1 then true else false
    let cA : CompClaim := { id := 1, contractTime := 1, pubTime := none }
    let cB : CompClaim := { id := 2, contractTime := 2, pubTime := some 2 }
    let cC : CompClaim := { id := 3, contractTime := 3, pubTime := some 3 }
    (RaceNoticeWithFallback env cA cB ∧
     RaceNoticeWithFallback env cB cC ∧
     RaceNoticeWithFallback env cC cA) ∧
    (Incomparable (StrictRaceNoticeNoFallback env) cA cB ∧
     StrictRaceNoticeNoFallback env cB cC ∧
     StrictRaceNoticeNoFallback env cC cA) := by
  dsimp
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold RaceNoticeWithFallback; right; simp
  · unfold RaceNoticeWithFallback; right; simp
  · unfold RaceNoticeWithFallback; left; simp
  · unfold Incomparable StrictRaceNoticeNoFallback; constructor <;> simp
  · unfold StrictRaceNoticeNoFallback; left; exact ⟨2, 3, rfl, rfl, by decide⟩
  · unfold StrictRaceNoticeNoFallback; right; simp

/-!
  =============================================================================
  3. Pure-Race Notice Filing Satisfies Strict Weak Ordering Universally
     纯粹客观公示竞先模式（Pure-Race / UCC Art. 9 / 3S-SLPA 第二阶）的严格弱序完备性
  =============================================================================
-/

def pureRaceKey (c : CompClaim) : Nat × Nat :=
  match c.pubTime with
  | some t => (0, t)
  | none   => (1, 0)

def PureRacePriority (x y : CompClaim) : Prop :=
  (pureRaceKey x).1 < (pureRaceKey y).1 ∨
  ((pureRaceKey x).1 = (pureRaceKey y).1 ∧ (pureRaceKey x).2 < (pureRaceKey y).2)

/-- Theorem C3: Pure-Race satisfies irreflexivity, transitivity, and negative transitivity across all claims. -/
theorem pure_race_strict_weak_order :
    (∀ x, ¬ PureRacePriority x x) ∧
    (∀ x y z, PureRacePriority x y → PureRacePriority y z → PureRacePriority x z) ∧
    (∀ x y z, ¬ PureRacePriority x y → ¬ PureRacePriority y z → ¬ PureRacePriority x z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; unfold PureRacePriority; omega
  · intro x y z hxy hyz; unfold PureRacePriority at hxy hyz ⊢; omega
  · intro x y z hnxy hnyz; unfold PureRacePriority at hnxy hnyz ⊢; omega

end PRCLaw.ComparativeRegimes
