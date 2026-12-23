import FourColor.FourColorTheorem
import FourColor.Present
import FourColor.TheQuizTreeGen

/-!
# One Boolean that implies the Four Colour Theorem

The development rests on two computations: the reducibility of a list of
configurations, and seven presentation scripts.  Here both are collected in a
single Boolean function of their data, `fullCheck`, and
`fourColorTheorem_of_fullCheck` says that the theorem follows as soon as that
function returns `true` for some configurations and scripts, whatever they are.
The data is therefore not trusted, and does not occur in any statement.
-/

namespace FourColor

/-! ### Presentation scripts as data -/

/-- A presentation script: the four steps of `FourColor.Present`, as a tree. -/
inductive Script where
  /-- Split the range at spoke, hat or fan `i` number `j` at `k`. -/
  | split (i : SubpartLoc) (j k : ℕ) (lo : Bool) (l r : Script)
  /-- Similar to the `n`-th case settled so far, counting from the last. -/
  | similar (n j : ℕ) (mir : Bool)
  /-- Closed by the reducibility test. -/
  | reducible
  /-- Closed by discharging. -/
  | hubcap (hc : Hubcap)

/-- The part rotated, and first reflected if asked. -/
def similarPart (j : ℕ) (mir : Bool) (p : Part) : Part :=
  Part.rot j (if mir then p.mirror else p)

/-- One `Similar to` step. -/
def checkSimilar (j : ℕ) (mir : Bool) (ps p : Part) : Bool :=
  decide (j ≤ p.size) && decide (ps.size = (similarPart j mir p).size) &&
    decide ((similarPart j mir p).cmp ps = .subset)

/-- One `Hubcap` step. -/
def checkHubcap (redp : Part → Bool) (hc : Hubcap) (p : Part) : Bool :=
  decide (2 ≤ p.size) && hubcapCover p.size hc &&
    hubcapFit redp (druleFork Part.conversePart p.size) p hc

/-- The part assumed settled after the first half of a split. -/
def splitGoal (i : SubpartLoc) (j k : ℕ) (lo : Bool) (p₀ p : Part) : Part :=
  if Part.GoodSplit i j k p₀ then Part.splitPart i j k lo p₀ else Part.splitPart i j k lo p

/-- Runs a script on the goal `p` inside `p₀`, where `ctx` are the parts settled so far. -/
def checkScript (redp : Part → Bool) : Script → List Part → Part → Part → Bool
  | .split i j k lo l r, ctx, p₀, p =>
      decide (Part.GoodSplit i j k p) &&
        checkScript redp l ctx (splitGoal i j k lo p₀ p) (Part.splitPart i j k lo p) &&
        checkScript redp r (splitGoal i j k lo p₀ p :: ctx) p₀ (Part.splitPart i j k (!lo) p)
  | .similar n j mir, ctx, _, p =>
      match ctx[n]? with
      | some ps => checkSimilar j mir ps p
      | none => false
  | .reducible, _, _, p => redp p
  | .hubcap hc, _, _, p => checkHubcap redp hc p

theorem checkScript_sound {redp : Part → Bool} (hred : RedpartSound redp) :
    ∀ (s : Script) (ctx : List Part) (p₀ p : Part), (∀ q ∈ ctx, Successful q) →
      checkScript redp s ctx p₀ p = true → SucceedsIn p₀ p
  | .split i j k lo l r, ctx, p₀, p, hctx, h => by
      rw [checkScript, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hg, hl⟩, hr⟩ := h
      refine succeed_by_split i j k lo hg (checkScript_sound hred l ctx _ _ hctx hl) ?_
      intro hs
      refine checkScript_sound hred r _ _ _ ?_ hr
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hs
      · exact hctx q hq
  | .similar n j mir, ctx, p₀, p, hctx, h => by
      rw [checkScript] at h
      cases hn : ctx[n]? with
      | none => rw [hn] at h; exact absurd h (by simp)
      | some ps =>
        rw [hn] at h
        simp only [checkSimilar, Bool.and_eq_true, decide_eq_true_eq] at h
        exact succeed_by_similarity j mir (hctx ps (List.mem_of_getElem? hn)) h.1.1 h.1.2 h.2
  | .reducible, _, _, _, _, h => succeed_by_reducibility hred h
  | .hubcap hc, _, _, p, _, h => by
      rw [checkScript, checkHubcap, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact succeed_by_hubcap hred hc h.1.1 h.1.2 h.2

/-- Runs the presentation script of one hub arity. -/
def checkArity (redp : Part → Bool) (n : ℕ) (s : Script) : Bool :=
  checkScript redp s [] (Part.free n) (Part.free n)

theorem excludedArity_of_check {redp : Part → Bool} (n : ℕ) (s : Script)
    (h : checkArity redp n s = true) : ExcludedArity (RedpartSound redp) n :=
  exclude_arity n fun hred => checkScript_sound hred s [] _ _ (by simp) h

/-! ### Everything -/

/-- At most five source rules apply at a hub of arity `n`. -/
def checkRules (redp : Part → Bool) (n : ℕ) : Bool :=
  checkDbound1 redp (druleFork Part.conversePart n) (Part.free n) 5

/-- The discharging half: the rules, and one script for each arity from five to eleven. -/
def checkDischarge (redp : Part → Bool) (s5 s6 s7 s8 s9 s10 s11 : Script) : Bool :=
  (checkRules redp 5 && checkRules redp 6 && checkRules redp 7 && checkRules redp 8) &&
  (checkArity redp 5 s5 && checkArity redp 6 s6 && checkArity redp 7 s7 &&
    checkArity redp 8 s8 && checkArity redp 9 s9 && checkArity redp 10 s10 &&
    checkArity redp 11 s11)

/-- **The whole computation.** -/
def fullCheck (cycles : ℕ) (cfs : List Config) (s5 s6 s7 s8 s9 s10 s11 : Script) : Bool :=
  cfs.all (checkReducibleNum cycles) &&
    checkDischarge (redpart (cfquizTree cfs)) s5 s6 s7 s8 s9 s10 s11

/-- **The Four Colour Theorem follows from one `true`.** -/
theorem fourColorTheorem_of_fullCheck {cycles : ℕ} {cfs : List Config}
    {s5 s6 s7 s8 s9 s10 s11 : Script}
    (h : fullCheck cycles cfs s5 s6 s7 s8 s9 s10 s11 = true) : FourColorTheorem := by
  simp only [fullCheck, checkDischarge, Bool.and_eq_true] at h
  obtain ⟨hcf, ⟨⟨⟨r5, r6⟩, r7⟩, r8⟩, ⟨⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  have hall : ∀ cf ∈ cfs, CfReducible cf := fun cf hm =>
    check_reducible_valid_num (List.all_eq_true.mp hcf cf hm)
  have hred : RedpartSound (redpart (cfquizTree cfs)) := redpartSound_cfquizTree hall
  exact fourColorTheorem_of_unavoidability fun H =>
    Hypermap.not_minimalCounterExample_gen (G := H) hred r5 r6 r7 r8
      (excludedArity_of_check 5 _ h5) (excludedArity_of_check 6 _ h6)
      (excludedArity_of_check 7 _ h7) (excludedArity_of_check 8 _ h8)
      (excludedArity_of_check 9 _ h9) (excludedArity_of_check 10 _ h10)
      (excludedArity_of_check 11 _ h11)

end FourColor
