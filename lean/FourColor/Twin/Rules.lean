import FourColor.Twin.Search

/-!
# The discharging rules, the bounds and the scripts

The last functions of the Rattle program, up to the whole check, which implies the theorem.
-/

set_option linter.unusedSimpArgs false

namespace FourColor.Twin

/-! ### The rules -/

def digits (n : ℕ) : Range := ⟨n / 10, n % 10⟩
def plain (s h : ℕ) : Sector := .plain (digits s) (digits h)
def six (h a : ℕ) : Sector := .six (digits h) (digits a)
def seven (h a b : ℕ) : Sector := .seven (digits h) (digits a) (digits b)

def rules1 : List Sectors :=
  [
   [plain 59 59, plain 59 59, plain 69 59, plain 59 59, plain 59 59],
   [plain 59 59, plain 59 59, plain 69 59, plain 59 59, plain 59 59],
   [plain 59 59, plain 55 59, plain 79 59, plain 59 59, plain 59 59],
   [plain 59 59, plain 55 59, plain 79 59, plain 59 59, plain 59 59, plain 59 59],
   [plain 55 59, plain 56 59, plain 69 59, plain 59 59, plain 59 59],
   [plain 55 59, plain 56 59, plain 69 59, plain 59 59, plain 59 59, plain 59 59],
   [plain 56 59, plain 55 55, plain 69 59, plain 59 59, plain 59 59, plain 59 59],
   [plain 56 59, plain 66 55, plain 69 59, plain 59 59, plain 59 59, plain 59 59],
   [plain 66 59, six 56 55, plain 69 59, plain 59 59, plain 59 59, plain 59 59],
   [plain 66 59, plain 55 56, plain 79 55, plain 59 59, plain 59 59, plain 59 59]
  ]

def rules2 : List Sectors :=
  [
   [plain 66 59, six 66 56, plain 79 55, plain 59 59, plain 59 59, plain 59 59],
   [plain 55 59, plain 56 59, plain 79 59, plain 59 59, plain 59 59, plain 59 59, plain 59 59],
   [plain 56 59, plain 56 59, plain 79 59, plain 59 59, plain 59 59, plain 59 59, plain 55 59],
   [plain 55 59, plain 55 59, plain 79 59, plain 55 59, plain 69 59, plain 59 59, plain 59 59],
   [plain 55 59, plain 55 59, plain 79 59, plain 55 59, plain 55 59, plain 59 59, plain 59 59],
   [plain 66 59, plain 55 55, plain 79 59, plain 55 59, plain 69 59, plain 59 59, plain 59 59],
   [plain 55 59, plain 55 55, plain 79 59, plain 55 59, plain 55 55, plain 59 59, plain 59 59],
   [plain 66 59, plain 55 55, plain 89 55, plain 55 59, plain 55 59, plain 59 59, plain 59 59],
   [plain 55 59, plain 66 55, plain 79 59, plain 55 59, plain 59 59, plain 59 59, plain 59 59],
   [plain 55 59, plain 66 59, plain 79 59, plain 55 59, plain 79 59, plain 55 59, plain 66 59]
  ]

def rules3 : List Sectors :=
  [
   [plain 66 59, plain 66 59, plain 79 59, plain 55 59, plain 55 59, plain 55 59, plain 66 59],
   [plain 55 59, plain 66 66, plain 79 59, plain 55 59, plain 55 59, plain 79 59, plain 55 59],
   [plain 66 59, plain 55 55, plain 77 55, plain 69 59, plain 59 59, plain 59 59, plain 55 59],
   [plain 66 59, plain 69 59, plain 89 59, plain 55 55, plain 66 55, plain 55 59, plain 66 59],
   [plain 55 59, plain 66 59, plain 79 59, plain 66 59, plain 66 59, plain 55 59, plain 55 59],
   [plain 56 59, plain 66 59, plain 77 55, plain 69 59, plain 59 59, plain 55 59, plain 55 59],
   [plain 55 59, plain 66 59, plain 77 55, plain 69 59, plain 59 59, plain 55 59, plain 66 59],
   [plain 55 59, plain 77 55, plain 79 59, plain 55 59, plain 59 59, plain 59 59, plain 59 59],
   [plain 55 59, plain 55 59, plain 77 55, plain 79 59, plain 66 59, plain 66 59, plain 55 59],
   [plain 55 59, plain 55 59, plain 79 59, seven 59 59 55, plain 55 66, plain 55 59, plain 59 59]
  ]

def rules4 : List Sectors :=
  [
   [plain 66 59, plain 66 59, plain 77 55, plain 79 59, plain 55 59, plain 55 59, plain 66 59],
   [plain 79 59, plain 66 59, seven 66 55 69, plain 77 59, plain 56 55, plain 59 59, plain 59 59],
   [plain 55 59, plain 55 59, plain 79 59, plain 55 59, plain 55 59, plain 59 59, plain 59 59, plain 55 59],
   [plain 55 59, plain 55 55, plain 79 59, plain 55 59, plain 59 59, plain 59 59, plain 55 59, plain 55 59],
   [plain 55 59, plain 55 59, plain 79 59, plain 55 59, plain 66 55, plain 55 59, plain 59 59, plain 59 59],
   [plain 55 59, plain 55 55, plain 79 59, plain 55 59, plain 55 69, plain 69 59, plain 59 59, plain 69 59],
   [plain 55 59, plain 55 55, plain 79 59, plain 55 59, plain 55 55, plain 69 59, plain 59 59, plain 69 59],
   [plain 55 59, plain 66 59, plain 77 55, plain 79 59, plain 66 59, plain 55 59, plain 55 59, plain 55 59]
  ]

def baseRules : List Sectors := rules1 ++ (rules2 ++ (rules3 ++ rules4))

def backOne (p : Sectors) : Sectors := rotated (p.length - 1) p

def reflected (p : Sectors) : Sectors := backOne (backOne (backOne (backOne (backOne (mirrored p)))))

def withReflections : List Sectors → List Sectors
  | [] => []
  | p :: r =>
      bif isSubset (compare p (reflected p)) then p :: withReflections r
      else reflected p :: p :: withReflections r

def allRules : List Sectors := withReflections baseRules

def isAny (r : Range) : Bool := eqb r.low 5 && eqb r.high 9
def isExactly (n : ℕ) (r : Range) : Bool := eqb r.low n && eqb r.high n
def bare (s : Range) : Sector := .plain s any

def converse2 : Sector → Range → Sector
  | .plain s _, f =>
      bif isAny f then bare s
      else bif isExactly 5 s then .plain s f
      else bif isExactly 6 s then .six any f
      else bif isExactly 7 s then .seven any any f else nothing
  | .six _ a, f => .six a f
  | .seven _ a b, f => .seven a b f
  | .eight _ _ _ _, _ => nothing

def converse3 : Sectors → Range → Sector
  | [], h => .plain (exactly 5) h
  | _ :: [], h => .plain (exactly 6) h
  | x :: y :: [], h =>
      bif isAny (spoke x) && isAny (spoke y) then .plain (exactly 7) h else .seven h (spoke x) (spoke y)
  | x :: y :: z :: _, h => .eight h (spoke x) (spoke y) (spoke z)

def converse4 : Range → Sector → Sector
  | h, .plain s f =>
      bif isAny f || isExactly 5 s then .plain s h
      else bif isExactly 6 s then .six h f
      else bif isExactly 7 s then .seven h f any else nothing
  | h, .six a _ => .six h a
  | h, .seven a b _ => .seven h a b
  | _, .eight _ _ _ _ => nothing

def lastHat : Sector → Range
  | .plain s f => bif isExactly 5 s then f else any
  | .six _ a => a
  | .seven _ _ b => b
  | .eight _ _ _ _ => any

def converse5 : Sector → Range → Sectors
  | .plain _ s, h => [.plain s h]
  | .six _ _, _ => []
  | .seven s a b, h => [.plain s h, bare a, bare b]
  | .eight _ _ _ _, _ => []

def converse (p : Sectors) : Sectors :=
  bare (hat (sectorAt p 3)) :: converse2 (sectorAt p 3) (hat (sectorAt p 4)) ::
    converse3 (p.drop 5) (spoke (sectorAt p 4)) :: converse4 (spoke (sectorAt p 0)) (sectorAt p 1) ::
    converse5 (sectorAt p 2) (lastHat (sectorAt p 1))

def reaches (p : Sectors) (n : ℕ) : Bool :=
  leb (spoke (sectorAt p 2)).low n && (leb n (spoke (sectorAt p 2)).high || eqb (spoke (sectorAt p 2)).high 9)

def sources : ℕ → List Sectors → List Sectors
  | _, [] => []
  | n, p :: r => bif eqb p.length n then p :: sources n r else sources n r

def targets : ℕ → List Sectors → List Sectors
  | _, [] => []
  | n, p :: r => bif reaches p n then converse p :: targets n r else targets n r

structure Rules where
  source : List Sectors
  target : List Sectors

def rules (n : ℕ) : Rules := ⟨sources n allRules, targets n allRules⟩

theorem baseRules_of : baseRules = baseDrules.map ofPart := rfl

theorem size_rot (n : ℕ) (p : Part) : (p.rot n).size = p.size := by
  rw [← length_of, ← rotated_of, ← length_of]; simp [rotated]; omega

theorem reflected_of (p : Part) : reflected (ofPart p) = ofPart (reflectDrule p) := by
  have h : ∀ q : Part, backOne (ofPart q) = ofPart (q.rot (q.size - 1)) := fun q => by
    rw [backOne, length_of, rotated_of]
  have hm : p.mirror.size = p.size := by
    rw [Part.mirror, Part.size_mirrorRec]; rfl
  simp only [reflected, mirrored_of, h, size_rot, hm, reflectDrule, Function.iterate_succ, Function.iterate_zero, Function.comp, id]

theorem withReflections_of (l : List Part) : withReflections (l.map ofPart) = (symmetrizeDrules l).map ofPart := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map, withReflections, reflected_of, compare_of, isSubset_of, ih, symmetrizeDrules, cond_eq_ite,
      decide_eq_true_eq]
    split <;> rfl

theorem allRules_of : allRules = theDrules.map ofPart := by
  rw [allRules, baseRules_of, withReflections_of]; rfl

/-- The converse of each rule is the original one. -/
theorem converse_of : ∀ p ∈ theDrules,
    converse (ofPart p) = ofPart (Part.conversePart p).2 ∧
      spoke (sectorAt (ofPart p) 2) = ofRange (Part.conversePart p).1 := by
  have h : (theDrules.map fun p => (converse (ofPart p), spoke (sectorAt (ofPart p) 2))) =
      theDrules.map fun p => (ofPart (Part.conversePart p).2, ofRange (Part.conversePart p).1) := by rfl
  intro p hp
  have := List.map_inj_left.mp h p hp
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem sources_of (n : ℕ) (l : List Part) : sources n (l.map ofPart) = (pickSourceDrules n l).map ofPart := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map, sources, ih, length_of, eqb_eq, pickSourceDrules, List.filter]
    cases decide (p.size = n) <;> rfl

theorem targets_of (n : ℕ) (l : List Part) (hl : ∀ p ∈ l, p ∈ theDrules) :
    targets n (l.map ofPart) = (pickTargetDrules Part.conversePart n l).map ofPart := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨h1, h2⟩ := converse_of p (hl p List.mem_cons_self)
    have e : reaches (ofPart p) n = decide ((Part.conversePart p).1.Mem n) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [reaches, h2, PRange.Mem, ofRange]
    simp only [List.map, targets, ih fun q hq => hl q (List.mem_cons_of_mem _ hq), h1, e, pickTargetDrules, cond_eq_ite,
      decide_eq_true_eq]
    split <;> rfl

theorem rules_of (n : ℕ) : rules n =
    ⟨(druleFork Part.conversePart n).source.map ofPart, (druleFork Part.conversePart n).target.map ofPart⟩ := by
  rw [rules, allRules_of, sources_of, targets_of n _ fun _ h => h]; rfl

/-! ### Bounds -/

def forced : Sectors → List Sectors → ℕ
  | _, [] => 0
  | p, r :: rs => (bif isSubset (compare p r) then 1 else 0) + forced p rs

def isOpen : Relation → Bool
  | .disjoint => false
  | .straddle => true
  | .subset => false

def undecided : Sectors → List Sectors → List Sectors
  | _, [] => []
  | p, r :: rs => undecided p rs ++ (bif isOpen (compare p r) then [r] else [])

theorem sort_of (p : Part) (l acc : List Part) (n : ℕ) :
    (sortDrulesRec p n acc l).nbForced = n + forced (ofPart p) (l.map ofPart) ∧
      (sortDrulesRec p n acc l).straddling.map ofPart = undecided (ofPart p) (l.map ofPart) ++ acc.map ofPart := by
  induction l generalizing acc n with
  | nil => exact ⟨rfl, rfl⟩
  | cons r l ih =>
    simp only [List.map, forced, undecided, compare_of, sortDrulesRec]
    cases p.cmp r
    · exact ⟨by rw [(ih acc n).1]; simp [ofRel, isSubset], by rw [(ih acc n).2]; simp [ofRel, isOpen]⟩
    · exact ⟨by rw [(ih (r :: acc) n).1]; simp [ofRel, isSubset], by rw [(ih (r :: acc) n).2]; simp [ofRel, isOpen]⟩
    · exact ⟨by rw [(ih acc (n + 1)).1]; simp [ofRel, isSubset]; omega, by rw [(ih acc (n + 1)).2]; simp [ofRel, isOpen]⟩

theorem forced_of (p : Part) (l : List Part) : forced (ofPart p) (l.map ofPart) = (sortDrules p l).nbForced := by
  rw [sortDrules, (sort_of p l [] 0).1, Nat.zero_add]

theorem undecided_of (p : Part) (l : List Part) :
    undecided (ofPart p) (l.map ofPart) = (sortDrules p l).straddling.map ofPart := by
  rw [sortDrules, (sort_of p l [] 0).2]; simp

def atMostAfter (t : Table) (rest : Sectors → List Sectors → ℕ → Bool) (p : Sectors) (rs : List Sectors) (bound : ℕ) :
    Bool :=
  bif leb bound (forced p rs) then isReduciblePart t p else rest p (undecided p rs) (bound - forced p rs - 1)

def atMost : Table → ℕ → Sectors → List Sectors → ℕ → Bool
  | _, 0, _, _, _ => false
  | _, _ + 1, _, [], _ => true
  | t, fuel + 1, p, r :: rs, bound =>
      ltb rs.length bound || (atMostAfter t (atMost t fuel) (meet p r) rs bound && atMost t fuel p rs bound)

def sourceAtMost (t : Table) (r : Rules) (p : Sectors) (bound : ℕ) : Bool :=
  atMost t (r.source.length + 1) p r.source bound

def keep : Relation → Sectors → Option (List Sectors) → Option (List Sectors)
  | .disjoint, _, kept => kept
  | .subset, _, _ => none
  | .straddle, _, none => none
  | .straddle, r, some kept => some (r :: kept)

def prune : Sectors → List Sectors → Option (List Sectors)
  | _, [] => some []
  | p, r :: rs => keep (compare p r) r (prune p rs)

abbrev OneSide := Sectors → List Sectors → List Sectors → List Sectors → ℕ → Bool

def oneSideAfter : Table → OneSide → Sectors → List Sectors → List Sectors → Option (List Sectors) → ℕ → Bool
  | _, _, _, _, _, none, _ => true
  | t, rest, p, target, source, some excluded, bound =>
      bif leb (forced p source + bound) (forced p target) then isReduciblePart t p
      else rest p (undecided p target) (undecided p source) excluded (forced p source + bound - forced p target - 1)

def oneSide : Table → ℕ → OneSide
  | _, 0, _, _, _, _, _ => false
  | _, _ + 1, _, [], _, _, _ => true
  | t, fuel + 1, p, r :: target, source, excluded, bound =>
      ltb target.length bound ||
        (oneSideAfter t (oneSide t fuel) (meet p r) target source (prune (meet p r) excluded) bound &&
          oneSide t fuel p target source (r :: excluded) bound)

def boundsOne (t : Table) (r : Rules) (p : Sectors) (plus minus : ℕ) : Bool :=
  leb (forced p r.target + minus) (forced p r.source + plus) &&
    oneSide t ((undecided p r.target).length + 2) p (undecided p r.target) (undecided p r.source) []
      (forced p r.source + plus - (forced p r.target + minus))

structure Side where
  part : Sectors
  target : List Sectors
  source : List Sectors
  excluded : List Sectors

def refined (p : Sectors) (target source excluded : List Sectors) : Side :=
  ⟨p, undecided p target, undecided p source, excluded⟩

def given (p : Sectors) (a : List Sectors) (q : Sectors) (b : List Sectors) : ℕ := forced p a + forced q b

abbrev TwoSides := Sectors → List Sectors → List Sectors → List Sectors → Side → ℕ → ℕ → Bool

def twoSidesAfter : Table → TwoSides → Sectors → List Sectors → List Sectors → Option (List Sectors) → Sectors → Side →
    Option (List Sectors) → ℕ → ℕ → Bool
  | _, _, _, _, _, none, _, _, _, _, _ => true
  | _, _, _, _, _, some _, _, _, none, _, _ => true
  | t, rest, p, target, source, some excluded, q, two, some others, turn, bound =>
      bif leb (given p source q two.source + bound) (given p target q two.target) then isReduciblePart t p
      else rest p (undecided p target) (undecided p source) excluded (refined q two.target two.source others) turn
        (given p source q two.source + bound - given p target q two.target - 1)

def twoSides : Table → ℕ → ℕ → TwoSides
  | _, _, 0, _, _, _, _, _, _, _ => false
  | t, hub, fuel + 1, p, [], source, excluded, two, turn, bound =>
      eqb two.target.length 0 ||
        twoSides t hub fuel two.part two.target two.source two.excluded ⟨p, [], source, excluded⟩ (hub - turn) bound
  | t, hub, fuel + 1, p, r :: target, source, excluded, two, turn, bound =>
      ltb (target.length + two.target.length) bound ||
        (twoSidesAfter t (twoSides t hub fuel) (meet p r) target source (prune (meet p r) excluded)
            (rotated turn (meet p r)) two (prune (rotated turn (meet p r)) two.excluded) turn bound &&
          twoSides t hub fuel p target source (r :: excluded) two turn bound)

def boundsTwo (t : Table) (r : Rules) (p : Sectors) (turn plus minus : ℕ) : Bool :=
  leb (given p r.target (rotated turn p) r.target + minus) (given p r.source (rotated turn p) r.source + plus) &&
    twoSides t p.length ((undecided p r.target).length + (undecided (rotated turn p) r.target).length + 3) p
      (undecided p r.target) (undecided p r.source) [] (refined (rotated turn p) r.target r.source []) turn
      (given p r.source (rotated turn p) r.source + plus - (given p r.target (rotated turn p) r.target + minus))

section Bounds

variable {tab : Table} {tree : QuizTree} (hag : Agree tab tree)

include hag in
theorem atMost_of (fuel : ℕ) (p : Part) (l : List Part) (bound : ℕ) :
    atMost tab fuel (ofPart p) (l.map ofPart) bound = checkDbound1Rec (redpart tree) fuel p l bound := by
  induction fuel generalizing p l bound with
  | zero => rfl
  | succ fuel ih =>
    cases l with
    | nil => rfl
    | cons r l =>
      simp only [List.map, atMost, checkDbound1Rec, atMostAfter, meet_of, forced_of, undecided_of, ih,
        isReduciblePart_of hag, List.length_map, ltb_eq, leb_eq, cond_eq_ite, decide_eq_true_eq]
      by_cases h : l.length < bound
      · simp [h]
      · simp only [h, decide_false, Bool.false_or, ite_false]
        by_cases h' : bound ≤ (sortDrules (p.meet r) l).nbForced
        · rw [if_pos h', Nat.sub_eq_zero_of_le h']
        · obtain ⟨k, hk⟩ : ∃ k, bound - (sortDrules (p.meet r) l).nbForced = k + 1 := ⟨bound - (sortDrules (p.meet r) l).nbForced - 1, by omega⟩
          rw [if_neg h', hk]; rfl

include hag in
theorem sourceAtMost_of (n : ℕ) (p : Part) (bound : ℕ) : sourceAtMost tab (rules n) (ofPart p) bound =
    checkDbound1 (redpart tree) (druleFork Part.conversePart n) p bound := by
  simp only [sourceAtMost, rules_of, checkDbound1, List.length_map, atMost_of hag]

theorem prune_of (p : Part) (l : List Part) : prune (ofPart p) (l.map ofPart) = (pruneUnfit p l).map (List.map ofPart) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [List.map, prune, compare_of, ih, pruneUnfit]
    cases p.cmp r <;> cases pruneUnfit p l <;> rfl

include hag in
theorem oneSide_of (fuel : ℕ) (p : Part) (target source excluded : List Part) (bound : ℕ) :
    oneSide tab fuel (ofPart p) (target.map ofPart) (source.map ofPart) (excluded.map ofPart) bound =
      checkDbound2Rec (redpart tree) fuel p target source excluded bound := by
  induction fuel generalizing p target source excluded bound with
  | zero => rfl
  | succ fuel ih =>
    cases target with
    | nil => rfl
    | cons r l =>
      have ih' := ih p l source (r :: excluded) bound
      simp only [List.map] at ih'
      simp only [List.map, oneSide, checkDbound2Rec, meet_of, prune_of, ih', List.length_map, ltb_eq]
      by_cases h : l.length < bound
      · simp [h]
      · simp only [h, decide_false, Bool.false_or, ite_false]
        cases pruneUnfit (p.meet r) excluded with
        | none => rfl
        | some e =>
          simp only [Option.map, oneSideAfter, forced_of, undecided_of, ih, isReduciblePart_of hag, leb_eq, cond_eq_ite,
            decide_eq_true_eq]
          generalize (sortDrules (p.meet r) source).nbForced = a
          generalize (sortDrules (p.meet r) l).nbForced = b
          by_cases h' : a + bound ≤ b
          · rw [if_pos h', Nat.sub_eq_zero_of_le h']
          · obtain ⟨k, hk⟩ : ∃ k, a + bound - b = k + 1 := ⟨a + bound - b - 1, by omega⟩
            rw [if_neg h', hk]; rfl

include hag in
theorem boundsOne_of (n : ℕ) (p : Part) (plus minus : ℕ) : boundsOne tab (rules n) (ofPart p) plus minus =
    checkDbound2 (redpart tree) (druleFork Part.conversePart n) p ((plus : ℤ) - minus) := by
  have h0 := fun fuel a b c => oneSide_of hag fuel p a b [] c
  simp only [List.map] at h0
  simp only [boundsOne, rules_of, checkDbound2, forced_of, undecided_of, List.length_map, h0, leb_eq]
  generalize (sortDrules p (druleFork Part.conversePart n).source).nbForced = a
  generalize (sortDrules p (druleFork Part.conversePart n).target).nbForced = b
  by_cases h : b + minus ≤ a + plus
  · have e : (a : ℤ) - b + ((plus : ℤ) - minus) = Int.ofNat (a + plus - (b + minus)) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [e, decide_eq_true h, Bool.true_and]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (a : ℤ) - b + ((plus : ℤ) - minus) = Int.negSucc k :=
      ⟨b + minus - (a + plus) - 1, by rw [Int.negSucc_eq]; omega⟩
    rw [hk, decide_eq_false h]; rfl

def ofSide (s : DSide) : Side := ⟨ofPart s.part, s.target.map ofPart, s.source.map ofPart, s.excluded.map ofPart⟩

theorem refined_of (p q : Part) (target source excluded : List Part) :
    refined (ofPart p) (target.map ofPart) (source.map ofPart) (excluded.map ofPart) =
      ofSide (DSide.refine ⟨q, target, source, excluded⟩ p) := by
  simp only [refined, undecided_of]; rfl

include hag in
theorem twoSides_of (hub fuel : ℕ) (one two : DSide) (turn bound : ℕ) :
    twoSides tab hub fuel (ofPart one.part) (one.target.map ofPart) (one.source.map ofPart) (one.excluded.map ofPart)
        (ofSide two) turn bound = check2Dbound2Rec hub (redpart tree) fuel one two turn bound := by
  induction fuel generalizing one two turn bound with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨p, target, source, excluded⟩ := one
    cases target with
    | nil =>
      have h := ih two ⟨p, [], source, excluded⟩ (hub - turn) bound
      obtain ⟨q, target', source', excluded'⟩ := two
      cases target' with
      | nil => simp [twoSides, check2Dbound2Rec, ofSide]
      | cons r l =>
        simp only [ofSide, List.map] at h
        simp only [List.map, twoSides, ofSide, check2Dbound2Rec, h]
        simp
    | cons r l =>
      have h := ih ⟨p, l, source, r :: excluded⟩ two turn bound
      have e2 : (ofSide two).excluded = two.excluded.map ofPart := rfl
      have e3 : (ofSide two).source = two.source.map ofPart := rfl
      have e4 : (ofSide two).target = two.target.map ofPart := rfl
      simp only [List.map] at h
      simp only [List.map, twoSides, check2Dbound2Rec, h, e2, e3, e4, meet_of, rotated_of, prune_of, List.length_map, ltb_eq]
      by_cases hl : l.length + two.target.length < bound
      · simp [hl]
      · simp only [hl, decide_false, Bool.false_or, ite_false]
        congr 1
        cases pruneUnfit (p.meet r) excluded with
        | none => rfl
        | some e =>
          cases pruneUnfit ((p.meet r).rot turn) two.excluded with
          | none => rfl
          | some e' =>
            have ih' := fun b => ih (DSide.refine ⟨p, l, source, e⟩ (p.meet r))
              (DSide.refine ⟨two.part, two.target, two.source, e'⟩ ((p.meet r).rot turn)) turn b
            simp only [Option.map, twoSidesAfter, given, forced_of, undecided_of, isReduciblePart_of hag, leb_eq, cond_eq_ite,
              decide_eq_true_eq, e3, e4, refined_of _ two.part]
            simp only [← ih']
            generalize (sortDrules (p.meet r) source).nbForced = a
            generalize (sortDrules (p.meet r) l).nbForced = b
            generalize (sortDrules ((p.meet r).rot turn) two.source).nbForced = c
            generalize (sortDrules ((p.meet r).rot turn) two.target).nbForced = d
            by_cases h' : a + c + bound ≤ b + d
            · rw [if_pos h', Nat.sub_eq_zero_of_le (by omega)]
            · obtain ⟨k, hk⟩ : ∃ k, a + (c + bound) - (b + d) = k + 1 := ⟨a + (c + bound) - (b + d) - 1, by omega⟩
              rw [if_neg h', hk, show a + c + bound - (b + d) - 1 = k by omega]; rfl

include hag in
theorem boundsTwo_of (p : Part) (turn plus minus : ℕ) : boundsTwo tab (rules p.size) (ofPart p) turn plus minus =
    check2Dbound2 (redpart tree) (druleFork Part.conversePart p.size) p turn ((plus : ℤ) - minus) := by
  have h0 := fun fuel c => twoSides_of hag p.size fuel
    (DSide.refine ⟨p, (druleFork Part.conversePart p.size).target, (druleFork Part.conversePart p.size).source, []⟩ p)
    (DSide.refine ⟨p.rot turn, (druleFork Part.conversePart p.size).target, (druleFork Part.conversePart p.size).source, []⟩
      (p.rot turn)) turn c
  have r0 := refined_of (p.rot turn) (p.rot turn) (druleFork Part.conversePart p.size).target
    (druleFork Part.conversePart p.size).source []
  simp only [List.map] at r0
  simp only [boundsTwo, rules_of, check2Dbound2, given, rotated_of, forced_of, undecided_of, List.length_map, leb_eq, r0,
    ← h0, length_of]
  generalize (sortDrules p (druleFork Part.conversePart p.size).source).nbForced = a
  generalize (sortDrules p (druleFork Part.conversePart p.size).target).nbForced = b
  generalize (sortDrules (p.rot turn) (druleFork Part.conversePart p.size).source).nbForced = c
  generalize (sortDrules (p.rot turn) (druleFork Part.conversePart p.size).target).nbForced = d
  by_cases h : b + d + minus ≤ a + c + plus
  · have e : ((a : ℤ) + c) - (b + d) + ((plus : ℤ) - minus) = Int.ofNat (a + c + plus - (b + d + minus)) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [e, decide_eq_true h, Bool.true_and, Nat.add_assoc]; rfl
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, ((a : ℤ) + c) - (b + d) + ((plus : ℤ) - minus) = Int.negSucc k :=
      ⟨b + d + minus - (a + c + plus) - 1, by rw [Int.negSucc_eq]; omega⟩
    rw [hk, decide_eq_false h]; rfl

end Bounds

/-! ### Caps -/

inductive Cap where
  | one (j plus minus : ℕ)
  | two (j k plus minus : ℕ)

def times : ℕ → List Cap → ℕ
  | _, [] => 0
  | i, .one j _ _ :: caps => (bif eqb i j then 1 else 0) + times i caps
  | i, .two j k _ _ :: caps => (bif eqb i j then 1 else 0) + ((bif eqb i k then 1 else 0) + times i caps)

def allBelow : ℕ → List Cap → Bool
  | _, [] => true
  | hub, .one j _ _ :: caps => ltb j hub && allBelow hub caps
  | hub, .two j k _ _ :: caps => ltb j hub && (ltb k hub && allBelow hub caps)

def allCapped : ℕ → List Cap → Bool
  | 0, _ => true
  | n + 1, caps => ltb 0 (times n caps) && allCapped n caps

def isFair : List Cap → Cap → Bool
  | all, .one j _ _ => eqb (times j all) 1
  | all, .two j k _ _ => eqb (times j all) (times k all) && leb (times j all) 2

def allFair : List Cap → List Cap → Bool
  | _, [] => true
  | all, c :: caps => isFair all c && allFair all caps

def weight (all : List Cap) (j : ℕ) : ℕ := bif eqb (times j all) 1 then 2 else 1

def plusSum : List Cap → List Cap → ℕ
  | _, [] => 0
  | all, .one _ plus _ :: caps => 2 * plus + plusSum all caps
  | all, .two j _ plus _ :: caps => weight all j * plus + plusSum all caps

def minusSum : List Cap → List Cap → ℕ
  | _, [] => 0
  | all, .one _ _ minus :: caps => 2 * minus + minusSum all caps
  | all, .two j _ _ minus :: caps => weight all j * minus + minusSum all caps

def covers (hub : ℕ) (caps : List Cap) : Bool :=
  allBelow hub caps && (allCapped hub caps && (allFair caps caps &&
    leb (119 + plusSum caps caps) (20 * hub + minusSum caps caps)))

def toSpoke (hub j : ℕ) : ℕ := bif leb 2 j then j - 2 else hub + j - 2

def distance (hub i j : ℕ) : ℕ := (bif leb j i then i else i + hub) - j

def capHolds : Table → Rules → Sectors → Cap → Bool
  | t, r, p, .one j plus minus => boundsOne t r (rotated (toSpoke p.length j) p) plus minus
  | t, r, p, .two j k plus minus =>
      boundsTwo t r (rotated (toSpoke p.length j) p) (distance p.length k j) plus minus

def capsHold : Table → Rules → Sectors → List Cap → Bool
  | _, _, _, [] => true
  | t, r, p, c :: caps => capHolds t r p c && capsHold t r p caps

def holds (t : Table) (r : Rules) (p : Sectors) (caps : List Cap) : Bool :=
  leb 2 p.length && (covers p.length caps && capsHold t r p caps)

def toHubcap : List Cap → Hubcap
  | [] => .nil
  | .one j plus minus :: caps => .one j ((plus : ℤ) - minus) (toHubcap caps)
  | .two j k plus minus :: caps => .two j k ((plus : ℤ) - minus) (toHubcap caps)

theorem getD_incr (v : List ℕ) (i j : ℕ) : (incrNth v i).getD j 0 = (if j = i then 1 else 0) + v.getD j 0 := by
  induction i generalizing v j with
  | zero => cases v <;> cases j <;> simp [incrNth]; omega
  | succ i ih =>
    cases v with
    | nil =>
      cases j with
      | zero => rfl
      | succ j => rw [incrNth, List.getD_cons_succ, ih]; simp
    | cons x v =>
      cases j with
      | zero => simp [incrNth]
      | succ j => rw [incrNth, List.getD_cons_succ, ih]; simp

theorem length_incr (v : List ℕ) (i : ℕ) : (incrNth v i).length = max v.length (i + 1) := by
  induction i generalizing v with
  | zero => cases v <;> simp [incrNth]
  | succ i ih => cases v <;> simp [incrNth, ih]

theorem tally_of (caps : List Cap) (i : ℕ) : (tallyHubcap (toHubcap caps)).getD i 0 = times i caps := by
  induction caps with
  | nil => rfl
  | cons c caps ih =>
    cases c <;> simp only [toHubcap, tallyHubcap, getD_incr, ih, times, eqb_eq, cond_eq_ite, decide_eq_true_eq]
    omega

theorem tally_length (hub : ℕ) (caps : List Cap) (h : allBelow hub caps = true) :
    (tallyHubcap (toHubcap caps)).length ≤ hub := by
  induction caps with
  | nil => simp [toHubcap, tallyHubcap]
  | cons c caps ih =>
    cases c <;> simp only [allBelow, ltb_eq, Bool.and_eq_true, decide_eq_true_eq] at h <;>
      simp only [toHubcap, tallyHubcap, length_incr]
    · have := ih h.2; omega
    · have := ih h.2.2; omega

theorem allCapped_iff (n : ℕ) (caps : List Cap) : allCapped n caps = true ↔ ∀ i < n, 0 < times i caps := by
  induction n with
  | zero => simp [allCapped]
  | succ n ih =>
    simp only [allCapped, ltb_eq, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h2 i h
      · exact h1
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

theorem coverRec_of (all caps : List Cap) (b : ℤ) (hf : allFair all caps = true)
    (hb : b + plusSum all caps - minusSum all caps ≤ 0) :
    hubcapCoverRec (tallyHubcap (toHubcap all)) b (toHubcap caps) = true := by
  induction caps generalizing b with
  | nil => simp only [plusSum, minusSum] at hb; simp [toHubcap, hubcapCoverRec]; omega
  | cons c caps ih =>
    cases c with
    | one j plus minus =>
      simp only [allFair, isFair, eqb_eq, Bool.and_eq_true, decide_eq_true_eq] at hf
      simp only [plusSum, minusSum] at hb
      simp only [toHubcap, hubcapCoverRec, tally_of, hf.1, Bool.and_eq_true]
      exact ⟨rfl, ih _ hf.2 (by push_cast at hb ⊢; linarith)⟩
    | two j k plus minus =>
      simp only [allFair, isFair, eqb_eq, leb_eq, Bool.and_eq_true, decide_eq_true_eq] at hf
      simp only [plusSum, minusSum, weight, eqb_eq, cond_eq_ite, decide_eq_true_eq] at hb
      simp only [toHubcap, hubcapCoverRec, tally_of, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨hf.1.1, hf.1.2⟩, ih _ hf.2 ?_⟩
      split_ifs at hb ⊢ <;> push_cast at hb ⊢ <;> linarith

theorem covers_of (hub : ℕ) (caps : List Cap) (h2 : 2 ≤ hub) (h : covers hub caps = true) :
    hubcapCover hub (toHubcap caps) = true := by
  simp only [covers, Bool.and_eq_true, leb_eq, decide_eq_true_eq, allCapped_iff] at h
  obtain ⟨hb, hc, hf, hs⟩ := h
  have hl := tally_length hub caps hb
  have hl' : (tallyHubcap (toHubcap caps)).length = hub := by
    refine le_antisymm hl (Nat.le_of_not_lt fun hlt => ?_)
    have := hc (hub - 1) (by omega)
    rw [← tally_of, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at this
    exact absurd this (lt_irrefl _)
  simp only [hubcapCover, Bool.and_eq_true]
  refine ⟨⟨by simp [hl'], ?_⟩, coverRec_of caps caps _ hf ?_⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
    intro hm
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    have := hc i (by omega)
    rw [← tally_of, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, he] at this
    exact absurd this (lt_irrefl _)
  · unfold dboundK; push_cast; omega

section Scripts

variable {tab : Table} {tree : QuizTree} (hag : Agree tab tree)

include hag in
theorem capsHold_of (p : Part) (caps : List Cap) : capsHold tab (rules p.size) (ofPart p) caps =
    hubcapFit (redpart tree) (druleFork Part.conversePart p.size) p (toHubcap caps) := by
  have hr : ∀ j, toSpoke p.size j = hubRotIdx p.size j := fun j => by simp [toSpoke, hubRotIdx, cond_eq_ite]
  have hd : ∀ i j, distance p.size i j = hubSubn p.size i j := fun i j => by simp [distance, hubSubn, cond_eq_ite]
  induction caps with
  | nil => rfl
  | cons c caps ih =>
    cases c with
    | one j plus minus =>
      simp only [capsHold, capHolds, ih, length_of, hr, rotated_of, boundsOne_of hag, toHubcap, hubcapFit, hubcapRot]
    | two j k plus minus =>
      have h := boundsTwo_of hag (p.rot (hubRotIdx p.size j)) (hubSubn p.size k j) plus minus
      rw [size_rot] at h
      simp only [capsHold, capHolds, ih, length_of, hr, hd, rotated_of, h, toHubcap, hubcapFit, hubcapRot]

/-! ### Scripts -/

inductive Plan where
  | split (i : Place) (j k : ℕ) (low : Bool) (first second : Plan)
  | similar (back turn : ℕ) (mirror : Bool)
  | reducible
  | capped (caps : List Cap)

def turned (p : Sectors) (turn : ℕ) (mirror : Bool) : Sectors := rotated turn (bif mirror then mirrored p else p)

def isSimilar (settled p : Sectors) (turn : ℕ) (mirror : Bool) : Bool :=
  leb turn p.length && (eqb settled.length p.length && isSubset (compare (turned p turn mirror) settled))

def isLike : List Sectors → ℕ → Sectors → ℕ → Bool → Bool
  | [], _, _, _, _ => false
  | s :: _, 0, p, turn, mirror => isSimilar s p turn mirror
  | _ :: r, back + 1, p, turn, mirror => isLike r back p turn mirror

def goal (whole p : Sectors) (i : Place) (j k : ℕ) (low : Bool) : Sectors :=
  bif isSplit whole i j k then split whole i j k low else split p i j k low

def settles : Table → Rules → Plan → List Sectors → Sectors → Sectors → Bool
  | t, r, .split i j k low first second, settled, whole, p =>
      isSplit p i j k &&
        (settles t r first settled (goal whole p i j k low) (split p i j k low) &&
          settles t r second (goal whole p i j k low :: settled) whole (split p i j k (!low)))
  | _, _, .similar back turn mirror, settled, _, p => isLike settled back p turn mirror
  | t, _, .reducible, _, _, p => isReduciblePart t p
  | t, r, .capped caps, _, _, p => holds t r p caps

def excludes (t : Table) (arity : ℕ) (s : Plan) : Bool := settles t (rules arity) s [] (free arity) (free arity)

def givesFive (t : Table) (arity : ℕ) : Bool := sourceAtMost t (rules arity) (free arity) 5

def toScript : Plan → Script
  | .split i j k low a b => .split i j k low (toScript a) (toScript b)
  | .similar n j m => .similar n j m
  | .reducible => .reducible
  | .capped caps => .hubcap (toHubcap caps)

theorem size_split (p : Part) (i : Place) (j k : ℕ) (low : Bool) : (Part.splitPart i j k low p).size = p.size := by
  have h : ∀ (l : Sectors) j, (split l i j k low).length = l.length := by
    intro l
    induction l with
    | nil => intro j; cases j <;> rfl
    | cons x l ih => intro j; cases j <;> simp [split, ih]
  rw [← length_of, ← split_of, h, length_of]

theorem goal_of (whole p : Part) (i : Place) (j k : ℕ) (low : Bool) :
    goal (ofPart whole) (ofPart p) i j k low = ofPart (splitGoal i j k low whole p) := by
  rw [goal, isSplit_of, split_of, split_of, splitGoal, cond_eq_ite]
  by_cases h : Part.GoodSplit i j k whole <;> simp [h]

theorem isSimilar_of (s p : Part) (turn : ℕ) (mirror : Bool)
    (h : isSimilar (ofPart s) (ofPart p) turn mirror = true) : checkSimilar turn mirror s p = true := by
  have hm : p.mirror.size = p.size := by rw [Part.mirror, Part.size_mirrorRec]; rfl
  have e : turned (ofPart p) turn mirror = ofPart (similarPart turn mirror p) := by
    cases mirror <;> simp [turned, similarPart, mirrored_of, rotated_of]
  have hs : (similarPart turn mirror p).size = p.size := by
    cases mirror <;> simp [similarPart, size_rot, hm]
  rw [isSimilar, e, compare_of, isSubset_of, length_of, length_of] at h
  simp only [leb_eq, eqb_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [checkSimilar, hs, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem isLike_of (l : List Part) (back : ℕ) (p : Part) (turn : ℕ) (mirror : Bool)
    (h : isLike (l.map ofPart) back (ofPart p) turn mirror = true) :
    ∃ s, l[back]? = some s ∧ checkSimilar turn mirror s p = true := by
  induction l generalizing back with
  | nil => cases back <;> simp [isLike] at h
  | cons x l ih =>
    cases back with
    | zero => exact ⟨x, rfl, isSimilar_of _ _ _ _ h⟩
    | succ back => simpa using ih back h

include hag in
theorem settles_of (n : ℕ) (s : Plan) (settled : List Part) (whole p : Part) (hp : p.size = n)
    (h : settles tab (rules n) s (settled.map ofPart) (ofPart whole) (ofPart p) = true) :
    checkScript (redpart tree) (toScript s) settled whole p = true := by
  induction s generalizing settled whole p with
  | split i j k low a b iha ihb =>
    simp only [settles, Bool.and_eq_true, goal_of, split_of, isSplit_of, decide_eq_true_eq] at h
    simp only [toScript, checkScript, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h.1, iha _ _ _ (by rw [size_split, hp]) h.2.1⟩, ihb (_ :: settled) _ _ (by rw [size_split, hp]) h.2.2⟩
  | similar back turn mirror =>
    obtain ⟨x, hx, hc⟩ := isLike_of _ _ _ _ _ h
    simp only [toScript, checkScript, hx, hc]
  | reducible => rw [settles, isReduciblePart_of hag] at h; exact h
  | capped caps =>
    subst hp
    simp only [settles, holds, length_of, leb_eq, Bool.and_eq_true, decide_eq_true_eq, capsHold_of hag] at h
    simp only [toScript, checkScript, checkHubcap, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h.1, covers_of _ _ h.1 h.2.1⟩, h.2.2⟩

theorem size_free (n : ℕ) : (Part.free n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Part.free, Part.size, ih]

include hag in
theorem excludes_of (n : ℕ) (s : Plan) (h : excludes tab n s = true) :
    checkArity (redpart tree) n (toScript s) = true := by
  rw [excludes, free_of] at h
  exact settles_of hag n s [] _ _ (size_free n) h

include hag in
theorem givesFive_of (n : ℕ) (h : givesFive tab n = true) : checkRules (redpart tree) n = true := by
  rw [givesFive, free_of, sourceAtMost_of hag] at h
  exact h

end Scripts

/-! ### Everything -/

def allReducible : ℕ → List Config → Bool
  | _, [] => true
  | n, c :: r => isReducible n c && allReducible n r

theorem allReducible_eq (n : ℕ) (l : List Config) : allReducible n l = l.all (checkReducibleNum n) := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [allReducible, isReducible_eq, ih, List.all_cons]

/-- What the Rattle program computes: the configurations are reducible, a face with at most 8 sides gives
at most 5 by the rules, and the scripts exclude each arity from 5 to 11. -/
structure Checked (cycles : ℕ) (configs : List Config) (s5 s6 s7 s8 s9 s10 s11 : Plan) : Prop where
  reducible : allReducible cycles configs = true
  five5 : givesFive (table configs) 5 = true
  five6 : givesFive (table configs) 6 = true
  five7 : givesFive (table configs) 7 = true
  five8 : givesFive (table configs) 8 = true
  excludes5 : excludes (table configs) 5 s5 = true
  excludes6 : excludes (table configs) 6 s6 = true
  excludes7 : excludes (table configs) 7 s7 = true
  excludes8 : excludes (table configs) 8 s8 = true
  excludes9 : excludes (table configs) 9 s9 = true
  excludes10 : excludes (table configs) 10 s10 = true
  excludes11 : excludes (table configs) 11 s11 = true

/-- **What the program computes implies the Four Colour Theorem.** -/
theorem fourColorTheorem {cycles : ℕ} {configs : List Config} {s5 s6 s7 s8 s9 s10 s11 : Plan}
    (h : Checked cycles configs s5 s6 s7 s8 s9 s10 s11) : FourColorTheorem := by
  have hag := agree_table configs
  refine fourColorTheorem_of_fullCheck (cycles := cycles) (cfs := configs) (s5 := toScript s5) (s6 := toScript s6)
    (s7 := toScript s7) (s8 := toScript s8) (s9 := toScript s9) (s10 := toScript s10) (s11 := toScript s11) ?_
  simp only [fullCheck, checkDischarge, Bool.and_eq_true]
  exact ⟨by rw [← allReducible_eq]; exact h.reducible,
    ⟨⟨⟨givesFive_of hag 5 h.five5, givesFive_of hag 6 h.five6⟩, givesFive_of hag 7 h.five7⟩, givesFive_of hag 8 h.five8⟩,
    ⟨⟨⟨⟨⟨excludes_of hag 5 _ h.excludes5, excludes_of hag 6 _ h.excludes6⟩, excludes_of hag 7 _ h.excludes7⟩,
      excludes_of hag 8 _ h.excludes8⟩, excludes_of hag 9 _ h.excludes9⟩, excludes_of hag 10 _ h.excludes10⟩,
      excludes_of hag 11 _ h.excludes11⟩

end FourColor.Twin

#print axioms FourColor.Twin.fourColorTheorem
