import FourColor.Twin.Trees
import FourColor.Check

/-!
# The parts of a hub, as lists of sectors

`FourColor.Part` is a list with a constructor for each kind of sector. The Rattle program has a list
of sectors, and ranges that are pairs of numbers. Here `ofRange`, `ofPart` and so on carry the
original types into those of the program, and each function of the program is shown to agree with
the original one along them.
-/

set_option linter.unusedSimpArgs false

namespace FourColor.Twin

def leb (a b : ℕ) : Bool := Nat.ble a b
def ltb (a b : ℕ) : Bool := Nat.ble (a + 1) b
def eqb (a b : ℕ) : Bool := Nat.beq a b

@[simp] theorem leb_eq (a b : ℕ) : leb a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [leb]
@[simp] theorem ltb_eq (a b : ℕ) : ltb a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [ltb, Nat.succ_le_iff]
@[simp] theorem eqb_eq (a b : ℕ) : eqb a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp [eqb]

structure Range where
  low : ℕ
  high : ℕ

inductive Relation where
  | disjoint | straddle | subset

def any : Range := ⟨5, 9⟩
def exactly (n : ℕ) : Range := ⟨n, n⟩

def ofRange (r : PRange) : Range := ⟨r.lo, r.hi⟩

def ofRel : PartRel → Relation
  | .disjoint => .disjoint
  | .straddle => .straddle
  | .subset => .subset

def notSubset : Relation → Relation
  | .disjoint => .disjoint
  | .straddle => .straddle
  | .subset => .straddle

def both : Relation → Relation → Relation
  | .disjoint, _ => .disjoint
  | .subset, r => r
  | .straddle, r => notSubset r

def isSubset : Relation → Bool
  | .disjoint => false
  | .straddle => false
  | .subset => true

def isDisjoint : Relation → Bool
  | .disjoint => true
  | .straddle => false
  | .subset => false

theorem notSubset_of (a : PartRel) : notSubset (ofRel a) = ofRel a.notSubset := by cases a <;> rfl
theorem both_of (a b : PartRel) : both (ofRel a) (ofRel b) = ofRel (a.meet b) := by
  cases a <;> cases b <;> rfl
theorem isSubset_of (a : PartRel) : isSubset (ofRel a) = decide (a = .subset) := by cases a <;> rfl
theorem both_assoc (a b c : PartRel) : (a.meet b).meet c = a.meet (b.meet c) := by
  cases a <;> cases b <;> cases c <;> rfl

def compareRange (a b : Range) : Relation :=
  bif ltb a.high b.low || ltb b.high a.low then .disjoint
  else bif leb b.low a.low && leb a.high b.high then .subset else .straddle

def valid (low high : ℕ) : Range := bif leb low high then ⟨low, high⟩ else any

def meetRange (a b : Range) : Range :=
  valid (bif ltb a.low b.low then b.low else a.low) (bif ltb a.high b.high then a.high else b.high)

def splitsAt (r : Range) (k : ℕ) : Bool := leb r.low k && ltb k r.high

def half (r : Range) (k : ℕ) (low : Bool) : Range :=
  bif ltb k 5 || ltb 8 k then meetRange any r
  else bif low then meetRange ⟨5, k⟩ r else meetRange ⟨k + 1, 9⟩ r

def lower (r : Range) : Option Range :=
  bif ltb r.high 9 && ltb r.low r.high then some ⟨r.low, r.high - 1⟩ else none

def isFive (r : Range) : Bool := eqb r.low 5 && eqb r.high 5

theorem compareRange_of (a b : PRange) : compareRange (ofRange a) (ofRange b) = ofRel (a.cmp b) := by
  cases a <;> cases b <;> rfl
theorem meetRange_of (a b : PRange) : meetRange (ofRange a) (ofRange b) = ofRange (a.meet b) := by
  cases a <;> cases b <;> rfl
theorem any_of : any = ofRange .pr59 := rfl
theorem splitsAt_of (r : PRange) (k : ℕ) : splitsAt (ofRange r) k = decide (PRange.GoodRSplit k r) := by
  simp [splitsAt, ofRange, PRange.GoodRSplit, Bool.decide_and]
theorem half_of (r : PRange) (k : ℕ) (low : Bool) :
    half (ofRange r) k low = ofRange (PRange.splitRange k low r) := by
  rcases lt_or_ge k 9 with h | h
  · interval_cases k <;> cases r <;> cases low <;> rfl
  · have e1 : PRange.rangeLo k = .pr59 := by unfold PRange.rangeLo; split <;> first | omega | rfl
    have e2 : PRange.rangeHi k = .pr59 := by unfold PRange.rangeHi; split <;> first | omega | rfl
    have e3 : (ltb k 5 || ltb 8 k) = true := by simp; omega
    rw [half, e3, cond_true, any_of, meetRange_of]
    cases low <;> simp [PRange.splitRange, e1, e2]

inductive Sector where
  | plain (s h : Range)
  | six (h a : Range)
  | seven (h a b : Range)
  | eight (h a b c : Range)

/-- The program's name for `SubpartLoc`. -/
abbrev Place := SubpartLoc

abbrev Sectors := List Sector

def ofPart : Part → Sectors
  | .nil => []
  | .cons s h p => .plain (ofRange s) (ofRange h) :: ofPart p
  | .cons6 h a p => .six (ofRange h) (ofRange a) :: ofPart p
  | .cons7 h a b p => .seven (ofRange h) (ofRange a) (ofRange b) :: ofPart p
  | .cons8 h a b c p => .eight (ofRange h) (ofRange a) (ofRange b) (ofRange c) :: ofPart p

def spoke : Sector → Range
  | .plain s _ => s
  | .six _ _ => exactly 6
  | .seven _ _ _ => exactly 7
  | .eight _ _ _ _ => exactly 8

def hat : Sector → Range
  | .plain _ h => h
  | .six h _ => h
  | .seven h _ _ => h
  | .eight h _ _ _ => h

def fan1 : Sector → Range
  | .plain _ _ => any
  | .six _ a => a
  | .seven _ a _ => a
  | .eight _ a _ _ => a

def fan2 : Sector → Range
  | .plain _ _ => any
  | .six _ _ => any
  | .seven _ _ b => b
  | .eight _ _ b _ => b

def fan3 : Sector → Range
  | .plain _ _ => any
  | .six _ _ => any
  | .seven _ _ _ => any
  | .eight _ _ _ c => c

def rangeOf : Sector → Place → Range
  | x, .spoke => spoke x
  | x, .hat => hat x
  | x, .fan1 => fan1 x
  | x, .fan2 => fan2 x
  | x, .fan3 => fan3 x

def withRange : Sector → Place → Range → Sector
  | .plain _ h, .spoke, r => .plain r h
  | .plain s _, .hat, r => .plain s r
  | .plain s h, .fan1, _ => .plain s h
  | .plain s h, .fan2, _ => .plain s h
  | .plain s h, .fan3, _ => .plain s h
  | .six h a, .spoke, _ => .six h a
  | .six _ a, .hat, r => .six r a
  | .six h _, .fan1, r => .six h r
  | .six h a, .fan2, _ => .six h a
  | .six h a, .fan3, _ => .six h a
  | .seven h a b, .spoke, _ => .seven h a b
  | .seven _ a b, .hat, r => .seven r a b
  | .seven h _ b, .fan1, r => .seven h r b
  | .seven h a _, .fan2, r => .seven h a r
  | .seven h a b, .fan3, _ => .seven h a b
  | .eight h a b c, .spoke, _ => .eight h a b c
  | .eight _ a b c, .hat, r => .eight r a b c
  | .eight h _ b c, .fan1, r => .eight h r b c
  | .eight h a _ c, .fan2, r => .eight h a r c
  | .eight h a b _, .fan3, r => .eight h a b r

def least : Place → ℕ
  | .spoke => 9
  | .hat => 9
  | .fan1 => 6
  | .fan2 => 7
  | .fan3 => 8

def fans (s h : Range) : Sector :=
  bif eqb s.low 6 then .six h any
  else bif eqb s.low 7 then .seven h any any
  else bif eqb s.low 8 then .eight h any any any else .plain s h

def opened : Sector → Place → Sector
  | .plain s h, p => bif !eqb s.low s.high || ltb s.low (least p) then .plain s h else fans s h
  | .six h a, _ => .six h a
  | .seven h a b, _ => .seven h a b
  | .eight h a b c, _ => .eight h a b c

def has : Sector → Place → Bool
  | .plain _ _, .spoke => true
  | .plain _ _, .hat => true
  | .plain _ _, .fan1 => false
  | .plain _ _, .fan2 => false
  | .plain _ _, .fan3 => false
  | .six _ _, .spoke => false
  | .six _ _, .hat => true
  | .six _ _, .fan1 => true
  | .six _ _, .fan2 => false
  | .six _ _, .fan3 => false
  | .seven _ _ _, .spoke => false
  | .seven _ _ _, .hat => true
  | .seven _ _ _, .fan1 => true
  | .seven _ _ _, .fan2 => true
  | .seven _ _ _, .fan3 => false
  | .eight _ _ _ _, .spoke => false
  | .eight _ _ _ _, .hat => true
  | .eight _ _ _ _, .fan1 => true
  | .eight _ _ _ _, .fan2 => true
  | .eight _ _ _ _, .fan3 => true

def mirroredSector : Sector → Range → Sector
  | .plain s _, h => .plain s h
  | .six _ a, h => .six h a
  | .seven _ a b, h => .seven h b a
  | .eight _ a b c, h => .eight h c b a

def compareSector : Sector → Sector → Relation
  | .plain s h, .plain t g => both (compareRange s t) (compareRange h g)
  | .plain s h, .six g _ => both (notSubset (compareRange s (exactly 6))) (compareRange h g)
  | .plain s h, .seven g _ _ => both (notSubset (compareRange s (exactly 7))) (compareRange h g)
  | .plain s h, .eight g _ _ _ => both (notSubset (compareRange s (exactly 8))) (compareRange h g)
  | .six h _, .plain t g => both (compareRange (exactly 6) t) (compareRange h g)
  | .six h a, .six g d => both (compareRange h g) (compareRange a d)
  | .six _ _, .seven _ _ _ => .disjoint
  | .six _ _, .eight _ _ _ _ => .disjoint
  | .seven h _ _, .plain t g => both (compareRange (exactly 7) t) (compareRange h g)
  | .seven _ _ _, .six _ _ => .disjoint
  | .seven h a b, .seven g d e => both (both (compareRange h g) (compareRange a d)) (compareRange b e)
  | .seven _ _ _, .eight _ _ _ _ => .disjoint
  | .eight h _ _ _, .plain t g => both (compareRange (exactly 8) t) (compareRange h g)
  | .eight _ _ _ _, .six _ _ => .disjoint
  | .eight _ _ _ _, .seven _ _ _ => .disjoint
  | .eight h a b c, .eight g d e f =>
      both (both (both (compareRange h g) (compareRange a d)) (compareRange b e)) (compareRange c f)

def meetSector : Sector → Sector → Option Sector
  | .plain s h, .plain t g => some (.plain (meetRange s t) (meetRange h g))
  | .plain _ h, .six g d => some (.six (meetRange h g) d)
  | .plain _ h, .seven g d e => some (.seven (meetRange h g) d e)
  | .plain _ h, .eight g d e f => some (.eight (meetRange h g) d e f)
  | .six h a, .plain _ g => some (.six (meetRange h g) a)
  | .six h a, .six g d => some (.six (meetRange h g) (meetRange a d))
  | .six _ _, .seven _ _ _ => none
  | .six _ _, .eight _ _ _ _ => none
  | .seven h a b, .plain _ g => some (.seven (meetRange h g) a b)
  | .seven _ _ _, .six _ _ => none
  | .seven h a b, .seven g d e => some (.seven (meetRange h g) (meetRange a d) (meetRange b e))
  | .seven _ _ _, .eight _ _ _ _ => none
  | .eight h a b c, .plain _ g => some (.eight (meetRange h g) a b c)
  | .eight _ _ _ _, .six _ _ => none
  | .eight _ _ _ _, .seven _ _ _ => none
  | .eight h a b c, .eight g d e f =>
      some (.eight (meetRange h g) (meetRange a d) (meetRange b e) (meetRange c f))

def nothing : Sector := .plain any any

def sectorAt : Sectors → ℕ → Sector
  | [], _ => nothing
  | x :: _, 0 => x
  | _ :: p, n + 1 => sectorAt p n

def free : ℕ → Sectors
  | 0 => []
  | n + 1 => nothing :: free n

def rotated (n : ℕ) (p : Sectors) : Sectors := p.drop n ++ p.take n

def firstHat : Range → Sectors → Range
  | h, [] => h
  | _, x :: _ => hat x

def mirrorFrom : Range → Sectors → Sectors → Sectors
  | _, done, [] => done
  | h, done, x :: p => mirrorFrom h (mirroredSector x (firstHat h p) :: done) p

def mirrored (p : Sectors) : Sectors := mirrorFrom (firstHat any p) [] p

def compare : Sectors → Sectors → Relation
  | _, [] => .subset
  | [], _ :: _ => .straddle
  | x :: p, y :: q => both (compareSector x y) (compare p q)

def meetFirst : Option Sector → Sectors → Sectors → Sectors
  | none, p, _ => p
  | some x, _, rest => x :: rest

def meet : Sectors → Sectors → Sectors
  | [], _ => []
  | x :: p, [] => x :: p
  | x :: p, y :: q => meetFirst (meetSector x y) (x :: p) (meet p q)

def isSplitSector (x : Sector) (p : Place) (k : ℕ) : Bool :=
  has (opened x p) p && splitsAt (rangeOf (opened x p) p) k

def splitSector (x : Sector) (p : Place) (k : ℕ) (low : Bool) : Sector :=
  bif has (opened x p) p then withRange (opened x p) p (half (rangeOf (opened x p) p) k low) else x

def isSplit : Sectors → Place → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | x :: _, p, 0, k => isSplitSector x p k
  | _ :: r, p, j + 1, k => isSplit r p j k

def split : Sectors → Place → ℕ → ℕ → Bool → Sectors
  | [], _, _, _, _ => []
  | x :: r, p, 0, k, low => splitSector x p k low :: r
  | x :: r, p, j + 1, k, low => x :: split r p j k low

/-! ### They agree with the original ones -/

theorem free_of (n : ℕ) : free n = ofPart (Part.free n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [free, ih]; rfl

theorem length_of (p : Part) : (ofPart p).length = p.size := by
  induction p <;> simp_all [ofPart, Part.size]

theorem drop_of (n : ℕ) (p : Part) : (ofPart p).drop n = ofPart (p.drop n) := by
  induction p generalizing n <;> cases n <;> simp_all [ofPart, Part.drop]

theorem take_of (n : ℕ) (p : Part) : (ofPart p).take n = ofPart (p.take n) := by
  induction p generalizing n <;> cases n <;> simp_all [ofPart, Part.take]

theorem append_of (p q : Part) : ofPart p ++ ofPart q = ofPart (p.cat q) := by
  induction p <;> simp_all [ofPart, Part.cat]

theorem rotated_of (n : ℕ) (p : Part) : rotated n (ofPart p) = ofPart (p.rot n) := by
  rw [rotated, drop_of, take_of, append_of, Part.rot]

theorem firstHat_of (h : PRange) (p : Part) : firstHat (ofRange h) (ofPart p) = ofRange (p.nextHat h) := by
  cases p <;> rfl

theorem mirrorFrom_of (h : PRange) (p q : Part) :
    mirrorFrom (ofRange h) (ofPart q) (ofPart p) = ofPart (Part.mirrorRec h q p) := by
  induction p generalizing q with
  | nil => rfl
  | cons s g p ih =>
    simp only [ofPart, mirrorFrom, firstHat_of, mirroredSector, Part.mirrorRec]; exact ih (.cons ..)
  | cons6 g a p ih =>
    simp only [ofPart, mirrorFrom, firstHat_of, mirroredSector, Part.mirrorRec]; exact ih (.cons6 ..)
  | cons7 g a b p ih =>
    simp only [ofPart, mirrorFrom, firstHat_of, mirroredSector, Part.mirrorRec]; exact ih (.cons7 ..)
  | cons8 g a b c p ih =>
    simp only [ofPart, mirrorFrom, firstHat_of, mirroredSector, Part.mirrorRec]; exact ih (.cons8 ..)

theorem mirrored_of (p : Part) : mirrored (ofPart p) = ofPart p.mirror := by
  rw [mirrored, any_of, firstHat_of]; exact mirrorFrom_of _ p .nil

theorem exactly_6 : exactly 6 = ofRange .pr66 := rfl
theorem exactly_7 : exactly 7 = ofRange .pr77 := rfl
theorem exactly_8 : exactly 8 = ofRange .pr88 := rfl

theorem disjoint_both (r : Relation) : both .disjoint r = .disjoint := rfl

theorem compare_of (p q : Part) : compare (ofPart p) (ofPart q) = ofRel (p.cmp q) := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | _ => cases q <;> simp_all only [ofPart, compare, compareSector, exactly_6, exactly_7, exactly_8, compareRange_of,
      notSubset_of, both_of, Part.cmp, both_assoc, disjoint_both] <;> rfl

theorem meet_of (p q : Part) : meet (ofPart p) (ofPart q) = ofPart (p.meet q) := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | _ => cases q <;> simp_all [ofPart, meet, meetSector, meetFirst, meetRange_of, Part.meet]

theorem isSplit_of (p : Part) (i : Place) (j k : ℕ) :
    isSplit (ofPart p) i j k = decide (Part.GoodSplit i j k p) := by
  induction p generalizing j with
  | nil => rw [Bool.eq_iff_iff, decide_eq_true_iff]; cases j <;> cases i <;> simp [ofPart, isSplit, Part.GoodSplit, Part.drop]
  | cons s h p ih =>
    cases j with
    | succ j => exact ih j
    | zero =>
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      cases i <;> cases s <;>
        simp [ofPart, isSplit, isSplitSector, opened, has, least, fans, rangeOf, ofRange, PRange.lo, PRange.hi,
          Part.GoodSplit, Part.drop, spoke, hat, fan1, fan2, fan3, splitsAt, PRange.GoodRSplit, any]
  | _ =>
    rename_i ih
    cases j with
    | succ j => exact ih j
    | zero =>
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      cases i <;>
        simp [ofPart, isSplit, isSplitSector, opened, has, rangeOf, ofRange, 
          Part.GoodSplit, Part.drop, spoke, hat, fan1, fan2, fan3, splitsAt, PRange.GoodRSplit, any]

theorem splitPart_zero_or (i : Place) (j k : ℕ) (low : Bool) (x p : Part) (n : ℕ)
    (hd : x.drop (j + 1) = p.drop j) (c : Part → Part) (hx : x = c p) (hc : ∀ a b, (c a).cat b = c (a.cat b))
    (ht : x.take (j + 1) = c (p.take j)) : Part.splitPart i (j + 1) k low x = c (Part.splitPart i j k low p) := by
  subst hx
  unfold Part.splitPart
  rw [hd, ht]
  split <;> simp_all

theorem split_of (p : Part) (i : Place) (j k : ℕ) (low : Bool) :
    split (ofPart p) i j k low = ofPart (Part.splitPart i j k low p) := by
  induction p generalizing j with
  | nil => cases j <;> cases i <;> simp [ofPart, split, Part.splitPart, Part.drop]
  | cons s h p ih =>
    cases j with
    | succ j =>
      rw [splitPart_zero_or i j k low (.cons s h p) p 0 rfl (.cons s h) rfl (fun _ _ => rfl) rfl]
      simp [ofPart, split, ih]
    | zero =>
      cases i <;> cases s <;>
        simp [ofPart, split, splitSector, opened, has, least, fans, rangeOf, PRange.lo, PRange.hi, withRange,
          Part.splitPart, Part.drop, Part.take, Part.cat, spoke, hat, fan1, fan2, fan3, ← half_of, any_of] <;>
        simp [ofRange, PRange.lo, PRange.hi]
  | cons6 h a p ih =>
    cases j with
    | succ j =>
      rw [splitPart_zero_or i j k low (.cons6 h a p) p 0 rfl (.cons6 h a) rfl (fun _ _ => rfl) rfl]
      simp [ofPart, split, ih]
    | zero =>
      cases i <;>
        simp [ofPart, split, splitSector, opened, has, rangeOf, withRange,
          Part.splitPart, Part.drop, Part.take, Part.cat, spoke, hat, fan1, fan2, fan3, ← half_of]
  | cons7 h a b p ih =>
    cases j with
    | succ j =>
      rw [splitPart_zero_or i j k low (.cons7 h a b p) p 0 rfl (.cons7 h a b) rfl (fun _ _ => rfl) rfl]
      simp [ofPart, split, ih]
    | zero =>
      cases i <;>
        simp [ofPart, split, splitSector, opened, has, rangeOf, withRange,
          Part.splitPart, Part.drop, Part.take, Part.cat, spoke, hat, fan1, fan2, fan3, ← half_of]
  | cons8 h a b c p ih =>
    cases j with
    | succ j =>
      rw [splitPart_zero_or i j k low (.cons8 h a b c p) p 0 rfl (.cons8 h a b c) rfl (fun _ _ => rfl) rfl]
      simp [ofPart, split, ih]
    | zero =>
      cases i <;>
        simp [ofPart, split, splitSector, opened, has, rangeOf, withRange,
          Part.splitPart, Part.drop, Part.take, Part.cat, spoke, hat, fan1, fan2, fan3, ← half_of]

end FourColor.Twin
