import FourColor.Twin.Quizzes

/-!
# The search for a configuration in a part

The original search walks around the hub with a zipper: the sectors before a point, reversed, and
those after it, both for two turns. The program has a number instead, the count of sectors before
that point. `zipper` is the zipper at a number.
-/

set_option linter.unusedSimpArgs false

namespace FourColor.Twin

/-- The program's name for `ZpartLoc`. -/
abbrev Spot := ZpartLoc

structure Dart where
  spot : Spot
  position : ℕ

structure Slot where
  sector : ℕ
  place : Place

def index (size n : ℕ) : ℕ := bif ltb n size then n else n - size

def after (size n : ℕ) : Option ℕ := bif ltb n (2 * size) then some (index size n) else none

def before (size n : ℕ) : Option ℕ := bif eqb n 0 then none else after size (n - 1)

def slotIn : Option ℕ → Place → Option Slot
  | none, _ => none
  | some i, p => some ⟨i, p⟩

def lastFan : Sector → Option Place
  | .plain _ _ => none
  | .six _ _ => some .fan1
  | .seven _ _ _ => some .fan2
  | .eight _ _ _ _ => some .fan3

def secondLastFan : Sector → Option Place
  | .plain _ _ => none
  | .six _ _ => none
  | .seven _ _ _ => some .fan1
  | .eight _ _ _ _ => some .fan2

def thirdLastFan : Sector → Option Place
  | .plain _ _ => none
  | .six _ _ => none
  | .seven _ _ _ => none
  | .eight _ _ _ _ => some .fan1

def slotOf : ℕ → Option Place → Option Slot
  | _, none => none
  | i, some p => some ⟨i, p⟩

def lastSlot : Sectors → Option ℕ → Option Slot
  | _, none => none
  | p, some i => slotOf i (lastFan (sectorAt p i))

def secondLastSlot : Sectors → Option ℕ → Option Slot
  | _, none => none
  | p, some i => slotOf i (secondLastFan (sectorAt p i))

def thirdLastSlot : Sectors → Option ℕ → Option Slot
  | _, none => none
  | p, some i => slotOf i (thirdLastFan (sectorAt p i))

def slotAt : Sectors → Spot → ℕ → Option Slot
  | _, .nil, _ => none
  | _, .hub, _ => none
  | p, .hubl, n => slotIn (before p.length n) .spoke
  | p, .hubr, n => slotIn (after p.length n) .spoke
  | p, .hat, n => slotIn (after p.length n) .hat
  | p, .hatl, n => slotIn (before p.length n) .spoke
  | p, .hatr, n => slotIn (after p.length n) .spoke
  | p, .fan0l, n => slotIn (after p.length n) .hat
  | p, .fan1l, n => lastSlot p (before p.length n)
  | p, .fan2l, n => secondLastSlot p (before p.length n)
  | p, .fan3l, n => thirdLastSlot p (before p.length n)
  | p, .fan0r, n => slotIn (before p.length n) .hat
  | p, .fan1r, n => slotIn (before p.length n) .fan1
  | p, .fan2r, n => slotIn (before p.length n) .fan2
  | p, .fan3r, n => slotIn (before p.length n) .fan3

def hubArity (size : ℕ) : ℕ := bif leb size 8 then size else 9

def rangeIn : Sectors → Option Slot → Range
  | _, none => any
  | p, some s => rangeOf (sectorAt p s.sector) s.place

def isHub : Spot → Bool
  | .hub => true
  | .nil => false
  | .hubl => false
  | .hubr => false
  | .hat => false
  | .hatl => false
  | .hatr => false
  | .fan0l => false
  | .fan1l => false
  | .fan2l => false
  | .fan3l => false
  | .fan0r => false
  | .fan1r => false
  | .fan2r => false
  | .fan3r => false

def rangeAt (p : Sectors) (d : Dart) : Range :=
  bif isHub d.spot then exactly (hubArity p.length) else rangeIn p (slotAt p d.spot d.position)

def back (size n : ℕ) : ℕ := bif eqb n 0 then size - 1 else bif eqb n 1 then size else n - 1

def on (size n : ℕ) : ℕ :=
  bif eqb n (2 * size) then size + 1 else bif eqb (n + 1) (2 * size) then size else n + 1

def fanLeft : Bool → Sector → Spot
  | loose, .plain s _ => bif isFive s then .fan0l else bif loose && eqb s.high 6 then .fan1l else .nil
  | _, .six _ _ => .fan1l
  | _, .seven _ _ _ => .fan2l
  | _, .eight _ _ _ _ => .fan3l

def fanRight : Bool → Sector → Spot
  | loose, .plain s _ => bif isFive s then .fan0r else bif loose && eqb s.high 6 then .fan1r else .nil
  | _, .six _ _ => .fan1r
  | _, .seven _ _ _ => .fan2r
  | _, .eight _ _ _ _ => .fan3r

def leftSpot : Bool → Sectors → Option ℕ → Spot
  | _, _, none => .nil
  | loose, p, some i => fanLeft loose (sectorAt p i)

def rightSpot : Bool → Sectors → Option ℕ → Spot
  | _, _, none => .nil
  | loose, p, some i => fanRight loose (sectorAt p i)

def fanAfter (loose : Bool) (p : Sectors) (n : ℕ) : Spot := leftSpot loose p (after p.length n)
def fanBefore (loose : Bool) (p : Sectors) (n : ℕ) : Spot := rightSpot loose p (before p.length n)

def toLeft : Bool → Sectors → Spot → ℕ → Dart
  | _, _, .nil, n => ⟨.nil, n⟩
  | _, p, .hub, n => ⟨.hubl, back p.length n⟩
  | _, _, .hubl, n => ⟨.hat, n⟩
  | _, p, .hubr, n => ⟨.hubr, on p.length n⟩
  | _, p, .hat, n => ⟨fanAfter false p n, on p.length n⟩
  | loose, p, .hatl, n => ⟨fanBefore loose p n, n⟩
  | _, _, .hatr, n => ⟨.hub, n⟩
  | _, _, .fan0l, n => ⟨.hatr, n⟩
  | _, _, .fan1l, n => ⟨.fan0l, n⟩
  | _, _, .fan2l, n => ⟨.fan1l, n⟩
  | _, _, .fan3l, n => ⟨.fan2l, n⟩
  | _, _, .fan0r, n => ⟨.nil, n⟩
  | _, _, .fan1r, n => ⟨.nil, n⟩
  | _, _, .fan2r, n => ⟨.nil, n⟩
  | _, _, .fan3r, n => ⟨.nil, n⟩

def toRight : Bool → Sectors → Spot → ℕ → Dart
  | _, _, .nil, n => ⟨.nil, n⟩
  | _, p, .hub, n => ⟨.hubr, on p.length n⟩
  | _, p, .hubl, n => ⟨.hubl, back p.length n⟩
  | _, _, .hubr, n => ⟨.hat, n⟩
  | _, p, .hat, n => ⟨fanBefore false p n, n⟩
  | _, _, .hatl, n => ⟨.hub, n⟩
  | loose, p, .hatr, n => ⟨fanAfter loose p n, on p.length n⟩
  | _, _, .fan0l, n => ⟨.nil, n⟩
  | _, _, .fan1l, n => ⟨.nil, n⟩
  | _, _, .fan2l, n => ⟨.nil, n⟩
  | _, _, .fan3l, n => ⟨.nil, n⟩
  | _, p, .fan0r, n => ⟨.hatl, back p.length n⟩
  | _, _, .fan1r, n => ⟨.fan0r, n⟩
  | _, _, .fan2r, n => ⟨.fan1r, n⟩
  | _, _, .fan3r, n => ⟨.fan2r, n⟩

def stepLeft (p : Sectors) (d : Dart) : Dart := toLeft false p d.spot d.position
def stepRight (p : Sectors) (d : Dart) : Dart := toRight false p d.spot d.position
def topLeft (p : Sectors) (d : Dart) : Dart := toLeft true p d.spot d.position
def topRight (p : Sectors) (d : Dart) : Dart := toRight true p d.spot d.position

def hasTop (p : Sectors) (d : Dart) (a : ℕ) : Bool := leb a 8 && eqb (rangeAt p d).high a

def fits : Sectors → Dart → Ask → Bool
  | _, _, .ask0 => true
  | p, d, .ask1 a => hasTop p d a
  | p, d, .askL a q => hasTop p d a && fits p (topLeft p d) q
  | p, d, .askR a q => hasTop p d a && fits p (topRight p d) q
  | p, d, .askLR a l r => hasTop p d a && (fits p (stepLeft p d) l && fits p (stepRight p d) r)
  | p, d, .askLL a q => hasTop p (stepLeft p d) a && fits p (stepLeft p (stepLeft p d)) q
  | p, d, .askRR a q => hasTop p (stepRight p d) a && fits p (stepRight p (stepRight p d)) q

def changed (p : Sectors) (i : ℕ) (place : Place) (r : Range) : Sectors :=
  withRange (sectorAt p i) place r :: (p.drop (i + 1) ++ p.take i)

def cutTo : (Sectors → Bool) → Sectors → ℕ → Place → Option Range → Bool
  | _, _, _, _, none => true
  | f, p, i, place, some r => f (changed p i place r)

def cut (f : Sectors → Bool) (p : Sectors) (i : ℕ) (place : Place) : Bool :=
  cutTo f p i place (lower (rangeOf (sectorAt p i) place))

def cutSlot : (Sectors → Bool) → Sectors → Option Slot → Bool
  | _, _, none => true
  | f, p, some s => cut f p s.sector s.place

def cutDart (f : Sectors → Bool) (p : Sectors) (d : Dart) : Bool := cutSlot f p (slotAt p d.spot d.position)

def cutAll : (Sectors → Bool) → Sectors → Dart → Ask → Bool
  | _, _, _, .ask0 => true
  | f, p, d, .ask1 _ => cutDart f p d
  | f, p, d, .askL _ q => cutDart f p d && cutAll f p (topLeft p d) q
  | f, p, d, .askR _ q => cutDart f p d && cutAll f p (topRight p d) q
  | f, p, d, .askLR _ l r => cutDart f p d && (cutAll f p (stepLeft p d) l && cutAll f p (stepRight p d) r)
  | f, p, d, .askLL _ q => cutDart f p (stepLeft p d) && cutAll f p (stepLeft p (stepLeft p d)) q
  | f, p, d, .askRR _ q => cutDart f p (stepRight p d) && cutAll f p (stepRight p (stepRight p d)) q

def allFit (p : Sectors) (d1 d2 d3 : Dart) (q1 q2 q3 : Ask) : Bool :=
  fits p d3 q3 && (fits p d2 q2 && fits p d1 q1)

def allCut (f : Sectors → Bool) (p : Sectors) (d1 d2 d3 : Dart) (q1 q2 q3 : Ask) : Bool :=
  cutAll f p d1 q1 && (cutAll f p d2 q2 && cutAll f p d3 q3)

def firstFit : (Sectors → Bool) → Sectors → Dart → Dart → Dart → Entries → Bool
  | _, _, _, _, _, .done => false
  | f, p, d1, d2, d3, .more q1 q2 q3 rest =>
      bif allFit p d1 d2 d3 q1 q2 q3 then allCut f p d1 d2 d3 q1 q2 q3 else firstFit f p d1 d2 d3 rest

def isListed (a b c : ℕ) : Bool := leb 5 a && (leb a 11 && (leb b 8 && leb c 8))

def look (t : Table) (f : Sectors → Bool) (p : Sectors) (a b c : ℕ) (d1 d2 d3 : Dart) : Bool :=
  bif isListed a b c then firstFit f p d1 d2 d3 (entriesAt t (place a b c)) else false

def lookSmall (t : Table) (f : Sectors → Bool) (p : Sectors) (a b c : ℕ) (d1 d2 d3 : Dart) : Bool :=
  leb a 8 && look t f p a b c d1 d2 d3

def findsBehind : Table → (Sectors → Bool) → Sectors → ℕ → Sector → Sector → Bool
  | t, f, p, n, .plain s h, next =>
      isFive s &&
        (lookSmall t f p 5 h.high (hat next).high ⟨.hatr, n + 1⟩ ⟨.hatl, n⟩ ⟨.nil, n + 1⟩ &&
          (cut f p (index p.length (n + 1)) .hat && cut f p (index p.length n) .hat))
  | t, f, p, n, .six h a, next =>
      bif lookSmall t f p 6 h.high a.high ⟨.fan0l, n + 1⟩ ⟨.hatl, n⟩ ⟨.nil, n + 1⟩ then
        cut f p (index p.length n) .fan1 && cut f p (index p.length n) .hat
      else lookSmall t f p 6 a.high (hat next).high ⟨.hatr, n + 1⟩ ⟨.fan0r, n + 1⟩ ⟨.nil, n + 1⟩ &&
        (cut f p (index p.length (n + 1)) .hat && cut f p (index p.length n) .fan1)
  | t, f, p, n, .seven h a b, next =>
      bif lookSmall t f p 7 h.high a.high ⟨.fan1l, n + 1⟩ ⟨.hatl, n⟩ ⟨.nil, n + 1⟩ then
        cut f p (index p.length n) .fan1 && cut f p (index p.length n) .hat
      else bif lookSmall t f p 7 a.high b.high ⟨.fan0l, n + 1⟩ ⟨.fan0r, n + 1⟩ ⟨.nil, n + 1⟩ then
        cut f p (index p.length n) .fan2 && cut f p (index p.length n) .fan1
      else lookSmall t f p 7 b.high (hat next).high ⟨.hatr, n + 1⟩ ⟨.fan1r, n + 1⟩ ⟨.nil, n + 1⟩ &&
        (cut f p (index p.length (n + 1)) .hat && cut f p (index p.length n) .fan2)
  | t, f, p, n, .eight h a b c, next =>
      bif lookSmall t f p 8 h.high a.high ⟨.fan2l, n + 1⟩ ⟨.hatl, n⟩ ⟨.nil, n + 1⟩ then
        cut f p (index p.length n) .fan1 && cut f p (index p.length n) .hat
      else bif lookSmall t f p 8 a.high b.high ⟨.fan1l, n + 1⟩ ⟨.fan0r, n + 1⟩ ⟨.nil, n + 1⟩ then
        cut f p (index p.length n) .fan2 && cut f p (index p.length n) .fan1
      else bif lookSmall t f p 8 b.high c.high ⟨.fan0l, n + 1⟩ ⟨.fan1r, n + 1⟩ ⟨.nil, n + 1⟩ then
        cut f p (index p.length n) .fan3 && cut f p (index p.length n) .fan2
      else lookSmall t f p 8 c.high (hat next).high ⟨.hatr, n + 1⟩ ⟨.fan2r, n + 1⟩ ⟨.nil, n + 1⟩ &&
        (cut f p (index p.length (n + 1)) .hat && cut f p (index p.length n) .fan3)

def findsAround (t : Table) (f : Sectors → Bool) (p : Sectors) (n : ℕ) (last here next : Sector) : Bool :=
  leb (spoke here).high 8 &&
    bif look t f p p.length (spoke last).high (spoke here).high
        ⟨.hubr, n + 1⟩ ⟨.hubl, back p.length n⟩ ⟨.hat, n⟩ then
      cut f p (index p.length n) .spoke && cut f p (index p.length (n - 1)) .spoke
    else bif lookSmall t f p (spoke here).high (spoke last).high (hat here).high
        ⟨fanAfter true p n, n + 1⟩ ⟨.hub, n⟩ ⟨fanBefore true p n, n⟩ then
      cut f p (index p.length n) .hat &&
        (cut f p (index p.length (n - 1)) .spoke && cut f p (index p.length n) .spoke)
    else findsBehind t f p n here next

def findsAt (t : Table) (f : Sectors → Bool) (p : Sectors) (n : ℕ) : Bool :=
  findsAround t f p n (sectorAt p (index p.length (n - 1))) (sectorAt p (index p.length n))
    (sectorAt p (index p.length (n + 1)))

def findsFrom : Table → (Sectors → Bool) → Sectors → ℕ → ℕ → Bool
  | _, _, _, _, 0 => false
  | t, f, p, n, left + 1 => findsAt t f p n || findsFrom t f p (n + 1) left

def finds : Table → ℕ → Sectors → Bool
  | _, 0, _ => false
  | t, fuel + 1, p => findsFrom t (finds t fuel) p (p.length - 1) p.length

/-- The program's test that every map that fits a part holds a configuration. -/
def isReduciblePart (t : Table) (p : Sectors) : Bool :=
  leb 5 p.length && (leb p.length 11 && finds t (p.length * 12) p)

/-! ### Lists for parts -/

theorem ofRange_inj {a b : PRange} (h : ofRange a = ofRange b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [ofRange, PRange.lo, PRange.hi] at h)

theorem ofPart_inj {p q : Part} (h : ofPart p = ofPart q) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> first | rfl | (simp [ofPart] at h)
  | _ =>
    rename_i ih
    cases q <;> simp only [ofPart, List.cons.injEq, reduceCtorEq, false_and, Sector.plain.injEq, Sector.six.injEq,
      Sector.seven.injEq, Sector.eight.injEq] at h
    rw [ih h.2]
    simp only [and_assoc] at h
    simp only [Part.cons.injEq, Part.cons6.injEq, Part.cons7.injEq, Part.cons8.injEq, and_true]
    first
      | exact ⟨ofRange_inj h.1, ofRange_inj h.2.1⟩
      | exact ⟨ofRange_inj h.1, ofRange_inj h.2.1, ofRange_inj h.2.2.1⟩
      | exact ⟨ofRange_inj h.1, ofRange_inj h.2.1, ofRange_inj h.2.2.1, ofRange_inj h.2.2.2.1⟩

theorem catrev_of (p q : Part) : ofPart (p.catrev q) = (ofPart p).reverse ++ ofPart q := by
  induction p generalizing q with
  | nil => rfl
  | _ => simp_all [ofPart, Part.catrev]

theorem rev_of (p : Part) : ofPart p.rev = (ofPart p).reverse := by
  rw [Part.rev, catrev_of]; simp [ofPart]

theorem shift_of (p q : Part) : ofPart (Part.shift p q) = (ofPart p).take 1 ++ ofPart q := by
  rw [Part.shift, ← append_of, ← take_of]

theorem sectorAt_eq (p : Sectors) (n : ℕ) : sectorAt p n = p[n]?.getD nothing := by
  induction p generalizing n with
  | nil => rfl
  | cons x p ih => cases n <;> simp [sectorAt, ih]

/-- The sector that a part starts with. -/
def top (p : Part) : Sector := sectorAt (ofPart p) 0

theorem spoke_top (p : Part) : spoke (top p) = ofRange p.spoke := by cases p <;> rfl
theorem hat_top (p : Part) : hat (top p) = ofRange p.hat := by cases p <;> rfl
theorem fan1_top (p : Part) : fan1 (top p) = ofRange p.fan1R := by cases p <;> rfl
theorem fan2_top (p : Part) : fan2 (top p) = ofRange p.fan2R := by cases p <;> rfl
theorem fan3_top (p : Part) : fan3 (top p) = ofRange p.fan3R := by cases p <;> rfl

theorem ofPart_eq_nil {p : Part} : ofPart p = [] ↔ p = .nil := by cases p <;> simp [ofPart]

theorem index_lt {m n : ℕ} (h : n < 2 * m) : index m n < m := by
  simp only [index, ltb_eq, cond_eq_ite, decide_eq_true_eq]; split_ifs <;> omega

theorem reverse_take (w : Sectors) {n : ℕ} (h : n < w.length) :
    (w.take (n + 1)).reverse = w[n] :: (w.take n).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; simp

section Zipper

variable (p : Part)

/-- The sectors after `n` ones, for two turns in all. -/
def rest (n : ℕ) : Part := (p.cat p).drop n

/-- The `n` sectors before, from last to first. -/
def done (n : ℕ) : Part := ((p.cat p).take n).rev

theorem rest_of (n : ℕ) : ofPart (rest p n) = (ofPart p ++ ofPart p).drop n := by
  rw [rest, ← drop_of, append_of]

theorem done_of (n : ℕ) : ofPart (done p n) = ((ofPart p ++ ofPart p).take n).reverse := by
  rw [done, rev_of, ← take_of, append_of]

theorem size_done {n : ℕ} (h : n ≤ 2 * p.size) : (done p n).size = n := by
  rw [← length_of, done_of]; simp [length_of]; omega

theorem size_rest (n : ℕ) : (rest p n).size = 2 * p.size - n := by
  rw [← length_of, rest_of]; simp [length_of]; omega

theorem done_size : done p p.size = p.rev := by
  apply ofPart_inj; rw [done_of, rev_of, ← length_of]; simp

theorem rest_size : rest p p.size = p := by
  apply ofPart_inj; rw [rest_of, ← length_of]; simp

theorem drop_rest (n : ℕ) : (rest p n).drop 1 = rest p (n + 1) := by
  apply ofPart_inj; rw [← drop_of, rest_of, rest_of, List.drop_drop]

theorem length_twice : (ofPart p ++ ofPart p).length = 2 * p.size := by simp [length_of]; omega

theorem drop_done {n : ℕ} (h : n + 1 ≤ 2 * p.size) : (done p (n + 1)).drop 1 = done p n := by
  apply ofPart_inj
  rw [← drop_of, done_of, done_of, reverse_take _ (by rw [length_twice]; omega)]; rfl

theorem shift_rest {n : ℕ} (h : n < 2 * p.size) : Part.shift (rest p n) (done p n) = done p (n + 1) := by
  apply ofPart_inj
  rw [shift_of, rest_of, done_of, done_of, reverse_take _ (by rw [length_twice]; omega),
    List.drop_eq_getElem_cons (by rw [length_twice]; omega)]; rfl

theorem shift_done {n : ℕ} (h : n < 2 * p.size) : Part.shift (done p (n + 1)) (rest p (n + 1)) = rest p n := by
  apply ofPart_inj
  rw [shift_of, rest_of, rest_of, done_of, reverse_take _ (by rw [length_twice]; omega),
    List.drop_eq_getElem_cons (i := n) (by rw [length_twice]; omega)]; rfl

theorem sector_twice {n : ℕ} (h : n < 2 * p.size) :
    sectorAt (ofPart p ++ ofPart p) n = sectorAt (ofPart p) (index (ofPart p).length n) := by
  have hl := length_of p
  simp only [sectorAt_eq, index, ltb_eq, cond_eq_ite, decide_eq_true_eq]
  split_ifs with h1
  · rw [List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (by omega)]

theorem top_rest {n : ℕ} (h : n < 2 * p.size) :
    top (rest p n) = sectorAt (ofPart p) (index (ofPart p).length n) := by
  rw [← sector_twice p h, top, rest_of, sectorAt_eq, sectorAt_eq]; simp

theorem top_done {n : ℕ} (h : n < 2 * p.size) :
    top (done p (n + 1)) = sectorAt (ofPart p) (index (ofPart p).length n) := by
  have hl : n < (ofPart p ++ ofPart p).length := by rw [length_twice]; omega
  rw [← sector_twice p h, top, done_of, reverse_take _ hl, sectorAt_eq _ n, List.getElem?_eq_getElem hl]; rfl

theorem rest_end : rest p (2 * p.size) = .nil := by
  rw [← ofPart_eq_nil, rest_of]; simp [length_of]; omega

theorem done_zero : done p 0 = .nil := by
  rw [← ofPart_eq_nil, done_of]; simp

theorem rest_ne {n : ℕ} (h : n < 2 * p.size) : rest p n ≠ .nil := by
  intro e; have := size_rest p n; rw [e] at this; simp [Part.size] at this; omega

theorem done_ne {n : ℕ} (h : n < 2 * p.size) : done p (n + 1) ≠ .nil := by
  intro e; have := size_done p (n := n + 1) (by omega); rw [e] at this; simp [Part.size] at this

/-- The zipper at a dart. -/
def zipper (d : Dart) : Zpart := ⟨d.spot, done p d.position, rest p d.position⟩

/-- What a function reads off the sector after a position. -/
theorem after_cases {n : ℕ} (h : n ≤ 2 * p.size) :
    (after (ofPart p).length n = none ∧ rest p n = .nil) ∨
      (n < 2 * p.size ∧ after (ofPart p).length n = some (index (ofPart p).length n)) := by
  rcases Nat.lt_or_ge n (2 * p.size) with h' | h'
  · exact .inr ⟨h', by simp [after, length_of, h']⟩
  · obtain rfl : n = 2 * p.size := by omega
    exact .inl ⟨by simp [after, length_of], rest_end p⟩

theorem before_cases {n : ℕ} (h : n ≤ 2 * p.size) :
    (before (ofPart p).length n = none ∧ n = 0) ∨
      (∃ k, n = k + 1 ∧ k < 2 * p.size ∧ before (ofPart p).length n = some (index (ofPart p).length k)) := by
  rcases n with _ | k
  · exact .inl ⟨by simp [before], rfl⟩
  · refine .inr ⟨k, rfl, by omega, ?_⟩
    simp [before, after, length_of]; omega

theorem range_rest {n : ℕ} (h : n ≤ 2 * p.size) (i : Place) :
    rangeIn (ofPart p) (slotIn (after (ofPart p).length n) i) = rangeOf (top (rest p n)) i := by
  rcases after_cases p h with ⟨e, e'⟩ | ⟨h', e⟩
  · rw [e, e']; cases i <;> rfl
  · rw [e, top_rest p h']; rfl

theorem range_done {n : ℕ} (h : n ≤ 2 * p.size) (i : Place) :
    rangeIn (ofPart p) (slotIn (before (ofPart p).length n) i) = rangeOf (top (done p n)) i := by
  rcases before_cases p h with ⟨e, rfl⟩ | ⟨k, rfl, h', e⟩
  · rw [e, done_zero]; cases i <;> rfl
  · rw [e, top_done p h']; rfl

theorem hubRange_of {a : QArity} : exactly (hubArity a.toNat) = ofRange (hubRange a) := by cases a <;> rfl

theorem rangeAt_of {a : QArity} (ha : p.size = a.toNat) (d : Dart) (h : d.position ≤ 2 * p.size) :
    rangeAt (ofPart p) d = ofRange (zrange a (zipper p d)) := by
  obtain ⟨s, n⟩ := d
  cases s <;> simp only [rangeAt, isHub, cond_true, cond_false, slotAt, zipper, zrange, range_rest p h, range_done p h, rangeOf,
    spoke_top, hat_top, fan1_top, fan2_top, fan3_top]
  · rfl
  · rw [length_of, ha, hubRange_of]
  all_goals
    rcases before_cases p h with ⟨e, rfl⟩ | ⟨k, rfl, h', e⟩
    · rw [e, done_zero]; rfl
    · rw [e]
      simp only [lastSlot, secondLastSlot, thirdLastSlot]
      have ht := top_done p h'
      cases hq : done p (k + 1) <;> rw [hq] at ht <;>
        simp only [top, ofPart, sectorAt, nothing] at ht <;>
        simp [← ht, lastFan, secondLastFan, thirdLastFan, slotOf, rangeIn, rangeOf, fan1, fan2, fan3, any_of, Part.fan1L,
          Part.fan2L, Part.fan3L]

/-! ### Steps -/

theorem back_le {n : ℕ} (h : n ≤ 2 * p.size) (hp : 0 < p.size) : back (ofPart p).length n ≤ 2 * p.size := by
  simp only [back, length_of, eqb_eq, cond_eq_ite, decide_eq_true_eq]; split_ifs <;> omega

theorem on_le {n : ℕ} (h : n ≤ 2 * p.size) (hp : 0 < p.size) : on (ofPart p).length n ≤ 2 * p.size := by
  simp only [on, length_of, eqb_eq, cond_eq_ite, decide_eq_true_eq]; split_ifs <;> omega

theorem shiftl_of (hp : 0 < p.size) (z : Spot) (s : Spot) {n : ℕ} (h : n ≤ 2 * p.size) :
    zshiftl p.rev p z ⟨s, done p n, rest p n⟩ = zipper p ⟨z, back (ofPart p).length n⟩ := by
  simp only [zshiftl, zipper, back, length_of, eqb_eq, cond_eq_ite, decide_eq_true_eq, size_done p h]
  rcases n with _ | _ | n
  · have h1 : p.size - 1 + 1 = p.size := by omega
    have e1 := drop_done p (n := p.size - 1) (by omega)
    have e2 := shift_done p (n := p.size - 1) (by omega)
    rw [h1, done_size] at e1 e2
    rw [rest_size] at e2
    simp [done_zero, e1, e2]
  · simp [done_ne p (n := 0) (by omega), done_size, rest_size]
  · simp [done_ne p (n := n + 1) (by omega), drop_done p (n := n + 1) h, shift_done p (n := n + 1) (by omega)]

theorem shiftr_of (hp : 0 < p.size) (z : Spot) (s : Spot) {n : ℕ} (h : n ≤ 2 * p.size) :
    zshiftr p.rev p z ⟨s, done p n, rest p n⟩ = zipper p ⟨z, on (ofPart p).length n⟩ := by
  simp only [zshiftr, zipper, on, length_of, eqb_eq, cond_eq_ite, decide_eq_true_eq, size_rest p n]
  rcases Nat.lt_or_ge n (2 * p.size) with h' | h'
  · rw [if_neg (rest_ne p h'), if_neg (show ¬ n = 2 * p.size by omega)]
    by_cases h1 : n + 1 = 2 * p.size
    · rw [if_pos (by omega), if_pos h1, done_size, rest_size]
    · rw [if_neg (by omega), if_neg h1, shift_rest p h', drop_rest]
  · obtain rfl : n = 2 * p.size := by omega
    have e1 := drop_rest p p.size
    have e2 := shift_rest p (n := p.size) (by omega)
    rw [rest_size] at e1 e2
    rw [done_size] at e2
    simp [rest_end, e1, e2]

theorem fanLeft_of (q : Part) (hq : q ≠ .nil) : fanLeft false (top q) = zfanL q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons s h q => cases s <;> rfl
  | _ => rfl

theorem fanRight_of (q : Part) (hq : q ≠ .nil) : fanRight false (top q) = zfanR q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons s h q => cases s <;> rfl
  | _ => rfl

theorem fanLeft_top (q : Part) (hq : q ≠ .nil) : fanLeft true (top q) = zfanLt q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons s h q => cases s <;> rfl
  | _ => rfl

theorem fanRight_top (q : Part) (hq : q ≠ .nil) : fanRight true (top q) = zfanRt q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons s h q => cases s <;> rfl
  | _ => rfl

theorem fanAfter_eq {n : ℕ} (h : n ≤ 2 * p.size) (loose : Bool) :
    fanAfter loose (ofPart p) n = if rest p n = .nil then .nil else fanLeft loose (top (rest p n)) := by
  rcases after_cases p h with ⟨e, e'⟩ | ⟨h', e⟩
  · simp [fanAfter, e, e', leftSpot]
  · rw [if_neg (rest_ne p h'), fanAfter, e, top_rest p h']; rfl

theorem fanBefore_eq {n : ℕ} (h : n ≤ 2 * p.size) (loose : Bool) :
    fanBefore loose (ofPart p) n = if done p n = .nil then .nil else fanRight loose (top (done p n)) := by
  rcases before_cases p h with ⟨e, rfl⟩ | ⟨k, rfl, h', e⟩
  · simp [fanBefore, e, done_zero, rightSpot]
  · rw [if_neg (done_ne p h'), fanBefore, e, top_done p h']; rfl

theorem fanAfter_of {n : ℕ} (h : n ≤ 2 * p.size) : fanAfter false (ofPart p) n = zfanL (rest p n) := by
  rw [fanAfter_eq p h]; split
  · rename_i e; rw [e]; rfl
  · rename_i e; exact fanLeft_of _ e

theorem fanAfter_top {n : ℕ} (h : n ≤ 2 * p.size) : fanAfter true (ofPart p) n = zfanLt (rest p n) := by
  rw [fanAfter_eq p h]; split
  · rename_i e; rw [e]; rfl
  · rename_i e; exact fanLeft_top _ e

theorem fanBefore_of {n : ℕ} (h : n ≤ 2 * p.size) : fanBefore false (ofPart p) n = zfanR (done p n) := by
  rw [fanBefore_eq p h]; split
  · rename_i e; rw [e]; rfl
  · rename_i e; exact fanRight_of _ e

theorem fanBefore_top {n : ℕ} (h : n ≤ 2 * p.size) : fanBefore true (ofPart p) n = zfanRt (done p n) := by
  rw [fanBefore_eq p h]; split
  · rename_i e; rw [e]; rfl
  · rename_i e; exact fanRight_top _ e

variable (hp : 0 < p.size)
include hp

theorem stepLeft_of (d : Dart) (h : d.position ≤ 2 * p.size) :
    zipper p (stepLeft (ofPart p) d) = zstepL p.rev p (zipper p d) := by
  obtain ⟨s, n⟩ := d
  cases s <;> simp only [stepLeft, toLeft, zstepL, zipper, shiftl_of p hp _ _ h, shiftr_of p hp _ _ h, fanAfter_of p h,
    fanBefore_of p h]

theorem stepRight_of (d : Dart) (h : d.position ≤ 2 * p.size) :
    zipper p (stepRight (ofPart p) d) = zstepR p.rev p (zipper p d) := by
  obtain ⟨s, n⟩ := d
  cases s <;> simp only [stepRight, toRight, zstepR, zipper, shiftl_of p hp _ _ h, shiftr_of p hp _ _ h, fanAfter_of p h,
    fanBefore_of p h]

theorem topLeft_of (d : Dart) (h : d.position ≤ 2 * p.size) :
    zipper p (topLeft (ofPart p) d) = zstepLt p.rev p (zipper p d) := by
  obtain ⟨s, n⟩ := d
  cases s <;> simp only [topLeft, toLeft, zstepLt, zstepL, zipper, shiftl_of p hp _ _ h, shiftr_of p hp _ _ h,
    fanAfter_of p h, fanBefore_top p h]

theorem topRight_of (d : Dart) (h : d.position ≤ 2 * p.size) :
    zipper p (topRight (ofPart p) d) = zstepRt p.rev p (zipper p d) := by
  obtain ⟨s, n⟩ := d
  cases s <;> simp only [topRight, toRight, zstepRt, zstepR, zipper, shiftl_of p hp _ _ h, shiftr_of p hp _ _ h,
    fanAfter_top p h, fanBefore_of p h]

theorem toLeft_le (b : Bool) (s : Spot) {n : ℕ} (h : n ≤ 2 * p.size) :
    (toLeft b (ofPart p) s n).position ≤ 2 * p.size := by
  cases s <;> first | exact h | exact back_le p h hp | exact on_le p h hp

theorem toRight_le (b : Bool) (s : Spot) {n : ℕ} (h : n ≤ 2 * p.size) :
    (toRight b (ofPart p) s n).position ≤ 2 * p.size := by
  cases s <;> first | exact h | exact back_le p h hp | exact on_le p h hp

omit hp in
theorem hasTop_of {a : QArity} (ha : p.size = a.toNat) (d : Dart) (h : d.position ≤ 2 * p.size) (b : QArity) :
    hasTop (ofPart p) d b.toNat = true ↔ Fitqa (zrange a (zipper p d)) b := by
  rw [hasTop, rangeAt_of p ha d h]
  generalize zrange a (zipper p d) = r
  cases r <;> cases b <;> decide

theorem stepLeft_le {d : Dart} (h : d.position ≤ 2 * p.size) : (stepLeft (ofPart p) d).position ≤ 2 * p.size :=
  toLeft_le p hp _ _ h
theorem stepRight_le {d : Dart} (h : d.position ≤ 2 * p.size) : (stepRight (ofPart p) d).position ≤ 2 * p.size :=
  toRight_le p hp _ _ h
theorem topLeft_le {d : Dart} (h : d.position ≤ 2 * p.size) : (topLeft (ofPart p) d).position ≤ 2 * p.size :=
  toLeft_le p hp _ _ h
theorem topRight_le {d : Dart} (h : d.position ≤ 2 * p.size) : (topRight (ofPart p) d).position ≤ 2 * p.size :=
  toRight_le p hp _ _ h

theorem fits_of {a : QArity} (ha : p.size = a.toNat) (q : Question) (d : Dart) (h : d.position ≤ 2 * p.size) :
    fits (ofPart p) d (ofAsk q) = true ↔ Fitqzp a p.rev p (zipper p d) q := by
  have l1 := @stepLeft_le p hp
  have l2 := @stepRight_le p hp
  have l3 := @topLeft_le p hp
  have l4 := @topRight_le p hp
  induction q generalizing d with
  | ask0 => simp [ofAsk, fits, Fitqzp]
  | ask1 b => rw [ofAsk, fits, hasTop_of p ha d h, Fitqzp]
  | askL b q ih =>
    rw [ofAsk, fits, Bool.and_eq_true]
    exact (and_congr (hasTop_of p ha d h b) (ih _ (l3 h))).trans (by rw [topLeft_of p hp d h, Fitqzp])
  | askR b q ih =>
    rw [ofAsk, fits, Bool.and_eq_true]
    exact (and_congr (hasTop_of p ha d h b) (ih _ (l4 h))).trans (by rw [topRight_of p hp d h, Fitqzp])
  | askLR b l r ihl ihr =>
    rw [ofAsk, fits, Bool.and_eq_true, Bool.and_eq_true]
    exact (and_congr (hasTop_of p ha d h b) (and_congr (ihl _ (l1 h)) (ihr _ (l2 h)))).trans
      (by rw [stepLeft_of p hp d h, stepRight_of p hp d h, Fitqzp])
  | askLL b q ih =>
    rw [ofAsk, fits, Bool.and_eq_true]
    exact (and_congr (hasTop_of p ha _ (l1 h) b) (ih _ (l1 (l1 h)))).trans
      (by rw [stepLeft_of p hp _ (l1 h), stepLeft_of p hp d h, Fitqzp])
  | askRR b q ih =>
    rw [ofAsk, fits, Bool.and_eq_true]
    exact (and_congr (hasTop_of p ha _ (l2 h) b) (ih _ (l2 (l2 h)))).trans
      (by rw [stepRight_of p hp _ (l2 h), stepRight_of p hp d h, Fitqzp])

/-! ### Cuts -/

section Cuts

variable (f : Sectors → Bool) (g : Part → Bool) {a : QArity} (ha : p.size = a.toNat)
  (hfg : ∀ q : Part, q.size = p.size → f (ofPart q) = g q)

omit p hp in
theorem around_eq (w : Sectors) {n : ℕ} (h : n < 2 * w.length) :
    ((w ++ w).drop (n + 1) ++ w).take (w.length - 1) = w.drop (index w.length n + 1) ++ w.take (index w.length n) := by
  simp only [index, ltb_eq, cond_eq_ite, decide_eq_true_eq]
  split_ifs with h1
  · rw [List.drop_append_of_le_length (by omega), List.append_assoc, List.take_append, List.take_of_length_le (by simp; omega),
      List.take_append_of_le_length (by simp; omega)]
    congr 2; simp; omega
  · have e : n + 1 = w.length + (n - w.length + 1) := by omega
    rw [e, ← List.drop_drop, List.drop_left, List.take_append, List.take_of_length_le (by simp; omega)]
    congr 2; simp; omega

theorem changed_eq {n : ℕ} (h : n < 2 * p.size) (x : Sector) :
    (x :: ofPart (rest p (n + 1)) ++ ofPart p).take p.size =
      x :: ((ofPart p).drop (index (ofPart p).length n + 1) ++ (ofPart p).take (index (ofPart p).length n)) := by
  have h' := around_eq (w := ofPart p) (n := n) (by rw [length_of]; exact h)
  rw [← h', rest_of, length_of]
  obtain ⟨m, hm⟩ : ∃ m, p.size = m + 1 := ⟨p.size - 1, by omega⟩
  rw [hm]; simp

include ha hfg in
/-- Cutting the range at one place of the sector `i`. -/
theorem redPcons_of {n : ℕ} (h : n < 2 * p.size) (i : Place) (c : PRange → Part → Part) (r : PRange)
    (hr : rangeOf (sectorAt (ofPart p) (index (ofPart p).length n)) i = ofRange r)
    (hc : ∀ s q, ofPart (c s q) =
      withRange (sectorAt (ofPart p) (index (ofPart p).length n)) i (ofRange s) :: ofPart q) :
    redPcons g a p c r (rest p (n + 1)) = cut f (ofPart p) (index (ofPart p).length n) i := by
  have key : ∀ s, g (Part.take a.toNat ((c s (rest p (n + 1))).cat p)) =
      f (changed (ofPart p) (index (ofPart p).length n) i (ofRange s)) := by
    intro s
    have e : ofPart (Part.take a.toNat ((c s (rest p (n + 1))).cat p)) =
        changed (ofPart p) (index (ofPart p).length n) i (ofRange s) := by
      rw [← ha, ← take_of, ← append_of, hc, changed_eq p hp h]; rfl
    rw [← e, hfg]
    rw [← length_of, e, changed, List.length_cons, List.length_append, List.length_drop, List.length_take, length_of]
    have := index_lt h; omega
  rw [cut, hr]
  cases r <;> first | exact key _ | rfl

/-- A part that starts with the sector `i`, by what kind of sector it is. -/
theorem top_split (q : Part) (hq : q ≠ .nil) : ofPart q = top q :: ofPart (q.drop 1) := by
  cases q <;> first | exact absurd rfl hq | simp [ofPart, top, sectorAt, Part.drop]

include ha hfg

theorem poprSpoke_of {n : ℕ} (h : n < 2 * p.size) :
    redPoprSpoke g a p (rest p n) = cut f (ofPart p) (index (ofPart p).length n) .spoke := by
  have ht := top_rest p h; have hd := drop_rest p n
  cases hq : rest p n <;> rw [hq] at ht hd <;> simp only [Part.drop] at hd
  · exact absurd hq (rest_ne p h)
  · subst hd; (rw [redPoprSpoke]; refine redPcons_of p hp f g ha hfg h _ _ _ ?_ (fun _ _ => ?_) <;> rw [← ht] <;> rfl)
  all_goals exact (show true = _ by rw [cut, ← ht]; rfl)

theorem poprHat_of {n : ℕ} (h : n < 2 * p.size) :
    redPoprHat g a p (rest p n) = cut f (ofPart p) (index (ofPart p).length n) .hat := by
  have ht := top_rest p h; have hd := drop_rest p n
  cases hq : rest p n <;> rw [hq] at ht hd <;> simp only [Part.drop] at hd
  · exact absurd hq (rest_ne p h)
  all_goals subst hd; (rw [redPoprHat]; refine redPcons_of p hp f g ha hfg h _ _ _ ?_ (fun _ _ => ?_) <;> rw [← ht] <;> rfl)

theorem poplSpoke_of {n : ℕ} (h : n < 2 * p.size) :
    redPoplSpoke g a p (done p (n + 1)) (rest p (n + 1)) = cut f (ofPart p) (index (ofPart p).length n) .spoke := by
  have ht := top_done p h
  cases hq : done p (n + 1) <;> rw [hq] at ht
  · exact absurd hq (done_ne p h)
  · (rw [redPoplSpoke]; refine redPcons_of p hp f g ha hfg h _ _ _ ?_ (fun _ _ => ?_) <;> rw [← ht] <;> rfl)
  all_goals exact (show true = _ by rw [cut, ← ht]; rfl)

theorem poplHat_of {n : ℕ} (h : n < 2 * p.size) :
    redPoplHat g a p (done p (n + 1)) (rest p (n + 1)) = cut f (ofPart p) (index (ofPart p).length n) .hat := by
  have ht := top_done p h
  cases hq : done p (n + 1) <;> rw [hq] at ht
  · exact absurd hq (done_ne p h)
  all_goals (rw [redPoplHat]; refine redPcons_of p hp f g ha hfg h _ _ _ ?_ (fun _ _ => ?_) <;> rw [← ht] <;> rfl)

theorem poplFan1_of {n : ℕ} (h : n < 2 * p.size) :
    redPoplFan1R g a p (done p (n + 1)) (rest p (n + 1)) = cut f (ofPart p) (index (ofPart p).length n) .fan1 := by
  have ht := top_done p h
  cases hq : done p (n + 1) <;> rw [hq] at ht
  · exact absurd hq (done_ne p h)
  · exact (show true = _ by rw [cut, ← ht]; rfl)
  all_goals (rw [redPoplFan1R]; refine redPcons_of p hp f g ha hfg h _ _ _ ?_ (fun _ _ => ?_) <;> rw [← ht] <;> rfl)

theorem poplFan2_of {n : ℕ} (h : n < 2 * p.size) :
    redPoplFan2R g a p (done p (n + 1)) (rest p (n + 1)) = cut f (ofPart p) (index (ofPart p).length n) .fan2 := by
  have ht := top_done p h
  cases hq : done p (n + 1) <;> rw [hq] at ht
  · exact absurd hq (done_ne p h)
  · exact (show true = _ by rw [cut, ← ht]; rfl)
  · exact (show true = _ by rw [cut, ← ht]; rfl)
  all_goals (rw [redPoplFan2R]; refine redPcons_of p hp f g ha hfg h _ _ _ ?_ (fun _ _ => ?_) <;> rw [← ht] <;> rfl)

theorem poplFan3_of {n : ℕ} (h : n < 2 * p.size) :
    redPoplFan3R g a p (done p (n + 1)) (rest p (n + 1)) = cut f (ofPart p) (index (ofPart p).length n) .fan3 := by
  have ht := top_done p h
  cases hq : done p (n + 1) <;> rw [hq] at ht
  · exact absurd hq (done_ne p h)
  · exact (show true = _ by rw [cut, ← ht]; rfl)
  · exact (show true = _ by rw [cut, ← ht]; rfl)
  · exact (show true = _ by rw [cut, ← ht]; rfl)
  all_goals (rw [redPoplFan3R]; refine redPcons_of p hp f g ha hfg h _ _ _ ?_ (fun _ _ => ?_) <;> rw [← ht] <;> rfl)

theorem poplFan1L_of {n : ℕ} (h : n < 2 * p.size) :
    redPoplFan1L g a p (done p (n + 1)) (rest p (n + 1)) =
      cutSlot f (ofPart p) (lastSlot (ofPart p) (some (index (ofPart p).length n))) := by
  have ht := top_done p h
  cases hq : done p (n + 1) <;> rw [hq] at ht
  · exact absurd hq (done_ne p h)
  · rw [lastSlot, ← ht]; rfl
  all_goals
    rw [lastSlot, ← ht]
    (rw [redPoplFan1L]; refine redPcons_of p hp f g ha hfg h _ _ _ ?_ (fun _ _ => ?_) <;> rw [← ht] <;> rfl)

theorem poplFan2L_of {n : ℕ} (h : n < 2 * p.size) :
    redPoplFan2L g a p (done p (n + 1)) (rest p (n + 1)) =
      cutSlot f (ofPart p) (secondLastSlot (ofPart p) (some (index (ofPart p).length n))) := by
  have ht := top_done p h
  cases hq : done p (n + 1) <;> rw [hq] at ht
  · exact absurd hq (done_ne p h)
  · rw [secondLastSlot, ← ht]; rfl
  · rw [secondLastSlot, ← ht]; rfl
  all_goals
    rw [secondLastSlot, ← ht]
    (rw [redPoplFan2L]; refine redPcons_of p hp f g ha hfg h _ _ _ ?_ (fun _ _ => ?_) <;> rw [← ht] <;> rfl)

theorem poplFan3L_of {n : ℕ} (h : n < 2 * p.size) :
    redPoplFan3L g a p (done p (n + 1)) (rest p (n + 1)) =
      cutSlot f (ofPart p) (thirdLastSlot (ofPart p) (some (index (ofPart p).length n))) := by
  have ht := top_done p h
  cases hq : done p (n + 1) <;> rw [hq] at ht
  · exact absurd hq (done_ne p h)
  · rw [thirdLastSlot, ← ht]; rfl
  · rw [thirdLastSlot, ← ht]; rfl
  · rw [thirdLastSlot, ← ht]; rfl
  all_goals
    rw [thirdLastSlot, ← ht]
    (rw [redPoplFan3L]; refine redPcons_of p hp f g ha hfg h _ _ _ ?_ (fun _ _ => ?_) <;> rw [← ht] <;> rfl)

theorem cutDart_of (d : Dart) (h : d.position ≤ 2 * p.size) :
    cutDart f (ofPart p) d = redPop g a p (zipper p d) := by
  obtain ⟨s, n⟩ := d
  change n ≤ 2 * p.size at h
  have hr : ∀ i, (i = .spoke ∨ i = .hat) → cutSlot f (ofPart p) (slotIn (after (ofPart p).length n) i) =
      if i = .spoke then redPoprSpoke g a p (rest p n) else redPoprHat g a p (rest p n) := by
    intro i hi
    rcases after_cases p h with ⟨e, e'⟩ | ⟨h', e⟩
    · rw [e, e']; rcases hi with rfl | rfl <;> rfl
    · rw [e]
      rcases hi with rfl | rfl
      · exact (poprSpoke_of p hp f g ha hfg h').symm
      · exact (poprHat_of p hp f g ha hfg h').symm
  rcases before_cases p h with ⟨e, hn⟩ | ⟨k, hk, h', e⟩
  · cases s <;> simp only [cutDart, slotAt, zipper, redPop, e]
    case hubr => exact hr _ (.inl rfl)
    case hat => exact hr _ (.inr rfl)
    case hatr => exact hr _ (.inl rfl)
    case fan0l => exact hr _ (.inr rfl)
    all_goals first | rfl | (rw [hn, done_zero]; rfl)
  · cases s <;> simp only [cutDart, slotAt, zipper, redPop, e]
    case hubr => exact hr _ (.inl rfl)
    case hat => exact hr _ (.inr rfl)
    case hatr => exact hr _ (.inl rfl)
    case fan0l => exact hr _ (.inr rfl)
    all_goals first
      | rfl
      | (rw [hk]; exact (poplSpoke_of p hp f g ha hfg h').symm)
      | (rw [hk]; exact (poplHat_of p hp f g ha hfg h').symm)
      | (rw [hk]; exact (poplFan1_of p hp f g ha hfg h').symm)
      | (rw [hk]; exact (poplFan2_of p hp f g ha hfg h').symm)
      | (rw [hk]; exact (poplFan3_of p hp f g ha hfg h').symm)
      | (rw [hk]; exact (poplFan1L_of p hp f g ha hfg h').symm)
      | (rw [hk]; exact (poplFan2L_of p hp f g ha hfg h').symm)
      | (rw [hk]; exact (poplFan3L_of p hp f g ha hfg h').symm)

theorem cutAll_of (q : Question) (d : Dart) (h : d.position ≤ 2 * p.size) :
    cutAll f (ofPart p) d (ofAsk q) = redPopqzp g a p.rev p (zipper p d) q := by
  have l1 := @stepLeft_le p hp
  have l2 := @stepRight_le p hp
  have l3 := @topLeft_le p hp
  have l4 := @topRight_le p hp
  have hc := cutDart_of p hp f g ha hfg
  induction q generalizing d with
  | ask0 => rfl
  | ask1 b => exact hc d h
  | askL b q ih => rw [ofAsk, cutAll, hc d h, ih _ (l3 h), topLeft_of p hp d h, redPopqzp]
  | askR b q ih => rw [ofAsk, cutAll, hc d h, ih _ (l4 h), topRight_of p hp d h, redPopqzp]
  | askLR b l r ihl ihr =>
    rw [ofAsk, cutAll, hc d h, ihl _ (l1 h), ihr _ (l2 h), stepLeft_of p hp d h, stepRight_of p hp d h, redPopqzp,
      Bool.and_assoc]
  | askLL b q ih =>
    rw [ofAsk, cutAll, hc _ (l1 h), ih _ (l1 (l1 h)), stepLeft_of p hp _ (l1 h), stepLeft_of p hp d h, redPopqzp]
  | askRR b q ih =>
    rw [ofAsk, cutAll, hc _ (l2 h), ih _ (l2 (l2 h)), stepRight_of p hp _ (l2 h), stepRight_of p hp d h, redPopqzp]

theorem firstFit_of (d1 d2 d3 : Dart) (h1 : d1.position ≤ 2 * p.size) (h2 : d2.position ≤ 2 * p.size)
    (h3 : d3.position ≤ 2 * p.size) (t : QuizTree) :
    firstFit f (ofPart p) d1 d2 d3 (ofEntries t) =
      redQztLeaf g a p.rev p (zipper p d1) (zipper p d2) (zipper p d3) t := by
  induction t with
  | leaf q1 q2 q3 t ih =>
    have e : allFit (ofPart p) d1 d2 d3 (ofAsk q1) (ofAsk q2) (ofAsk q3) = true ↔
        Fitqzp a p.rev p (zipper p d3) q3 ∧ Fitqzp a p.rev p (zipper p d2) q2 ∧ Fitqzp a p.rev p (zipper p d1) q1 := by
      rw [allFit, Bool.and_eq_true, Bool.and_eq_true]
      exact and_congr (fits_of p hp ha q3 d3 h3) (and_congr (fits_of p hp ha q2 d2 h2) (fits_of p hp ha q1 d1 h1))
    rw [ofEntries, firstFit, cond_eq_ite, redQztLeaf, ih, allCut, cutAll_of p hp f g ha hfg q1 d1 h1,
      cutAll_of p hp f g ha hfg q2 d2 h2, cutAll_of p hp f g ha hfg q3 d3 h3, ← Bool.and_assoc]
    by_cases h : allFit (ofPart p) d1 d2 d3 (ofAsk q1) (ofAsk q2) (ofAsk q3) = true
    · rw [if_pos h, if_pos (e.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (e.mpr h'))]
  | _ => rfl

/-! ### Around the hub -/

variable {tab : Table} {t : QuizTree} (hag : Agree tab t)

omit hp ha hfg in
theorem getr_of {t : QuizTree} (h : IsNode t) (r : PRange) :
    qztGetr r t = if r.hi ≤ 8 then t.get1 (topqa r) else .nil := by
  rcases t with _ | _ | ⟨x, y, z, w⟩ | _ <;> try exact h.elim
  cases r <;> rfl

omit hp ha hfg in
theorem getr_nil (r : PRange) : qztGetr r .nil = .nil := rfl

omit hp ha hfg in
theorem topqa_of {r : PRange} (h : r.hi ≤ 8) : (topqa r).toNat = r.hi := by
  revert h; cases r <;> simp [PRange.hi, topqa, QArity.toNat]

omit hp ha hfg in
include hag in
theorem entries_of (b : QArity) (r s : PRange) :
    (bif isListed b.toNat r.hi s.hi then entriesAt tab (place b.toNat r.hi s.hi) else .done) =
      ofEntries (qztGetr s (qztGetr r (t.get1 b))) := by
  have hb := toNat_bounds b
  have hd := hag.shaped.2 b
  rw [getr_of hd.1]
  by_cases hr : r.hi ≤ 8
  · have hr' := topqa_of hr
    rw [if_pos hr, getr_of (hd.2 _ (by omega))]
    by_cases hs : s.hi ≤ 8
    · have hs' := topqa_of hs
      have e := hag.same b (topqa r) (topqa s) (by omega) (by omega)
      rw [hr', hs'] at e
      rw [if_pos hs, e]
      have : isListed b.toNat r.hi s.hi = true := by simp [isListed]; omega
      rw [this]; rfl
    · have : isListed b.toNat r.hi s.hi = false := by simp [isListed]; omega
      rw [this, if_neg hs]; rfl
  · have : isListed b.toNat r.hi s.hi = false := by simp [isListed]; omega
    rw [this, if_neg hr]; rfl

omit hp ha hfg in
include hag in
theorem truncate_of (r : PRange) : qztGetr r t.truncate = if r.hi ≤ 8 then t.get1 (topqa r) else .nil := by
  have h := hag.shaped.1
  rcases t with _ | _ | _ | ⟨_ | _ | ⟨x, y, z, w⟩ | _, u, v, s⟩ <;> try exact h.elim
  cases r <;> rfl

include hag in
theorem look_of (b : QArity) (r s : PRange) (d1 d2 d3 : Dart) (h1 : d1.position ≤ 2 * p.size)
    (h2 : d2.position ≤ 2 * p.size) (h3 : d3.position ≤ 2 * p.size) :
    look tab f (ofPart p) b.toNat r.hi s.hi d1 d2 d3 =
      redQztLeaf g a p.rev p (zipper p d1) (zipper p d2) (zipper p d3) (qztGetr s (qztGetr r (t.get1 b))) := by
  rw [← firstFit_of p hp f g ha hfg d1 d2 d3 h1 h2 h3, ← entries_of hag, look]
  cases isListed b.toNat r.hi s.hi <;> rfl

include hag in
theorem lookSmall_of (u r s : PRange) (d1 d2 d3 : Dart) (h1 : d1.position ≤ 2 * p.size)
    (h2 : d2.position ≤ 2 * p.size) (h3 : d3.position ≤ 2 * p.size) :
    lookSmall tab f (ofPart p) u.hi r.hi s.hi d1 d2 d3 =
      redQztLeaf g a p.rev p (zipper p d1) (zipper p d2) (zipper p d3) (qztGetr s (qztGetr r (qztGetr u t.truncate))) := by
  rw [truncate_of hag, lookSmall, leb_eq]
  by_cases hu : u.hi ≤ 8
  · rw [if_pos hu, decide_eq_true hu, Bool.true_and, ← topqa_of hu]
    exact look_of p hp f g ha hfg hag _ r s d1 d2 d3 h1 h2 h3
  · rw [if_neg hu, decide_eq_false hu]; rfl

include hag in
theorem findsBehind_of {n : ℕ} (h : n + 1 < 2 * p.size) (h8 : (rest p n).spoke.hi ≤ 8) :
    findsBehind tab f (ofPart p) n (top (rest p n)) (top (rest p (n + 1))) =
      redZpartFan g a p.rev p (qztGetr (rest p n).spoke t.truncate) (done p n) (rest p n) (done p (n + 1))
        (rest p (n + 1)) := by
  have hl := @lookSmall_of p hp f g a ha hfg tab t hag
  have p1 := poprHat_of p hp f g ha hfg h
  have p2 := poprHat_of p hp f g ha hfg (n := n) (by omega)
  have p3 := poplFan1_of p hp f g ha hfg (n := n) (by omega)
  have p4 := poplFan2_of p hp f g ha hfg (n := n) (by omega)
  have p5 := poplFan3_of p hp f g ha hfg (n := n) (by omega)
  have hh : (hat (top (rest p (n + 1)))).high = (rest p (n + 1)).hat.hi := by rw [hat_top]; rfl
  have z : ∀ s, zipper p ⟨s, n + 1⟩ = ⟨s, done p (n + 1), rest p (n + 1)⟩ := fun _ => rfl
  have z' : ∀ s, zipper p ⟨s, n⟩ = ⟨s, done p n, rest p n⟩ := fun _ => rfl
  generalize hq : rest p n = q at *
  cases q with
  | nil => exact absurd hq (rest_ne p (by omega))
  | cons s h' q =>
    by_cases hs : s = .pr55
    · subst hs
      have := hl .pr55 h' (rest p (n + 1)).hat ⟨.hatr, n + 1⟩ ⟨.hatl, n⟩ ⟨.nil, n + 1⟩ (by simp; omega) (by simp; omega)
        (by simp; omega)
      simp only [z, z', hq] at this
      simp only [top, ofPart, sectorAt] at hh ⊢
      simp only [findsBehind, hh, redZpartFan, Part.spoke, ← p1, ← p2]
      rw [show isFive (ofRange .pr55) = true from rfl, Bool.true_and,
        show lookSmall tab f (ofPart p) 5 (ofRange h').high (rest p (n + 1)).hat.hi _ _ _ = _ from this]
      split_ifs <;> simp_all
    · have : isFive (ofRange s) = false := by cases s <;> first | rfl | exact absurd rfl hs
      simp only [top, ofPart, sectorAt, findsBehind, this, Bool.false_and]
      cases s <;> first | rfl | exact absurd rfl hs
  | cons6 h' f1 q =>
    have t1 := hl .pr66 h' f1 ⟨.fan0l, n + 1⟩ ⟨.hatl, n⟩ ⟨.nil, n + 1⟩ (by simp; omega) (by simp; omega) (by simp; omega)
    have t2 := hl .pr66 f1 (rest p (n + 1)).hat ⟨.hatr, n + 1⟩ ⟨.fan0r, n + 1⟩ ⟨.nil, n + 1⟩ (by simp; omega)
      (by simp; omega) (by simp; omega)
    simp only [z, z', hq] at t1 t2
    simp only [top, ofPart, sectorAt] at hh ⊢
    simp only [findsBehind, hh, redZpartFan, Part.spoke, ← p1, ← p2, ← p3]
    rw [show lookSmall tab f (ofPart p) 6 (ofRange h').high (ofRange f1).high _ _ _ = _ from t1,
      show lookSmall tab f (ofPart p) 6 (ofRange f1).high (rest p (n + 1)).hat.hi _ _ _ = _ from t2, cond_eq_ite]
    split_ifs <;> simp_all
  | cons7 h' f1 f2 q =>
    have t1 := hl .pr77 h' f1 ⟨.fan1l, n + 1⟩ ⟨.hatl, n⟩ ⟨.nil, n + 1⟩ (by simp; omega) (by simp; omega) (by simp; omega)
    have t2 := hl .pr77 f1 f2 ⟨.fan0l, n + 1⟩ ⟨.fan0r, n + 1⟩ ⟨.nil, n + 1⟩ (by simp; omega) (by simp; omega)
      (by simp; omega)
    have t3 := hl .pr77 f2 (rest p (n + 1)).hat ⟨.hatr, n + 1⟩ ⟨.fan1r, n + 1⟩ ⟨.nil, n + 1⟩ (by simp; omega)
      (by simp; omega) (by simp; omega)
    simp only [z, z', hq] at t1 t2 t3
    simp only [top, ofPart, sectorAt] at hh ⊢
    simp only [findsBehind, hh, redZpartFan, Part.spoke, ← p1, ← p2, ← p3, ← p4]
    rw [show lookSmall tab f (ofPart p) 7 (ofRange h').high (ofRange f1).high _ _ _ = _ from t1,
      show lookSmall tab f (ofPart p) 7 (ofRange f1).high (ofRange f2).high _ _ _ = _ from t2,
      show lookSmall tab f (ofPart p) 7 (ofRange f2).high (rest p (n + 1)).hat.hi _ _ _ = _ from t3, cond_eq_ite,
      cond_eq_ite]
    split_ifs <;> simp_all
  | cons8 h' f1 f2 f3 q =>
    have t1 := hl .pr88 h' f1 ⟨.fan2l, n + 1⟩ ⟨.hatl, n⟩ ⟨.nil, n + 1⟩ (by simp; omega) (by simp; omega) (by simp; omega)
    have t2 := hl .pr88 f1 f2 ⟨.fan1l, n + 1⟩ ⟨.fan0r, n + 1⟩ ⟨.nil, n + 1⟩ (by simp; omega) (by simp; omega)
      (by simp; omega)
    have t3 := hl .pr88 f2 f3 ⟨.fan0l, n + 1⟩ ⟨.fan1r, n + 1⟩ ⟨.nil, n + 1⟩ (by simp; omega) (by simp; omega)
      (by simp; omega)
    have t4 := hl .pr88 f3 (rest p (n + 1)).hat ⟨.hatr, n + 1⟩ ⟨.fan2r, n + 1⟩ ⟨.nil, n + 1⟩ (by simp; omega)
      (by simp; omega) (by simp; omega)
    simp only [z, z', hq] at t1 t2 t3 t4
    simp only [top, ofPart, sectorAt] at hh ⊢
    simp only [findsBehind, hh, redZpartFan, Part.spoke, ← p1, ← p2, ← p3, ← p4, ← p5]
    rw [show lookSmall tab f (ofPart p) 8 (ofRange h').high (ofRange f1).high _ _ _ = _ from t1,
      show lookSmall tab f (ofPart p) 8 (ofRange f1).high (ofRange f2).high _ _ _ = _ from t2,
      show lookSmall tab f (ofPart p) 8 (ofRange f2).high (ofRange f3).high _ _ _ = _ from t3,
      show lookSmall tab f (ofPart p) 8 (ofRange f3).high (rest p (n + 1)).hat.hi _ _ _ = _ from t4, cond_eq_ite,
      cond_eq_ite, cond_eq_ite]
    split_ifs <;> simp_all

omit hp ha hfg in
include hag in
theorem proper_of (r : PRange) : (qztGetr r t.truncate).Proper ↔ r.hi ≤ 8 := by
  rw [truncate_of hag]
  split
  · rename_i h
    refine iff_of_true ?_ h
    have := (hag.shaped.2 (topqa r)).1
    generalize t.get1 (topqa r) = u at this
    cases u <;> first | exact this.elim | trivial
  · rename_i h; exact iff_of_false (fun h => h) h

include hag in
theorem findsAt_of {n : ℕ} (h0 : 1 ≤ n) (h : n + 1 < 2 * p.size) :
    findsAt tab f (ofPart p) n = redZpartStep g a p.rev p t (done p n) (rest p n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have q1 := poprSpoke_of p hp f g ha hfg (n := k + 1) (by omega)
  have q2 := poplSpoke_of p hp f g ha hfg (n := k) (by omega)
  have q3 := poprHat_of p hp f g ha hfg (n := k + 1) (by omega)
  have l1 := look_of p hp f g ha hfg hag a (done p (k + 1)).spoke (rest p (k + 1)).spoke ⟨.hubr, k + 1 + 1⟩
    ⟨.hubl, back (ofPart p).length (k + 1)⟩ ⟨.hat, k + 1⟩ (by simp; omega) (back_le p (n := k + 1) (by omega) hp)
    (by simp; omega)
  have l2 := lookSmall_of p hp f g ha hfg hag (rest p (k + 1)).spoke (done p (k + 1)).spoke (rest p (k + 1)).hat
    ⟨fanAfter true (ofPart p) (k + 1), k + 1 + 1⟩ ⟨.hub, k + 1⟩ ⟨fanBefore true (ofPart p) (k + 1), k + 1⟩
    (by simp; omega) (by simp; omega) (by simp; omega)
  have hb := findsBehind_of p hp f g ha hfg hag h
  rw [← shiftl_of p hp .hubl .hub (by omega)] at l1
  rw [fanAfter_top p (by omega), fanBefore_top p (by omega)] at l2
  simp only [zipper] at l1 l2
  rw [findsAt, Nat.add_sub_cancel, ← top_rest p (n := k + 1) (by omega), ← top_rest p (n := k + 1 + 1) h,
    ← top_done p (n := k) (by omega), findsAround,
    redZpartStep, shift_rest p (by omega), drop_rest]
  simp only [fanAfter_top p (show k + 1 ≤ 2 * p.size by omega), fanBefore_top p (show k + 1 ≤ 2 * p.size by omega),
    Nat.add_sub_cancel, ← q1, ← q2, ← q3, spoke_top, hat_top, length_of p, ha] at l1 l2 ⊢
  simp only [show ∀ r : PRange, (ofRange r).high = r.hi from fun _ => rfl, l1, l2, leb_eq, cond_eq_ite]
  by_cases h8 : (rest p (k + 1)).spoke.hi ≤ 8
  · rw [if_pos ((proper_of hag _).mpr h8), decide_eq_true h8, Bool.true_and, hb h8]
    simp only [Bool.and_assoc, q1, q2, q3, length_of p, ha]
  · rw [if_neg (fun e => h8 ((proper_of hag _).mp e)), decide_eq_false h8]; rfl

include hag in
theorem findsFrom_of (left n : ℕ) (h0 : 1 ≤ n) (h : n + left < 2 * p.size) :
    findsFrom tab f (ofPart p) n left = redZpartRec g a p.rev p t (done p n) (rest p n) left := by
  induction left generalizing n with
  | zero => rfl
  | succ left ih =>
    rw [findsFrom, redZpartRec, findsAt_of p hp f g ha hfg hag h0 (by omega), shift_rest p (by omega), drop_rest,
      ih (n + 1) (by omega) (by omega)]

end Cuts

end Zipper

theorem finds_of {tab : Table} {t : QuizTree} (hag : Agree tab t) {a : QArity} (fuel : ℕ) (p : Part)
    (ha : p.size = a.toNat) : finds tab fuel (ofPart p) = redpartLoop t a fuel p := by
  have h5 := toNat_bounds a
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    have e1 := drop_done p (n := p.size - 1) (by omega)
    have e2 := shift_done p (n := p.size - 1) (by omega)
    rw [show p.size - 1 + 1 = p.size by omega, done_size] at e1 e2
    rw [rest_size] at e2
    rw [finds, redpartLoop, redZpart, length_of, e1, e2, ← ha]
    exact findsFrom_of p (by omega) _ _ ha (fun q hq => ih q (by omega)) hag _ _ (by omega) (by omega)

/-- The program's test is the original one. -/
theorem isReduciblePart_of {tab : Table} {t : QuizTree} (hag : Agree tab t) (p : Part) :
    isReduciblePart tab (ofPart p) = redpart t p := by
  rw [isReduciblePart, redpart, length_of, leb_eq, leb_eq]
  by_cases h : 5 ≤ p.size ∧ p.size ≤ 11
  · have ha : p.size = (QArity.ofArity p.size).toNat := by
      obtain ⟨h1, h2⟩ := h
      generalize p.size = n at *
      interval_cases n <;> rfl
    rw [decide_eq_true h.1, decide_eq_true h.2, decide_eq_true ha, finds_of hag _ p ha, Bool.true_and]
  · have ha : ¬ p.size = (QArity.ofArity p.size).toNat := by
      intro e; have := toNat_bounds (QArity.ofArity p.size); omega
    rw [decide_eq_false ha]
    have : (decide (5 ≤ p.size) && (decide (p.size ≤ 11) && finds tab (p.size * 12) (ofPart p))) = false := by
      rw [← Bool.and_assoc]; simp; omega
    rw [this]; rfl

end FourColor.Twin
