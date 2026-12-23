import FourColor.CfReducible

/-!
# The reducibility check in the shape of the verified program

The program `trees` (in Rattle) is proved equal to a specification written on
its own datatypes. Here is the same specification, definition by definition, on
the types of this development, together with proofs that each agrees with the
one the soundness theorem is about.
-/

set_option linter.unusedSimpArgs false

namespace FourColor.Twin

open FourColor Color

/-! ### Trees -/

def rotateLeft : Ctree → Ctree
  | .node a b c => Ctree.cons (rotateLeft c) (rotateLeft a) (rotateLeft b)
  | .leaf t => .leaf t
  | .empty => .empty

theorem rotateLeft_eq (t : Ctree) : rotateLeft t = t.rotl := by
  induction t <;> simp_all [rotateLeft, Ctree.rotl]

def rotateRight : Ctree → Ctree
  | .node a b c => Ctree.cons (rotateRight b) (rotateRight c) (rotateRight a)
  | .leaf t => .leaf t
  | .empty => .empty

theorem rotateRight_eq (t : Ctree) : rotateRight t = t.rotr := by
  induction t <;> simp_all [rotateRight, Ctree.rotr]

def union : Ctree → Ctree → Ctree
  | .empty, r => r
  | .leaf t, .empty => .leaf t
  | .leaf _, .leaf _ => Ctree.simpleLeaf
  | .leaf _, .node _ _ _ => Ctree.simpleLeaf
  | .node a b c, .empty => .node a b c
  | .node _ _ _, .leaf _ => Ctree.simpleLeaf
  | .node a b c, .node x y z => Ctree.cons (union a x) (union b y) (union c z)

theorem union_eq (t r : Ctree) : union t r = t.union r := by
  induction t generalizing r with
  | node a b c ha hb hc => cases r <;> simp [union, Ctree.union, ha, hb, hc]
  | leaf t _ => cases r <;> simp [union, Ctree.union]
  | empty => cases r <;> simp [union, Ctree.union]

def consRotated (t : Ctree) : Ctree := Ctree.cons t (rotateLeft t) (rotateRight t)

theorem consRotated_eq (t : Ctree) : consRotated t = t.consRot := by
  simp [consRotated, Ctree.consRot, rotateLeft_eq, rotateRight_eq]

def unionRotated : Ctree → Ctree → Ctree
  | .empty, r => rotateRight r
  | .leaf t, .empty => .leaf t
  | .leaf _, .leaf _ => Ctree.simpleLeaf
  | .leaf t, .node x y z => union (.leaf t) (rotateRight (.node x y z))
  | .node a b c, .empty => rotateLeft (.node a b c)
  | .node a b c, .leaf t => union (rotateLeft (.node a b c)) (.leaf t)
  | .node a b c, .node x y z =>
      Ctree.cons (unionRotated c y) (unionRotated a z) (unionRotated b x)

theorem unionRotated_eq (t r : Ctree) : unionRotated t r = t.unionRotlr r := by
  induction t generalizing r with
  | node a b c ha hb hc =>
    cases r with
    | node x y z => simp [unionRotated, Ctree.unionRotlr, ha, hb, hc]
    | leaf x => simp only [unionRotated, Ctree.unionRotlr, union_eq, rotateLeft_eq, Ctree.rotr]
    | empty =>
      simp only [unionRotated, Ctree.unionRotlr, Ctree.rotr, rotateLeft_eq]
      cases (Ctree.node a b c).rotl <;> simp [Ctree.union]
  | leaf t _ =>
    cases r with
    | node x y z => simp only [unionRotated, Ctree.unionRotlr, union_eq, rotateRight_eq, Ctree.rotl]
    | leaf x => simp [unionRotated, Ctree.unionRotlr]
    | empty => simp [unionRotated, Ctree.unionRotlr, Ctree.rotl, Ctree.rotr]
  | empty => cases r <;> simp [unionRotated, Ctree.unionRotlr, Ctree.rotl, rotateRight_eq, Ctree.rotr]

def disjoint : Ctree → Ctree → Bool
  | .empty, _ => true
  | .leaf _, .empty => true
  | .leaf _, .leaf _ => false
  | .leaf _, .node _ _ _ => true
  | .node _ _ _, .empty => true
  | .node _ _ _, .leaf _ => true
  | .node a b c, .node x y z => disjoint a x && disjoint b y && disjoint c z

theorem disjoint_eq (t r : Ctree) : disjoint t r = t.disjoint r := by
  induction t generalizing r with
  | node a b c ha hb hc => cases r <;> simp [disjoint, Ctree.disjoint, ha, hb, hc]
  | leaf t _ => cases r <;> simp [disjoint, Ctree.disjoint]
  | empty => cases r <;> simp [disjoint, Ctree.disjoint]

/-! ### Splitting by partial matches -/

abbrev Grams := List Bool × Gtree

def noGrams : Gtree → Bool
  | .empty => true
  | _ => false

theorem noGrams_eq (t : Gtree) : noGrams t = t.isEmpty := by cases t <;> rfl

def addGrams (bits : List Bool) (t : Gtree) : List Grams := bif noGrams t then [] else [(bits, t)]

theorem addGrams_append (bits : List Bool) (t : Gtree) (r : List Grams) :
    addGrams bits t ++ r = ctrCons bits t r := by cases t <;> rfl

def splitGram : Color → List Bool → Gtree → List Grams
  | .c1, bits, .node _ skip _ _ => addGrams bits skip
  | .c2, [], .node push _ _ _ => addGrams [false] push
  | .c2, b :: bits, .node push _ pop0 pop1 =>
      addGrams (false :: b :: bits) push ++ addGrams bits (bif b then pop1 else pop0)
  | .c3, [], .node push _ _ _ => addGrams [true] push
  | .c3, b :: bits, .node push _ pop0 pop1 =>
      addGrams (true :: b :: bits) push ++ addGrams bits (bif b then pop0 else pop1)
  | _, _, _ => []

theorem ctrCons_append (bits : List Bool) (t : Gtree) (l r : List Grams) :
    ctrCons bits t l ++ r = ctrCons bits t (l ++ r) := by cases t <;> rfl

theorem splitGram_append (c : Color) (bits : List Bool) (t : Gtree) (r : List Grams) :
    splitGram c bits t ++ r = csplitStep c bits t r := by
  rcases bits with _ | ⟨_ | _, bits⟩ <;> cases t <;> cases c <;>
    simp [splitGram, csplitStep, addGrams_append, ctrCons_append]

def splitGrams (c : Color) : List Grams → List Grams
  | [] => []
  | p :: r => splitGram c p.1 p.2 ++ splitGrams c r

theorem splitGrams_eq (c : Color) (r : List Grams) : splitGrams c r = csplit r c := by
  induction r with
  | nil => rfl
  | cons p r ih => rw [splitGrams, ih, splitGram_append]; rfl

def less : Ctree → Ctree
  | .leaf t => t
  | .node a b c => .node a b c
  | .empty => .empty

def lessIf (t : Ctree) (b : Bool) : Ctree := bif b then less t else t

theorem decr_one (t : Ctree) : t.decr 1 = less t := by cases t <;> simp [Ctree.decr, less]

theorem decr_add (t : Ctree) (m n : ℕ) : t.decr (m + n) = (t.decr m).decr n := by
  induction m generalizing t with
  | zero => simp [Ctree.decr]
  | succ m ih =>
    rw [Nat.add_right_comm]
    cases t with
    | leaf t => simp [Ctree.decr, ih]
    | node a b c => simp [Ctree.decr]
    | empty => simp [Ctree.decr]

theorem decr_ite (t : Ctree) (b : Bool) : t.decr (if b then 1 else 0) = lessIf t b := by
  cases b
  · simp [Ctree.decr, lessIf]
  · simp [decr_one, lessIf]

def hasPush : Gtree → Bool
  | .leaf0 => true
  | .leaf01 => true
  | _ => false

def hasSkip : Gtree → Bool
  | .leaf1 => true
  | .leaf01 => true
  | .leaf12 => true
  | .leaf13 => true
  | _ => false

def hasPop0 : Gtree → Bool
  | .leaf2 => true
  | .leaf12 => true
  | .leaf23 => true
  | _ => false

def hasPop1 : Gtree → Bool
  | .leaf3 => true
  | .leaf13 => true
  | .leaf23 => true
  | _ => false

def topPop : Bool → List Bool → Gtree → Bool
  | _, [], _ => false
  | c, b :: _, t => bif (bif c then !b else b) then hasPop1 t else hasPop0 t

def leafOne : Ctree → List Grams → Ctree
  | t, [] => t
  | t, p :: r => leafOne (lessIf t (hasSkip p.2)) r

def leafTwo : Ctree → List Grams → Ctree
  | t, [] => t
  | t, p :: r => leafTwo (lessIf (lessIf t (hasPush p.2)) (topPop false p.1 p.2)) r

def leafThree : Ctree → List Grams → Ctree
  | t, [] => t
  | t, p :: r => leafThree (lessIf (lessIf t (hasPush p.2)) (topPop true p.1 p.2)) r

theorem sub_c1 (t : Gtree) (bits : List Bool) :
    Gtree.sub t bits [c1] = if hasSkip t then 1 else 0 := by
  cases t <;> simp [Gtree.sub, matchCount, Gtree.mem, Gtree.leafMem, hasSkip, Gtree.sel] <;> rfl

theorem sub_c2 (t : Gtree) (bits : List Bool) :
    Gtree.sub t bits [c2] = (if hasPush t then 1 else 0) + if topPop false bits t then 1 else 0 := by
  rcases bits with _ | ⟨_ | _, bits⟩ <;> cases t <;>
    simp [Gtree.sub, matchCount, Gtree.mem, Gtree.leafMem, hasPush, topPop, hasPop0, hasPop1, Gtree.sel]

theorem sub_c3 (t : Gtree) (bits : List Bool) :
    Gtree.sub t bits [c3] = (if hasPush t then 1 else 0) + if topPop true bits t then 1 else 0 := by
  rcases bits with _ | ⟨_ | _, bits⟩ <;> cases t <;>
    simp [Gtree.sub, matchCount, Gtree.mem, Gtree.leafMem, hasPush, topPop, hasPop0, hasPop1, Gtree.sel]

theorem leafOne_eq (t : Ctree) (r : List Grams) : leafOne t r = t.decr (ctrSub r [c1]) := by
  induction r generalizing t with
  | nil => simp [leafOne, ctrSub, Ctree.decr]
  | cons p r ih =>
    rw [leafOne, ih, show ctrSub (p :: r) [c1] = Gtree.sub p.2 p.1 [c1] + ctrSub r [c1] by simp [ctrSub],
      decr_add, sub_c1, decr_ite]

theorem leafTwo_eq (t : Ctree) (r : List Grams) : leafTwo t r = t.decr (ctrSub r [c2]) := by
  induction r generalizing t with
  | nil => simp [leafTwo, ctrSub, Ctree.decr]
  | cons p r ih =>
    rw [leafTwo, ih, show ctrSub (p :: r) [c2] = Gtree.sub p.2 p.1 [c2] + ctrSub r [c2] by simp [ctrSub],
      decr_add, sub_c2, decr_add, decr_ite, decr_ite]

theorem leafThree_eq (t : Ctree) (r : List Grams) : leafThree t r = t.decr (ctrSub r [c3]) := by
  induction r generalizing t with
  | nil => simp [leafThree, ctrSub, Ctree.decr]
  | cons p r ih =>
    rw [leafThree, ih, show ctrSub (p :: r) [c3] = Gtree.sub p.2 p.1 [c3] + ctrSub r [c3] by simp [ctrSub],
      decr_add, sub_c3, decr_add, decr_ite, decr_ite]

def isEmpty : Ctree → Bool
  | .empty => true
  | .leaf _ => false
  | .node _ _ _ => false

theorem isEmpty_eq (t : Ctree) : isEmpty t = t.isEmpty := by cases t <;> rfl

def lost (before after : Ctree) : Ctree := bif isEmpty after then before else .empty

def restrictLeaves (a b c : Ctree) (r : List Grams) : Ctree × Ctree :=
  (Ctree.cons (leafOne a r) (leafTwo b r) (leafThree c r),
   Ctree.cons (lost a (leafOne a r)) (lost b (leafTwo b r)) (lost c (leafThree c r)))

def consPairs (a b c : Ctree × Ctree) : Ctree × Ctree :=
  (Ctree.cons a.1 b.1 c.1, Ctree.cons a.2 b.2 c.2)

def restrict : ℕ → Ctree → List Grams → Ctree × Ctree
  | _, t, [] => (t, .empty)
  | 0, .node a b c, p :: r => restrictLeaves a b c (p :: r)
  | h + 1, .node a b c, p :: r =>
      consPairs (restrict h a (splitGrams .c1 (p :: r))) (restrict h b (splitGrams .c2 (p :: r)))
        (restrict h c (splitGrams .c3 (p :: r)))
  | 0, .leaf _, _ :: _ => (.empty, .empty)
  | 0, .empty, _ :: _ => (.empty, .empty)
  | _ + 1, .leaf _, _ :: _ => (.empty, .empty)
  | _ + 1, .empty, _ :: _ => (.empty, .empty)

theorem restrict_eq (h : ℕ) (t : Ctree) (r : List Grams) : restrict h t r = Ctree.restrict h t r := by
  induction h generalizing t r with
  | zero =>
    cases r with
    | nil => cases t <;> simp [restrict, Ctree.restrict]
    | cons p r =>
      cases t <;> simp [restrict, Ctree.restrict, restrictLeaves, Ctree.leafPair, leafOne_eq, leafTwo_eq,
        leafThree_eq, lost, isEmpty_eq, cond_eq_ite]
  | succ h ih =>
    cases r with
    | nil => cases t <;> simp [restrict, Ctree.restrict]
    | cons p r =>
      cases t <;> simp [restrict, Ctree.restrict, ih, splitGrams_eq, consPairs, Ctree.consPairs]

abbrev Colorings := List Bool × Ctree

def addColorings (bits : List Bool) (t : Ctree) : List Colorings := bif isEmpty t then [] else [(bits, t)]

theorem addColorings_append (bits : List Bool) (t : Ctree) (r : List Colorings) :
    addColorings bits t ++ r = gtrCons bits t r := by cases t <;> rfl

def pushOne : List Bool → Ctree → List Colorings
  | bits, .node _ b c => addColorings (false :: bits) b ++ addColorings (true :: bits) c
  | _, .leaf _ => []
  | _, .empty => []

def skipOne : List Bool → Ctree → List Colorings
  | bits, .node a _ _ => addColorings bits a
  | _, .leaf _ => []
  | _, .empty => []

def pop0One : List Bool → Ctree → List Colorings
  | b :: bits, .node _ two three => addColorings bits (bif b then three else two)
  | _, _ => []

def pop1One : List Bool → Ctree → List Colorings
  | b :: bits, .node _ two three => addColorings bits (bif b then two else three)
  | _, _ => []

def pushAll : List Colorings → List Colorings
  | [] => []
  | p :: r => pushOne p.1 p.2 ++ pushAll r

def skipAll : List Colorings → List Colorings
  | [] => []
  | p :: r => skipOne p.1 p.2 ++ skipAll r

def pop0All : List Colorings → List Colorings
  | [] => []
  | p :: r => pop0One p.1 p.2 ++ pop0All r

def pop1All : List Colorings → List Colorings
  | [] => []
  | p :: r => pop1One p.1 p.2 ++ pop1All r

theorem gtrCons_append (bits : List Bool) (t : Ctree) (l r : List Colorings) :
    gtrCons bits t l ++ r = gtrCons bits t (l ++ r) := by cases t <;> rfl

theorem pushOne_append (bits : List Bool) (t : Ctree) (r : List Colorings) :
    pushOne bits t ++ r = gsplitStep .push bits t r := by
  cases t <;> simp [pushOne, gsplitStep, Ctree.sel, addColorings_append, gtrCons_append] <;> rfl

theorem skipOne_append (bits : List Bool) (t : Ctree) (r : List Colorings) :
    skipOne bits t ++ r = gsplitStep .skip bits t r := by
  cases t <;> simp [skipOne, gsplitStep, Ctree.sel, gtrCons, addColorings_append]

theorem pop0One_append (bits : List Bool) (t : Ctree) (r : List Colorings) :
    pop0One bits t ++ r = gsplitStep .pop0 bits t r := by
  rcases bits with _ | ⟨_ | _, bits⟩ <;> cases t <;>
    simp [pop0One, gsplitStep, Ctree.sel, gtrCons, addColorings_append]

theorem pop1One_append (bits : List Bool) (t : Ctree) (r : List Colorings) :
    pop1One bits t ++ r = gsplitStep .pop1 bits t r := by
  rcases bits with _ | ⟨_ | _, bits⟩ <;> cases t <;>
    simp [pop1One, gsplitStep, Ctree.sel, gtrCons, addColorings_append]

theorem gsplit4_eq (r : List Colorings) : gsplit4 r = (pushAll r, skipAll r, pop0All r, pop1All r) := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    have h : gsplit4 (p :: r) = (gsplitStep .push p.1 p.2 (gsplit4 r).1, gsplitStep .skip p.1 p.2 (gsplit4 r).2.1,
      gsplitStep .pop0 p.1 p.2 (gsplit4 r).2.2.1, gsplitStep .pop1 p.1 p.2 (gsplit4 r).2.2.2) := rfl
    rw [h, ih]
    simp only [pushAll, skipAll, pop0All, pop1All, pushOne_append, skipOne_append, pop0One_append, pop1One_append]

def isLeaf : Ctree → Bool
  | .empty => false
  | .leaf _ => true
  | .node _ _ _ => false

theorem isLeaf_eq (t : Ctree) : isLeaf t = t.isLeaf := by cases t <;> rfl

def pushLeaf : Ctree → Bool
  | .node _ b c => isLeaf b || isLeaf c
  | .leaf _ => false
  | .empty => false

def skipLeaf : Ctree → Bool
  | .node a _ _ => isLeaf a
  | .leaf _ => false
  | .empty => false

def pop0Leaf : List Bool → Ctree → Bool
  | b :: _, .node _ two three => bif b then isLeaf three else isLeaf two
  | _, _ => false

def pop1Leaf : List Bool → Ctree → Bool
  | b :: _, .node _ two three => bif b then isLeaf two else isLeaf three
  | _, _ => false

def anyPush : Bool → List Colorings → Bool
  | soFar, [] => soFar
  | soFar, p :: r => anyPush (soFar || pushLeaf p.2) r

def anySkip : Bool → List Colorings → Bool
  | soFar, [] => soFar
  | soFar, p :: r => anySkip (soFar || skipLeaf p.2) r

def anyPop0 : Bool → List Colorings → Bool
  | soFar, [] => soFar
  | soFar, p :: r => anyPop0 (soFar || pop0Leaf p.1 p.2) r

def anyPop1 : Bool → List Colorings → Bool
  | soFar, [] => soFar
  | soFar, p :: r => anyPop1 (soFar || pop1Leaf p.1 p.2) r

theorem pushLeaf_eq (bits : List Bool) (t : Ctree) : pushLeaf t = gtrMatchStep .push bits t := by
  cases t <;> simp [pushLeaf, gtrMatchStep, Ctree.sel, isLeaf_eq, Ctree.isLeaf]

theorem skipLeaf_eq (bits : List Bool) (t : Ctree) : skipLeaf t = gtrMatchStep .skip bits t := by
  cases t <;> simp [skipLeaf, gtrMatchStep, Ctree.sel, isLeaf_eq, Ctree.isLeaf]

theorem pop0Leaf_eq (bits : List Bool) (t : Ctree) : pop0Leaf bits t = gtrMatchStep .pop0 bits t := by
  rcases bits with _ | ⟨_ | _, bits⟩ <;> cases t <;>
    simp [pop0Leaf, gtrMatchStep, Ctree.sel, isLeaf_eq, Ctree.isLeaf]

theorem pop1Leaf_eq (bits : List Bool) (t : Ctree) : pop1Leaf bits t = gtrMatchStep .pop1 bits t := by
  rcases bits with _ | ⟨_ | _, bits⟩ <;> cases t <;>
    simp [pop1Leaf, gtrMatchStep, Ctree.sel, isLeaf_eq, Ctree.isLeaf]

theorem anyPush_eq (b : Bool) (r : List Colorings) : anyPush b r = (b || gtrMatch .push r) := by
  induction r generalizing b with
  | nil => simp [anyPush, gtrMatch]
  | cons p r ih => simp [anyPush, ih, gtrMatch, pushLeaf_eq p.1, Bool.or_assoc]

theorem anySkip_eq (b : Bool) (r : List Colorings) : anySkip b r = (b || gtrMatch .skip r) := by
  induction r generalizing b with
  | nil => simp [anySkip, gtrMatch]
  | cons p r ih => simp [anySkip, ih, gtrMatch, skipLeaf_eq p.1, Bool.or_assoc]

theorem anyPop0_eq (b : Bool) (r : List Colorings) : anyPop0 b r = (b || gtrMatch .pop0 r) := by
  induction r generalizing b with
  | nil => simp [anyPop0, gtrMatch]
  | cons p r ih => simp [anyPop0, ih, gtrMatch, pop0Leaf_eq, Bool.or_assoc]

theorem anyPop1_eq (b : Bool) (r : List Colorings) : anyPop1 b r = (b || gtrMatch .pop1 r) := by
  induction r generalizing b with
  | nil => simp [anyPop1, gtrMatch]
  | cons p r ih => simp [anyPop1, ih, gtrMatch, pop1Leaf_eq, Bool.or_assoc]

def filter : Gtree → Bool → Bool → Bool → Bool → Gtree
  | .leaf0, push, _, _, _ => bif push then .leaf0 else .empty
  | .leaf1, _, skip, _, _ => bif skip then .leaf1 else .empty
  | .leaf2, _, _, pop0, _ => bif pop0 then .leaf2 else .empty
  | .leaf3, _, _, _, pop1 => bif pop1 then .leaf3 else .empty
  | .leaf01, push, skip, _, _ =>
      bif push then (bif skip then .leaf01 else .leaf0) else (bif skip then .leaf1 else .empty)
  | .leaf12, _, skip, pop0, _ =>
      bif skip then (bif pop0 then .leaf12 else .leaf1) else (bif pop0 then .leaf2 else .empty)
  | .leaf13, _, skip, _, pop1 =>
      bif skip then (bif pop1 then .leaf13 else .leaf1) else (bif pop1 then .leaf3 else .empty)
  | .leaf23, _, _, pop0, pop1 =>
      bif pop0 then (bif pop1 then .leaf23 else .leaf2) else (bif pop1 then .leaf3 else .empty)
  | .node _ _ _ _, _, _, _, _ => .empty
  | .empty, _, _, _, _ => .empty

theorem filter_eq (t : Gtree) (f : GramSymbol → Bool) :
    filter t (f .push) (f .skip) (f .pop0) (f .pop1) = t.leafFilter f := by
  cases t <;> simp [filter, Gtree.leafFilter, cond_eq_ite]

def restrictGramLeaf (t : Gtree) (r : List Colorings) : Gtree × Gtree :=
  (filter t (anyPush false r) (anySkip false r) (anyPop0 false r) (anyPop1 false r),
   filter t (!anyPush false r) (!anySkip false r) (!anyPop0 false r) (!anyPop1 false r))

theorem restrictGramLeaf_eq (t : Gtree) (r : List Colorings) :
    restrictGramLeaf t r = (t.leafFilter fun s => gtrMatch s r, t.leafFilter fun s => !gtrMatch s r) := by
  rw [← filter_eq, ← filter_eq]
  simp [restrictGramLeaf, anyPush_eq, anySkip_eq, anyPop0_eq, anyPop1_eq]

def allEmpty (a b c d : Gtree) : Bool := noGrams a && (noGrams b && (noGrams c && noGrams d))

def gramPairs (t : Gtree) (a b c d : Gtree × Gtree) : Gtree × Gtree :=
  bif allEmpty a.1 b.1 c.1 d.1 then (.empty, t)
  else bif allEmpty a.2 b.2 c.2 d.2 then (t, .empty)
  else (.node a.1 b.1 c.1 d.1, .node a.2 b.2 c.2 d.2)

theorem isEmpty_iff (t : Gtree) : t.isEmpty = true ↔ t = .empty := by cases t <;> simp [Gtree.isEmpty]

theorem gramPairs_eq (t : Gtree) (a b c d : Gtree × Gtree) : gramPairs t a b c d = FourColor.consPairs t a b c d := by
  simp only [gramPairs, FourColor.consPairs, allEmpty, Gtree.empty4, noGrams_eq, cond_eq_ite, Bool.and_assoc]
  split
  · rename_i h
    simp only [Bool.and_eq_true, isEmpty_iff] at h
    simp [h.1]
  · split
    · rename_i h
      simp only [Bool.and_eq_true, isEmpty_iff] at h
      simp [h.1]
    · rfl

def restrictGrams : Gtree → List Colorings → Gtree × Gtree
  | .node a b c d, [] => (.empty, .node a b c d)
  | .node a b c d, p :: r =>
      gramPairs (.node a b c d) (restrictGrams a (pushAll (p :: r))) (restrictGrams b (skipAll (p :: r)))
        (restrictGrams c (pop0All (p :: r))) (restrictGrams d (pop1All (p :: r)))
  | t, r => restrictGramLeaf t r

theorem restrictGrams_eq (t : Gtree) (r : List Colorings) : restrictGrams t r = gtreeRestrict t r := by
  induction t generalizing r with
  | node a b c d ha hb hc hd =>
    cases r with
    | nil => simp [restrictGrams, gtreeRestrict]
    | cons p r => simp only [restrictGrams, gtreeRestrict, gramPairs_eq, ha, hb, hc, hd, gsplit4_eq]
  | _ => simp only [restrictGrams, gtreeRestrict, restrictGramLeaf_eq]

/-! ### The first trees -/

def repeatFrom (f : ℕ → Ctree → Ctree) : ℕ → Ctree → Ctree
  | 0, t => t
  | k + 1, t => f (k + 1) (repeatFrom f k t)

def dyck : ℕ → ℕ → Ctree → Ctree
  | 0, _, t => .leaf t
  | n + 1, m, t => repeatFrom (dyck n) (m + 1) t

theorem repeatFrom_eq (f : ℕ → Ctree → Ctree) (k : ℕ) (t : Ctree) :
    repeatFrom f k t = (List.range k).foldl (fun acc i => f (i + 1) acc) t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatFrom, ih, List.range_succ, List.foldl_append]; rfl

theorem dyck_eq (n m : ℕ) (t : Ctree) : dyck n m t = addDyck m n t := by
  induction n generalizing m t with
  | zero => rw [dyck, addDyck]
  | succ n ih =>
    rw [dyck, addDyck, repeatFrom_eq]
    simp only [ih]

abbrev Cpair := Ctree × Ctree

def leafRows : ℕ → Ctree → ℕ → List Cpair
  | 0, _, _ => []
  | 1, t, _ => [(t, t)]
  | h + 2, t, n => (t, t) :: (.empty, t) :: leafRows h (dyck n 2 t) (n + 1)

theorem leafRows_eq (h : ℕ) (t : Ctree) (n : ℕ) : leafRows h t n = leafTableFrom t n h := by
  induction h using Nat.twoStepInduction generalizing t n with
  | zero => rfl
  | one => rfl
  | more h ih _ => simp [leafRows, leafTableFrom, ih, dyck_eq]

def startTable (h : ℕ) : List Cpair := (.empty, Ctree.simpleLeaf) :: leafRows h Ctree.simpleLeaf 0

def mergeFrom : Cpair → List Cpair → List Cpair
  | _, [] => []
  | p, q :: r => mergePair p q :: mergeFrom q r

def mergeRow : List Cpair → List Cpair
  | [] => []
  | p :: r => mergeFrom p r

theorem mergeFrom_eq (p : Cpair) (l : List Cpair) : mergeFrom p l = pairmap mergePair p l := by
  induction l generalizing p with
  | nil => rfl
  | cons q r ih => simp [mergeFrom, pairmap, ih]

theorem mergeRow_eq (l : List Cpair) : mergeRow l = mergeTable l := by
  cases l <;> simp [mergeRow, mergeTable, mergeFrom_eq]

def merged : ℕ → List Cpair → List Cpair
  | 0, table => table
  | n + 1, table => merged n (mergeRow table)

theorem merged_eq (n : ℕ) (l : List Cpair) : merged n l = mergeTable^[n] l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [merged, ih, mergeRow_eq]; rfl

def pruneOne : Ctree → Ctree
  | .node a b _ => Ctree.cons (pruneOne a) b .empty
  | .leaf t => .leaf t
  | .empty => .empty

def pruneTwo : Ctree → Ctree
  | .node _ b c => Ctree.cons .empty (pruneTwo b) c
  | .leaf t => .leaf t
  | .empty => .empty

def pruneThree : Ctree → Ctree
  | .node a _ c => Ctree.cons a .empty (pruneThree c)
  | .leaf t => .leaf t
  | .empty => .empty

theorem pruneOne_eq (t : Ctree) : pruneOne t = prune1 t := by induction t <;> simp_all [pruneOne, prune1]
theorem pruneTwo_eq (t : Ctree) : pruneTwo t = prune2 t := by induction t <;> simp_all [pruneTwo, prune2]
theorem pruneThree_eq (t : Ctree) : pruneThree t = prune3 t := by
  induction t <;> simp_all [pruneThree, prune3]

def topTree : List Cpair → Ctree
  | [] => .empty
  | _ :: [] => .empty
  | p :: q :: _ => Ctree.cons (pruneOne p.2) (pruneTwo q.1) (pruneThree q.2)

def allColorings : ℕ → Ctree
  | 0 => topTree (startTable 0)
  | h + 1 => topTree (merged h (startTable (h + 1)))

theorem topTree_eq (l : List Cpair) : topTree l = match l with
    | (_, t₁) :: (t₂, t₃) :: _ => Ctree.cons (prune1 t₁) (prune2 t₂) (prune3 t₃)
    | _ => .empty := by
  rcases l with _ | ⟨p, _ | ⟨q, r⟩⟩ <;> simp [topTree, pruneOne_eq, pruneTwo_eq, pruneThree_eq]

theorem startTable_eq (h : ℕ) : startTable h = leafTable h := by simp [startTable, leafTable, leafRows_eq]

theorem allColorings_eq (h : ℕ) : allColorings h = initTree h := by
  cases h <;> simp only [allColorings, initTree, startTable_eq, merged_eq, topTree_eq] <;> rfl

abbrev Gpair := Gtree × Gtree

def mergeGrams (p q r : Gpair) : Gpair := (.node p.1 q.2 r.1 r.2, .node p.2 q.1 r.2 r.1)

def noPair : Gpair := (.empty, .empty)

def mergeLine : Gpair → Gpair → Gpair → List Gpair → ℕ → List Gpair
  | p, q, r, _, 0 => [mergeGrams p q r]
  | p, q, r, [], _ + 1 => mergeGrams p q r :: mergeGrams noPair p q :: mergeGrams noPair noPair p :: []
  | p, q, r, o :: list, d + 1 => mergeGrams p q r :: mergeLine o p q list d

theorem mergeLine_eq (p q r : Gpair) (l : List Gpair) (d : ℕ) :
    mergeLine p q r l d = gtreeMergeLine p q r l d := by
  induction d generalizing p q r l with
  | zero => cases l <;> rfl
  | succ d ih => cases l with
    | nil => rfl
    | cons o l => simp only [mergeLine, gtreeMergeLine, ih]; rfl

def mergeLines : List Gpair → ℕ → List Gpair
  | [], _ => []
  | p :: [], _ => p :: []
  | p :: q :: list, d => mergeLine q p noPair list d

def gramTable : ℕ → ℕ → List Gpair
  | 0, _ => (.leaf01, .leaf0) :: (.leaf13, .leaf12) :: (.leaf23, .leaf23) :: []
  | h + 1, d => mergeLines (gramTable h (d + 1)) d

theorem gramTable_eq (h d : ℕ) : gramTable h d = gtreeInitTable d h := by
  induction h generalizing d with
  | zero => rfl
  | succ h ih =>
    rw [gramTable, gtreeInitTable, ih]
    rcases gtreeInitTable (d + 1) h with _ | ⟨p, _ | ⟨q, l⟩⟩
    · rfl
    · rfl
    · simp only [mergeLines, mergeLine_eq]; rfl

def firstTree : List Gpair → Gtree
  | [] => .empty
  | p :: _ => p.1

def chromograms : ℕ → Gtree
  | 0 => .empty
  | h + 1 => firstTree (gramTable h 0)

theorem chromograms_eq (h : ℕ) : chromograms h = gtreeInitTree h := by
  cases h with
  | zero => rfl
  | succ h =>
    simp only [chromograms, gramTable_eq, gtreeInitTree, Nat.add_sub_cancel]
    cases gtreeInitTable 0 h <;> rfl

/-! ### Kempe chains -/

abbrev State := Ctree × Gtree × Gtree

def close (left reached : Ctree) (remain : Gtree) : State :=
  (left, (restrictGrams remain (addColorings [] reached)).1, (restrictGrams remain (addColorings [] reached)).2)

def closePair (p : Ctree × Ctree) (remain : Gtree) : State := close p.1 (unionRotated p.2 p.2) remain

def cycle (h : ℕ) (s : State) : State :=
  bif isEmpty s.1 || noGrams s.2.1 then s
  else bif noGrams s.2.2 then (.empty, .empty, .empty)
  else closePair (restrict h s.1 (addGrams [] s.2.1)) s.2.2

def cycles (h : ℕ) : ℕ → State → State
  | 0, s => s
  | n + 1, s => cycles h n (cycle h s)

theorem close_eq (h : ℕ) (left reached : Ctree) (remain : Gtree) :
    close left reached remain = kempeTreeClosure h 0 left reached remain := by
  have e : addColorings [] reached = gtrCons [] reached [] := by
    simpa using addColorings_append [] reached []
  simp only [close, kempeTreeClosure, restrictGrams_eq, e]

theorem cycle_eq (h : ℕ) (s : State) : cycle h s = kempeCycle h s := by
  obtain ⟨a, b, c⟩ := s
  have e : addGrams [] b = ctrCons [] b [] := by simpa using addGrams_append [] b []
  simp only [cycle, kempeCycle, kempeStep, closePair, isEmpty_eq, noGrams_eq, restrict_eq, e, unionRotated_eq,
    Ctree.rotlr, close_eq h]
  cases a.isEmpty <;> cases b.isEmpty <;> cases c.isEmpty <;> simp

theorem cycles_eq (h n : ℕ) (s : State) : cycles h n s = kempeIter h n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [cycles, kempeIter, ih, cycle_eq]

def unreached (h n : ℕ) (reached : Ctree) : Ctree :=
  (cycles h n (close (allColorings (h + 1)) reached (chromograms (h + 1)))).1

theorem unreached_eq (h n : ℕ) (t : Ctree) : unreached h n t = kempeTreeIter h n t := by
  simp only [unreached, kempeTreeIter, cycles_eq, close_eq h, allColorings_eq, chromograms_eq]

/-! ### Colorings of a construction program -/

def rotate {α : Type} (n : ℕ) (l : List α) : List α := l.drop (n % l.length) ++ l.take (n % l.length)

theorem rotate_eq {α : Type} (n : ℕ) (l : List α) : rotate n l = l.rotate n :=
  (List.rotate_eq_drop_append_take_mod ..).symm

def ringSize : List CpStep → ℕ
  | [] => 2
  | .R _ :: r => ringSize r
  | .R' :: r => ringSize r
  | .Y :: r => ringSize r + 1
  | .H :: r => ringSize r
  | .U :: r => ringSize r + 2
  | .K :: r => ringSize r - 2 + 1
  | .A :: r => bif decide (2 < ringSize r) then ringSize r - 2 else ringSize r

theorem ringSize_eq (p : CProg) : ringSize p = cprsize p := by
  induction p with
  | nil => rfl
  | cons s p ih => cases s <;> simp [ringSize, cprsize, ih, sub2ifgt2, cond_eq_ite]

def kernelStep : CpStep → ℕ
  | .H => 1
  | _ => 0

def kernelSize : List CpStep → ℕ
  | [] => 0
  | s :: r => kernelSize r + kernelStep s

theorem kernelSize_eq (p : CProg) : kernelSize p = cpksize p := by
  induction p with
  | nil => rfl
  | cons s p ih => cases s <;> simp [kernelSize, cpksize, ih, kernelStep]

def add : Color → Color → Color
  | .c0, b => b
  | .c1, .c0 => .c1
  | .c1, .c1 => .c0
  | .c1, .c2 => .c3
  | .c1, .c3 => .c2
  | .c2, .c0 => .c2
  | .c2, .c1 => .c3
  | .c2, .c2 => .c0
  | .c2, .c3 => .c1
  | .c3, .c0 => .c3
  | .c3, .c1 => .c2
  | .c3, .c2 => .c1
  | .c3, .c3 => .c0

def next : Color → Color
  | .c0 => .c0
  | .c1 => .c2
  | .c2 => .c3
  | .c3 => .c1

def previous : Color → Color
  | .c0 => .c0
  | .c1 => .c3
  | .c2 => .c1
  | .c3 => .c2

def swap : Color → Color
  | .c0 => .c0
  | .c1 => .c1
  | .c2 => .c3
  | .c3 => .c2

def same : Color → Color → Bool
  | .c0, .c0 => true
  | .c1, .c1 => true
  | .c2, .c2 => true
  | .c3, .c3 => true
  | _, _ => false

theorem add_eq (a b : Color) : add a b = a + b := by revert a b; decide
theorem same_eq (a b : Color) : same a b = decide (a = b) := by revert a b; decide
theorem next_eq (a : Color) : next a = EdgePerm.e231 a := by revert a; decide
theorem previous_eq (a : Color) : previous a = EdgePerm.e312 a := by revert a; decide

def rotateTo : Color → Color → Color
  | .c0, c => c
  | .c1, c => c
  | .c2, c => previous c
  | .c3, c => next c

theorem rotateTo_eq (a b : Color) : rotateTo a b = EdgePerm.rotTo a b := by revert a b; decide

theorem swap_rotateTo_eq (a b : Color) :
    swap (rotateTo a b) = (EdgePerm.e132 * EdgePerm.rotTo a) b := by revert a b; decide

def single : Color → Ctree → Ctree
  | .c0, _ => .empty
  | .c1, t => Ctree.cons t .empty .empty
  | .c2, t => Ctree.cons .empty t .empty
  | .c3, t => Ctree.cons .empty .empty t

theorem single_eq (c : Color) (t : Ctree) : single c t = Ctree.consE c t := by cases c <;> rfl

def path (by' : Color) (swapped : Bool) : List Color → Ctree
  | [] => Ctree.simpleLeaf
  | c :: r => single (bif swapped then swap (rotateTo by' c) else rotateTo by' c) (path by' swapped r)

theorem path_false (a : Color) (l : List Color) :
    path a false l = Ctree.ofTrace (l.map (EdgePerm.rotTo a)) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [path, ih, single_eq, rotateTo_eq, Ctree.ofTrace]

theorem path_true (a : Color) (l : List Color) :
    path a true l = Ctree.ofTrace (l.map (EdgePerm.e132 * EdgePerm.rotTo a)) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [path, ih, single_eq, cond_true, swap_rotateTo_eq, Ctree.ofTrace, List.map_cons, List.foldr_cons]

def evenStep : Color → Color → List Color → Ctree → Ctree
  | _, .c0, _, _ => .empty
  | _, .c1, _, t => single .c1 t
  | a, .c2, r, _ => single .c2 (path a false r)
  | a, .c3, r, _ => single .c2 (path a true r)

def evenPath (a : Color) : List Color → Ctree
  | [] => Ctree.simpleLeaf
  | c :: r => evenStep a (rotateTo a c) r (evenPath a r)

theorem evenPath_eq (a : Color) (l : List Color) : evenPath a l = cfcbr1 (EdgePerm.rotTo a) l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [evenPath, cfcbr1, ih, rotateTo_eq]
    cases EdgePerm.rotTo a c <;> simp [evenStep, single_eq, path_false, path_true]

def branch : List Color → Ctree
  | [] => .empty
  | _ :: [] => .empty
  | _ :: c :: r => bif same c .c0 then .empty else evenPath c r

theorem branch_eq (l : List Color) : branch l = cpbranch l := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [branch, cpbranch, same_eq, evenPath_eq, cond_eq_ite]

def afterA (a b : Color) : List Color → List Color
  | [] => a :: b :: []
  | c :: r => c :: r

def extendStep : CpStep → (List Color → Ctree) → List Color → Ctree
  | .R n, f, l => f (rotate n l)
  | .R', f, l => bif decide (l.length < 2) then .empty else f (rotate (l.length - 1) l)
  | .U, f, l => union (f (.c1 :: .c1 :: l)) (union (f (.c2 :: .c2 :: l)) (f (.c3 :: .c3 :: l)))
  | .Y, _, [] => .empty
  | .Y, f, a :: l => union (f (next a :: previous a :: l)) (f (previous a :: next a :: l))
  | .K, _, [] => .empty
  | .K, _, _ :: [] => .empty
  | .K, f, a :: b :: l => bif same a b then .empty else f (add a b :: l)
  | .H, _, [] => .empty
  | .H, _, _ :: [] => .empty
  | .H, f, a :: b :: l =>
      bif same a b then union (f (next a :: next a :: l)) (f (previous a :: previous a :: l)) else f (b :: a :: l)
  | .A, _, [] => .empty
  | .A, _, _ :: [] => .empty
  | .A, f, a :: b :: l => bif same a b then f (afterA a b l) else .empty

theorem extendStep_eq (s : CpStep) (f : List Color → Ctree) (l : List Color) : extendStep s f l = cpcolor1 s f l := by
  cases s
  case R => simp [extendStep, cpcolor1, rotate_eq]
  case R' =>
    simp only [extendStep, cpcolor1, rotate_eq, cond_eq_ite, decide_eq_true_eq, Nat.lt_succ_iff]
  case U => simp [extendStep, cpcolor1, union_eq]
  case Y => rcases l with _ | ⟨a, l⟩ <;> simp [extendStep, cpcolor1, union_eq, next_eq, previous_eq]
  case K =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [extendStep, cpcolor1, same_eq, add_eq, cond_eq_ite]
  case H =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;>
      simp [extendStep, cpcolor1, same_eq, union_eq, next_eq, previous_eq, cond_eq_ite]
  case A =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [extendStep, cpcolor1, same_eq, afterA, cond_eq_ite]

/-- The steps go from the last to the first. -/
def extend : List CpStep → List Color → Ctree
  | [], l => branch l
  | s :: r, l => extendStep s (extend r) l

theorem extend_eq (p : CProg) : extend p = p.foldr cpcolor1 cpbranch := by
  induction p with
  | nil => funext l; exact branch_eq l
  | cons s p ih => funext l; rw [extend, ih, extendStep_eq]; rfl

def pair (a b : Color) : List Color := a :: a :: b :: b :: []

def firstColorings : List CpStep → Ctree
  | [] => extend [] (.c1 :: .c1 :: [])
  | .R _ :: r => firstColorings r
  | .Y :: r => extend r (.c1 :: .c2 :: .c3 :: [])
  | .U :: r => union (extend r (pair .c1 .c2)) (extend r (pair .c1 .c1))
  | .R' :: r => extend (.R' :: r) (.c1 :: .c1 :: [])
  | .H :: r => extend (.H :: r) (.c1 :: .c1 :: [])
  | .K :: r => extend (.K :: r) (.c1 :: .c1 :: [])
  | .A :: r => extend (.A :: r) (.c1 :: .c1 :: [])

theorem firstColorings_eq (p : CProg) : firstColorings p = cpcolor0 p := by
  induction p with
  | nil => simp only [firstColorings, cpcolor0, extend_eq]
  | cons s p ih => cases s <;> simp only [firstColorings, cpcolor0, extend_eq, ih, pair, union_eq]

def colorings (p : List CpStep) : Ctree := consRotated (firstColorings p.reverse)

theorem colorings_eq (p : CProg) : colorings p = cpcolor p := by
  rw [colorings, cpcolor, consRotated_eq, firstColorings_eq]

/-! ### Contracts -/

def rotateBack (n : ℕ) (l : List Bool) : List Bool := rotate (l.length - n % l.length) l

theorem rotateBack_eq (n : ℕ) (l : List Bool) : rotateBack n l = rotrMask n l := by
  rw [rotateBack, rotate_eq, rotrMask]

def count (b : Bool) : List Bool → ℕ
  | [] => 0
  | c :: r => count b r + bif (bif b then c else !c) then 1 else 0

theorem count_eq (b : Bool) (l : List Bool) : count b l = l.count b := by
  induction l with
  | nil => rfl
  | cons c r ih => cases b <;> cases c <;> simp [count, ih]

def allTrue : List Bool → Bool
  | [] => true
  | b :: r => b && allTrue r

theorem allTrue_eq (l : List Bool) : allTrue l = l.all id := by induction l <;> simp_all [allTrue]

def maskSize : List CpStep → ℕ
  | [] => 0
  | .R _ :: r => maskSize r
  | .Y :: [] => 0
  | .Y :: s :: r => maskSize (s :: r) + 1
  | .H :: r => maskSize r + 3
  | .R' :: _ => 0
  | .U :: _ => 0
  | .K :: _ => 0
  | .A :: _ => 0

theorem maskSize_eq (p : CProg) : maskSize p = ctrmsize p := by
  induction p with
  | nil => rfl
  | cons s p ih => cases s <;> cases p <;> simp_all [maskSize, ctrmsize]

def contains : List ℕ → ℕ → Bool
  | [], _ => false
  | m :: r, n => decide (m = n) || contains r n

theorem contains_eq (l : List ℕ) (n : ℕ) : contains l n = decide (n ∈ l) := by
  induction l with
  | nil => simp [contains]
  | cons m r ih => simp [contains, ih, eq_comm]

def maskFrom : List ℕ → ℕ → ℕ → List Bool
  | _, _, 0 => []
  | edges, i, n + 1 => contains edges i :: maskFrom edges (i + 1) n

theorem maskFrom_eq (l : List ℕ) (i n : ℕ) : maskFrom l i n = ctrmaskRec l i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [maskFrom, ctrmaskRec, ih, contains_eq]

def contractMask (c : Config) : List Bool := maskFrom c.contract 0 (maskSize c.prog)

theorem contractMask_eq (c : Config) : contractMask c = cfcontractMask c := by
  simp [contractMask, cfcontractMask, ctrmask, maskFrom_eq, maskSize_eq]

def tooFew (a b c : Bool) : Bool := bif a then b || c else b && c

theorem tooFew_eq (a b c : Bool) : tooFew a b c = notSparse a b c := by cases a <;> rfl

abbrev Steps := Option (List CpStep)

def addSteps : List CpStep → Steps → Steps
  | _, none => none
  | [], some r => some r
  | s :: _, some r => some (s :: r)

def lastY : List Bool → Steps
  | a :: b :: c :: _ => bif tooFew a b c then none else some (bif a || (b || c) then [] else [.Y])
  | _ => none

def ySteps (a b c : Bool) : List CpStep := bif a || b then [] else [bif c then .U else .Y]

def hSteps (b1 b2 b3 b4 b5 : Bool) : List CpStep :=
  bif b3 then []
  else bif b1 then (bif b2 then [.A] else (bif b5 then [] else [.K]))
  else bif b2 then (bif b4 then [] else [.K])
  else bif b4 then [bif b5 then .U else .Y] else [bif b5 then .Y else .H]

def contracted : List CpStep → List Bool → List Bool → Steps
  | [], _, _ => none
  | .R n :: r, ring, inner =>
      addSteps [.R (count false ((rotateBack n ring).take (n % ring.length)))] (contracted r (rotateBack n ring) inner)
  | .Y :: [], ring, _ => lastY ring
  | .Y :: s :: r, a :: b :: ring, c :: inner =>
      bif tooFew a b c then none else addSteps (ySteps a b c) (contracted (s :: r) (c :: ring) inner)
  | .Y :: _ :: _, _, _ => none
  | .H :: r, b1 :: b2 :: ring, b3 :: b4 :: b5 :: inner =>
      bif tooFew b3 b1 b4 || (tooFew b3 b2 b5 || (b1 && (b2 && allTrue ring))) then none
      else addSteps (hSteps b1 b2 b3 b4 b5) (contracted r (b4 :: b5 :: ring) inner)
  | .H :: _, _, _ => none
  | .R' :: _, _, _ => none
  | .U :: _, _, _ => none
  | .K :: _, _, _ => none
  | .A :: _, _, _ => none

theorem contracted_eq (p : CProg) (ring inner : List Bool) : contracted p ring inner = cfctr p ring inner := by
  induction p generalizing ring inner with
  | nil => simp [contracted, cfctr]
  | cons s p ih =>
    cases s
    case R n =>
      simp only [contracted, cfctr, ih, rotateBack_eq, count_eq]
      cases cfctr p (rotrMask n ring) inner <;> rfl
    case Y =>
      cases p with
      | nil =>
        rcases ring with _ | ⟨a, _ | ⟨b, _ | ⟨c, ring⟩⟩⟩ <;> simp only [contracted, cfctr, lastY, tooFew_eq]
        cases a <;> cases b <;> cases c <;> rfl
      | cons t p =>
        rcases ring with _ | ⟨a, _ | ⟨b, ring⟩⟩ <;> rcases inner with _ | ⟨c, inner⟩ <;>
          simp only [contracted, cfctr, tooFew_eq, ih]
        cases cfctr (t :: p) (c :: ring) inner <;> cases a <;> cases b <;> cases c <;> rfl
    case H =>
      rcases ring with _ | ⟨a, _ | ⟨b, ring⟩⟩ <;> rcases inner with _ | ⟨c, _ | ⟨d, _ | ⟨e, inner⟩⟩⟩ <;>
        simp only [contracted, cfctr, tooFew_eq, ih, allTrue_eq]
      cases cfctr p (d :: e :: ring) inner <;> cases ring.all id <;> cases a <;> cases b <;> cases c <;> cases d <;>
        cases e <;> rfl
    all_goals simp [contracted, cfctr]

abbrev Mask := List Bool × List Bool

/-- The two lists of a mask, as a pair. -/
def ofMask (m : CfMask) : Mask := (m.ring, m.kernel)

def noMask : Mask := ([], [])

def bandY : Bool → Mask → Mask
  | b, (a0 :: a1 :: ring, inner) => ((b || a0) :: false :: (b || a1) :: ring, inner)
  | _, _ => noMask

def bandH : Bool → Bool → Bool → Mask → Mask
  | b1, b0, b2, (a0 :: a1 :: a2 :: ring, inner) =>
      ((b0 || a0) :: b1 :: (b2 || a2) :: ring, (b0 || (b1 || (b2 || a1))) :: inner)
  | _, _, _, _ => noMask

def band : List CpStep → List Bool → Mask
  | [], _ => noMask
  | .R n :: r, mask => (rotate n (band r mask).1, (band r mask).2)
  | .Y :: [], _ => (false :: false :: false :: [], [])
  | .Y :: _ :: _, [] => noMask
  | .Y :: s :: r, b :: mask => bandY b (band (s :: r) mask)
  | .H :: r, b1 :: b0 :: b2 :: mask => bandH b1 b0 b2 (band r mask)
  | .H :: _, _ => noMask
  | .R' :: _, _ => noMask
  | .U :: _, _ => noMask
  | .K :: _, _ => noMask
  | .A :: _, _ => noMask

theorem band_eq (p : CProg) (m : List Bool) : band p m = ofMask (ctrband p m) := by
  induction p generalizing m with
  | nil => simp [band, ctrband, ofMask, noMask]
  | cons s p ih =>
    cases s
    case R n => simp only [band, ctrband, ih, ofMask, rotate_eq]
    case Y =>
      cases p with
      | nil => simp [band, ctrband, ofMask]
      | cons t p =>
        cases m with
        | nil => simp [band, ctrband, ofMask, noMask]
        | cons b m =>
          simp only [band, ctrband, ih]
          rcases ctrband (t :: p) m with ⟨_ | ⟨a, _ | ⟨c, r⟩⟩, k⟩ <;> rfl
    case H =>
      rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c, m⟩⟩⟩ <;> simp only [band, ctrband, ih]
      · rfl
      · rfl
      · rfl
      · rcases ctrband p m with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩, k⟩ <;> simp [bandH, ofMask, noMask, Bool.or_assoc]
    all_goals simp [band, ctrband, ofMask, noMask]

def orFirst : Bool → List Bool → List Bool
  | _, [] => []
  | b, a :: r => (a || b) :: r

def firstOr : Bool → List Bool → Bool
  | b, [] => b
  | _, a :: _ => a

def nearEnd : Mask → Mask
  | (b0 :: b1 :: [], _) => (b1 :: b0 :: [], [])
  | m => m

def nearY : Mask → Bool → Bool → Bool → Mask → Mask
  | _, b0, b1, b2, (a0 :: a2 :: ring, inner) => ((a0 || b1) :: (b0 || b2) :: (a2 || b1) :: ring, inner)
  | m, _, _, _, _ => m

def nearH : Mask → Bool → Bool → Bool → List Bool → Mask → Mask
  | _, b0, b1, b, rest, (a0 :: a1 :: ring, inner) =>
      ((a0 || b1) :: (b0 || (b || firstOr b0 rest)) :: orFirst b1 ring, (a1 || b1) :: inner)
  | m, _, _, _, _, _ => m

def near : List CpStep → Mask → Mask
  | [], m => nearEnd m
  | .R n :: r, m => (rotate n (near r (rotateBack n m.1, m.2)).1, (near r (rotateBack n m.1, m.2)).2)
  | .Y :: r, (b0 :: b1 :: b2 :: ring, inner) =>
      nearY (b0 :: b1 :: b2 :: ring, inner) b0 b1 b2 (near r (b0 :: b2 :: ring, inner))
  | .Y :: _, m => m
  | .H :: r, (b0 :: b1 :: ring, b :: inner) =>
      nearH (b0 :: b1 :: ring, b :: inner) b0 b1 b ring (near r (b0 :: b :: ring, inner))
  | .H :: _, m => m
  | .R' :: _, m => m
  | .U :: _, m => m
  | .K :: _, m => m
  | .A :: _, m => m

theorem orFirst_eq (b : Bool) (l : List Bool) : orFirst b l = cpadjTail b l := by cases l <;> rfl
theorem firstOr_eq (b : Bool) (l : List Bool) : firstOr b l = l.headD b := by cases l <;> rfl

theorem near_eq (p : CProg) (m : CfMask) : near p (ofMask m) = ofMask (cpadj m p) := by
  induction p generalizing m with
  | nil => rcases m with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩, k⟩ <;> simp [near, cpadj, ofMask, nearEnd]
  | cons s p ih =>
    cases s
    case R n =>
      have h := ih ⟨rotrMask n m.ring, m.kernel⟩
      simp only [ofMask] at h
      simp only [near, cpadj, ofMask, rotateBack_eq, h, rotate_eq]
    case Y =>
      rcases m with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩, k⟩
      · simp [near, cpadj, ofMask]
      · simp [near, cpadj, ofMask]
      · simp [near, cpadj, ofMask]
      · have h := ih ⟨a :: c :: r, k⟩
        simp only [ofMask] at h
        simp only [near, cpadj, ofMask, h]
        rcases cpadj ⟨a :: c :: r, k⟩ p with ⟨_ | ⟨x, _ | ⟨y, z⟩⟩, w⟩ <;> rfl
    case H =>
      rcases m with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, _ | ⟨c, k⟩⟩
      · simp [near, cpadj, ofMask]
      · simp [near, cpadj, ofMask]
      · simp [near, cpadj, ofMask]
      · simp [near, cpadj, ofMask]
      · simp [near, cpadj, ofMask]
      · have h := ih ⟨a :: c :: r, k⟩
        simp only [ofMask] at h
        simp only [near, cpadj, ofMask, h]
        rcases cpadj ⟨a :: c :: r, k⟩ p with ⟨_ | ⟨x, _ | ⟨y, z⟩⟩, w⟩ <;>
          simp [nearH, orFirst_eq, firstOr_eq, Bool.or_assoc]
    all_goals simp [near, cpadj, ofMask]

def oneFrom : ℕ → ℕ → ℕ → List Bool
  | _, _, 0 => []
  | face, i, n + 1 => decide (i = face) :: oneFrom face (i + 1) n

theorem oneFrom_eq (face i n : ℕ) : oneFrom face i n = (List.range' i n).map fun j => j == face := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [oneFrom, ih, List.range'_succ, beq_eq_decide]

def oneFace (p : List CpStep) (face : ℕ) : Mask :=
  (List.replicate (ringSize p) false, oneFrom face 0 (kernelSize p))

theorem oneFace_eq (p : CProg) (i : ℕ) : oneFace p i = ofMask (cfmask1 p i) := by
  simp [oneFace, ofMask, cfmask1, ringSize_eq, kernelSize_eq, oneFrom_eq, List.range_eq_range']

def chosen : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | b :: mask, x :: l => bif b then x :: chosen mask l else chosen mask l

theorem chosen_eq (m l : List Bool) : chosen m l = listMask m l := by
  induction m generalizing l with
  | nil => simp [chosen, listMask]
  | cons b m ih => cases l <;> cases b <;> simp [chosen, listMask, ih]

def isTriad (l : List Bool) : Bool := !allTrue l && decide (3 ≤ count true l)

theorem isTriad_eq (l : List Bool) : isTriad l = (l.contains false && decide (3 ≤ l.count true)) := by
  have h : (!allTrue l) = l.contains false := by
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp_all [allTrue]
  rw [isTriad, h, count_eq]

def hasTriad (m : Mask) (p : List CpStep) : ℕ → Bool
  | 0 => false
  | i + 1 =>
      isTriad (chosen m.1 (near p (oneFace p i)).1 ++ chosen m.2 (near p (oneFace p i)).2) || hasTriad m p i

theorem hasTriad_eq (m : CfMask) (p : CProg) (n : ℕ) : hasTriad (ofMask m) p n = cptriad m p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hasTriad, cptriad, ih, isTriad_eq, oneFace_eq, near_eq, chosen_eq, chosen_eq]; rfl

def isValid (mask : List Bool) (p : List CpStep) : Bool :=
  bif decide (count true mask = 4) then hasTriad (band p mask) p (kernelSize p)
  else decide (0 < count true mask) && decide (count true mask ≤ 3)

theorem isValid_eq (m : List Bool) (p : CProg) : isValid m p = validCtrm m p := by
  simp [isValid, validCtrm, band_eq, hasTriad_eq, count_eq, kernelSize_eq, cond_eq_ite]

def kept : Bool → Steps → Option Ctree
  | _, none => none
  | false, some _ => none
  | true, some steps => some (colorings steps)

def contractColorings (c : Config) : Option Ctree :=
  kept (isValid (contractMask c) c.prog)
    (contracted c.prog (List.replicate (ringSize c.prog) false) (contractMask c))

theorem contractColorings_eq (c : Config) : contractColorings c = contractCtree c := by
  simp only [contractColorings, contractCtree, isValid_eq, contractMask_eq, contracted_eq, ringSize_eq]
  cases cfctr c.prog (List.replicate (cprsize c.prog) false) (cfcontractMask c) <;>
    cases validCtrm (cfcontractMask c) c.prog <;> simp [kept, colorings_eq]

def leftOf : ℕ → ℕ → Ctree → Ctree
  | n, h + 2, t => unreached h n t
  | _, 1, _ => .empty
  | _, 0, _ => .empty

theorem leftOf_eq (n h : ℕ) (t : Ctree) : leftOf n h t = kempeTreeIterAt n h t := by
  rcases h with _ | _ | h <;> simp [leftOf, kempeTreeIterAt, unreached_eq]

def avoids : Option Ctree → Ctree → Bool
  | none, _ => false
  | some t, left => disjoint t left

def isReducible (n : ℕ) (c : Config) : Bool :=
  avoids (contractColorings c) (leftOf n (ringSize c.prog) (colorings c.prog))

theorem disjoint_comm (a b : Ctree) : a.disjoint b = b.disjoint a := by
  induction a generalizing b with
  | node x y z hx hy hz => cases b <;> simp [Ctree.disjoint, hx, hy, hz]
  | _ => cases b <;> simp [Ctree.disjoint]

/-- The check of one configuration is the one that is known to be sound. -/
theorem isReducible_eq (n : ℕ) (c : Config) : isReducible n c = checkReducibleNum n c := by
  simp only [isReducible, checkReducibleNum, contractColorings_eq, leftOf_eq, ringSize_eq, colorings_eq, kempeTreeNum]
  cases contractCtree c <;> simp [avoids, disjoint_eq, disjoint_comm]

end FourColor.Twin
