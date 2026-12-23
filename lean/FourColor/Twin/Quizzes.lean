import FourColor.Twin.Parts

/-!
# Quizzes, and the table that holds them

The original development keeps the quizzes in a tree of trees; the program in a list, by the place
of three arities. `Agree` says that both hold the same entries.
-/

set_option linter.unusedSimpArgs false

namespace FourColor.Twin

inductive Ask where
  | ask0
  | ask1 (a : ℕ)
  | askL (a : ℕ) (q : Ask)
  | askR (a : ℕ) (q : Ask)
  | askLR (a : ℕ) (l r : Ask)
  | askLL (a : ℕ) (q : Ask)
  | askRR (a : ℕ) (q : Ask)

structure Asks where
  first : Ask
  second : Ask

def ofAsk : Question → Ask
  | .ask0 => .ask0
  | .ask1 a => .ask1 a.toNat
  | .askL a q => .askL a.toNat (ofAsk q)
  | .askR a q => .askR a.toNat (ofAsk q)
  | .askLR a l r => .askLR a.toNat (ofAsk l) (ofAsk r)
  | .askLL a q => .askLL a.toNat (ofAsk q)
  | .askRR a q => .askRR a.toNat (ofAsk q)

def ofQuiz (q : Quiz) : Asks := ⟨ofAsk q.fst, ofAsk q.snd⟩

inductive Entries where
  | done
  | more (p q r : Ask) (rest : Entries)

abbrev Table := List Entries

def flipped : Ask → Ask
  | .ask0 => .ask0
  | .ask1 a => .ask1 a
  | .askL a q => .askR a (flipped q)
  | .askR a q => .askL a (flipped q)
  | .askLR a l r => .askLR a (flipped r) (flipped l)
  | .askLL a q => .askRR a (flipped q)
  | .askRR a q => .askLL a (flipped q)

theorem flipped_of (q : Question) : flipped (ofAsk q) = ofAsk q.flip := by
  induction q <;> simp_all [flipped, ofAsk, Question.flip]

def place (a b c : ℕ) : ℕ := ((a - 5) * 4 + (b - 5)) * 4 + (c - 5)

def noEntries : ℕ → Table
  | 0 => []
  | n + 1 => .done :: noEntries n

def entriesAt : Table → ℕ → Entries
  | [], _ => .done
  | e :: _, 0 => e
  | _ :: t, n + 1 => entriesAt t n

def setAt : Table → ℕ → Entries → Table
  | [], _, _ => []
  | _ :: t, 0, e => e :: t
  | x :: t, n + 1, e => x :: setAt t n e

theorem entriesAt_none (n i : ℕ) : entriesAt (noEntries n) i = .done := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i <;> simp [noEntries, entriesAt, ih]

theorem length_none (n : ℕ) : (noEntries n).length = n := by induction n <;> simp_all [noEntries]

theorem length_setAt (t : Table) (i : ℕ) (e : Entries) : (setAt t i e).length = t.length := by
  induction t generalizing i with
  | nil => rfl
  | cons x t ih => cases i <;> simp [setAt, ih]

theorem entriesAt_setAt (t : Table) (i j : ℕ) (e : Entries) (h : i < t.length) :
    entriesAt (setAt t i e) j = if i = j then e else entriesAt t j := by
  induction t generalizing i j with
  | nil => simp at h
  | cons x t ih =>
    cases i <;> cases j <;> simp [setAt, entriesAt]
    exact ih _ _ (by simpa using h)

def inTable (a b c : ℕ) : Bool :=
  leb 5 a && (leb a 11 && (leb 5 b && (leb b 8 && (leb 5 c && leb c 8))))

def put (a b c : ℕ) (p q r : Ask) (t : Table) : Table :=
  bif inTable a b c then setAt t (place a b c) (.more p q r (entriesAt t (place a b c))) else t

def putRotated (a b c : ℕ) (p q r : Ask) (t : Table) : Table :=
  bif ltb 8 a then put a b c p q r t else put a b c p q r (put b c a q r p (put c a b r p q t))

structure Normal where
  arity : ℕ
  left : Ask
  right : Ask

def normal : Ask → Option Normal
  | .ask0 => none
  | .ask1 a => some ⟨a, .ask0, .ask0⟩
  | .askL a q => some ⟨a, q, .ask0⟩
  | .askR a q => some ⟨a, .ask0, q⟩
  | .askLR a l r => some ⟨a, l, r⟩
  | .askLL _ _ => none
  | .askRR _ _ => none

def storeNormal : ℕ → Ask → ℕ → Ask → Option Normal → Option Normal → Table → Table
  | _, _, _, _, none, none, t => t
  | a, p, b, _, none, some n, t => putRotated a n.arity b p n.right n.left t
  | a, _, b, q, some m, none, t => putRotated a b m.arity m.left q m.right t
  | a, p, b, q, some m, some n, t =>
      bif ltb m.arity n.arity then putRotated a b m.arity m.left q m.right t
      else putRotated a n.arity b p n.right n.left t

def rightOf : Ask → Option Normal
  | .ask0 => none
  | .ask1 _ => none
  | .askL _ _ => none
  | .askR a q => some ⟨a, .ask0, q⟩
  | .askLR _ _ _ => none
  | .askLL _ _ => none
  | .askRR _ _ => none

def storeRight : Option Normal → Option Normal → Table → Table
  | none, _, t => t
  | some _, none, t => t
  | some m, some n, t => storeNormal m.arity m.right n.arity n.right (normal m.right) (normal n.right) t

def store (z : Asks) (t : Table) : Table := storeRight (rightOf z.first) (rightOf z.second) t

def flipRight : Asks → Option Normal → Option Normal → Asks
  | z, none, _ => z
  | z, some _, none => z
  | _, some m, some n => ⟨.askR m.arity (flipped n.right), .askR n.arity (flipped m.right)⟩

def flippedQuiz (z : Asks) : Asks := flipRight z (rightOf z.first) (rightOf z.second)

def addQuiz (z : Asks) (symmetric : Bool) (t : Table) : Table :=
  store z (bif symmetric then t else store (flippedQuiz z) t)

theorem flippedQuiz_of (z : Quiz) : flippedQuiz (ofQuiz z) = ofQuiz z.flip := by
  obtain ⟨p, q⟩ := z
  cases p <;> cases q <;> simp [flippedQuiz, ofQuiz, ofAsk, rightOf, flipRight, Quiz.flip, flipped_of]

/-! ### The table and the tree -/

def ofEntries : QuizTree → Entries
  | .leaf p q r t => .more (ofAsk p) (ofAsk q) (ofAsk r) (ofEntries t)
  | _ => .done

def IsNode : QuizTree → Prop
  | .node _ _ _ _ => True
  | _ => False

/-- Nodes at both levels below the hub's. -/
def Deep (t : QuizTree) : Prop := IsNode t ∧ ∀ b : QArity, b.toNat ≤ 8 → IsNode (t.get1 b)

def IsHub : QuizTree → Prop
  | .hubNode t _ _ _ => IsNode t
  | _ => False

def Shaped (t : QuizTree) : Prop := IsHub t ∧ ∀ a : QArity, Deep (t.get1 a)

structure Agree (tab : Table) (t : QuizTree) : Prop where
  length : tab.length = 112
  shaped : Shaped t
  same : ∀ a b c : QArity, b.toNat ≤ 8 → c.toNat ≤ 8 →
    entriesAt tab (place a.toNat b.toNat c.toNat) = ofEntries (QuizTree.get3 a b c t)

theorem get1_put1_hub {t : QuizTree} (h : IsHub t) (a b : QArity) (f : QuizTree → QuizTree) :
    (QuizTree.put1 b f t).get1 a = if b = a then f (t.get1 a) else t.get1 a := by
  rcases t with _ | _ | _ | ⟨_ | _ | ⟨x, y, z, w⟩ | _, u, v, s⟩ <;> try exact h.elim
  cases a <;> cases b <;> rfl

theorem hub_put1 {t : QuizTree} (h : IsHub t) (b : QArity) (f : QuizTree → QuizTree) :
    IsHub (QuizTree.put1 b f t) := by
  rcases t with _ | _ | _ | ⟨_ | _ | ⟨x, y, z, w⟩ | _, u, v, s⟩ <;> try exact h.elim
  cases b <;> trivial

theorem get1_put1_node {t : QuizTree} (h : IsNode t) (a b : QArity) (ha : a.toNat ≤ 8) (f : QuizTree → QuizTree) :
    (QuizTree.put1 b f t).get1 a = if b = a then f (t.get1 a) else t.get1 a := by
  rcases t with _ | _ | ⟨x, y, z, w⟩ | _ <;> try exact h.elim
  cases a <;> cases b <;> first | rfl | (simp [QArity.toNat] at ha)

theorem node_put1 {t : QuizTree} (h : IsNode t) (b : QArity) (f : QuizTree → QuizTree) :
    IsNode (QuizTree.put1 b f t) := by
  rcases t with _ | _ | ⟨x, y, z, w⟩ | _ <;> try exact h.elim
  cases b <;> trivial

theorem deep_put1 {t : QuizTree} (h : Deep t) (b c : QArity) (f : QuizTree → QuizTree) :
    Deep (QuizTree.put1 b (QuizTree.put1 c f) t) := by
  refine ⟨node_put1 h.1 _ _, fun a ha => ?_⟩
  rw [get1_put1_node h.1 _ _ ha]
  split
  · exact node_put1 (h.2 a ha) _ _
  · exact h.2 a ha

theorem shaped_put3 {t : QuizTree} (h : Shaped t) (a b c : QArity) (p q r : Question) :
    Shaped (QuizTree.put3 a b c p q r t) := by
  refine ⟨hub_put1 h.1 _ _, fun x => ?_⟩
  rw [QuizTree.put3, get1_put1_hub h.1]
  split
  · exact deep_put1 (h.2 x) _ _ _
  · exact h.2 x

theorem get3_put3 {t : QuizTree} (h : Shaped t) (a b c x y z : QArity) (hy : y.toNat ≤ 8) (hz : z.toNat ≤ 8)
    (p q r : Question) : QuizTree.get3 x y z (QuizTree.put3 a b c p q r t) =
      if a = x ∧ b = y ∧ c = z then .leaf p q r (QuizTree.get3 x y z t) else QuizTree.get3 x y z t := by
  rw [QuizTree.get3, QuizTree.get2, QuizTree.put3, get1_put1_hub h.1]
  by_cases h1 : a = x
  · rw [if_pos h1, get1_put1_node (h.2 x).1 _ _ hy]
    by_cases h2 : b = y
    · rw [if_pos h2, get1_put1_node ((h.2 x).2 y hy) _ _ hz]
      by_cases h3 : c = z <;> simp [h1, h2, h3, QuizTree.get3, QuizTree.get2]
    · simp [h1, h2, QuizTree.get3, QuizTree.get2]
  · simp [h1, QuizTree.get3, QuizTree.get2]

theorem toNat_bounds (a : QArity) : 5 ≤ a.toNat ∧ a.toNat ≤ 11 := by cases a <;> decide

theorem toNat_inj {a b : QArity} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [QArity.toNat] at h)

theorem inTable_of (a b c : QArity) : inTable a.toNat b.toNat c.toNat = decide (b.toNat ≤ 8 ∧ c.toNat ≤ 8) := by
  have := toNat_bounds a; have := toNat_bounds b; have := toNat_bounds c
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [inTable, leb_eq, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem agree_put {tab : Table} {t : QuizTree} (h : Agree tab t) (a b c : QArity) (p q r : Question) :
    Agree (put a.toNat b.toNat c.toNat (ofAsk p) (ofAsk q) (ofAsk r) tab) (QuizTree.put3 a b c p q r t) := by
  have ha := toNat_bounds a; have hb := toNat_bounds b; have hc := toNat_bounds c
  rw [put, inTable_of]
  by_cases hbc : b.toNat ≤ 8 ∧ c.toNat ≤ 8
  · rw [decide_eq_true hbc, cond_true]
    refine ⟨by rw [length_setAt, h.length], shaped_put3 h.shaped .., fun x y z hy hz => ?_⟩
    have hx := toNat_bounds x; have hy' := toNat_bounds y; have hz' := toNat_bounds z
    rw [entriesAt_setAt _ _ _ _ (by rw [h.length]; unfold place; omega), get3_put3 h.shaped _ _ _ _ _ _ hy hz,
      h.same _ _ _ hbc.1 hbc.2]
    by_cases he : a = x ∧ b = y ∧ c = z
    · obtain ⟨rfl, rfl, rfl⟩ := he; simp [ofEntries]
    · rw [if_neg he, if_neg, h.same _ _ _ hy hz]
      intro hp
      refine he ⟨toNat_inj ?_, toNat_inj ?_, toNat_inj ?_⟩ <;> unfold place at hp <;> omega
  · rw [decide_eq_false hbc, cond_false]
    refine ⟨h.length, shaped_put3 h.shaped .., fun x y z hy hz => ?_⟩
    rw [get3_put3 h.shaped _ _ _ _ _ _ hy hz, if_neg, h.same _ _ _ hy hz]
    rintro ⟨rfl, rfl, rfl⟩; exact hbc ⟨hy, hz⟩

theorem agree_putRotated {tab : Table} {t : QuizTree} (h : Agree tab t) (a b c : QArity) (p q r : Question) :
    Agree (putRotated a.toNat b.toNat c.toNat (ofAsk p) (ofAsk q) (ofAsk r) tab) (QuizTree.put a b c p q r t) := by
  rw [putRotated, QuizTree.put, ltb_eq]
  by_cases ha : 8 < a.toNat
  · rw [if_pos ha, decide_eq_true ha]; exact agree_put h ..
  · rw [if_neg ha, decide_eq_false ha]; exact agree_put (agree_put (agree_put h ..) ..) ..

theorem normal_of (p : Question) :
    (normal (ofAsk p) = none ∧ ∀ a l r, QuizTree.normq p ≠ .askLR a l r) ∨
      ∃ a l r, normal (ofAsk p) = some ⟨a.toNat, ofAsk l, ofAsk r⟩ ∧ QuizTree.normq p = .askLR a l r := by
  cases p
  case ask0 => exact .inl ⟨rfl, by simp [QuizTree.normq]⟩
  case askLL => exact .inl ⟨rfl, by simp [QuizTree.normq]⟩
  case askRR => exact .inl ⟨rfl, by simp [QuizTree.normq]⟩
  all_goals exact .inr ⟨_, _, _, rfl, rfl⟩

theorem agree_store {tab : Table} {t : QuizTree} (h : Agree tab t) (z : Quiz) :
    Agree (store (ofQuiz z) tab) (QuizTree.storeQz z t) := by
  obtain ⟨p, q⟩ := z
  cases p <;> cases q <;> try exact h
  rename_i a p b q
  change Agree (storeNormal a.toNat (ofAsk p) b.toNat (ofAsk q) (normal (ofAsk p)) (normal (ofAsk q)) tab) _
  simp only [QuizTree.storeQz]
  rcases normal_of p with ⟨hp, hp'⟩ | ⟨x, l, r, hp, hp'⟩ <;>
    rcases normal_of q with ⟨hq, hq'⟩ | ⟨y, l', r', hq, hq'⟩ <;> rw [hp, hq]
  · generalize QuizTree.normq p = m at hp'
    generalize QuizTree.normq q = n at hq'
    cases m <;> cases n <;> first | exact h | exact absurd rfl (hp' _ _ _) | exact absurd rfl (hq' _ _ _)
  · rw [hq']
    generalize QuizTree.normq p = m at hp'
    cases m <;> first | exact absurd rfl (hp' _ _ _) | exact agree_putRotated h a y b p r' l'
  · rw [hp']
    generalize QuizTree.normq q = n at hq'
    cases n <;> first | exact absurd rfl (hq' _ _ _) | exact agree_putRotated h a b x l q r
  · rw [hp', hq']
    simp only [storeNormal, ltb_eq, cond_eq_ite, decide_eq_true_eq]
    split <;> exact agree_putRotated h ..

theorem agree_add {tab : Table} {t : QuizTree} (h : Agree tab t) (z : Quiz) (s : Bool) :
    Agree (addQuiz (ofQuiz z) s tab) (QuizTree.storeCfQz z s t) := by
  rw [addQuiz, QuizTree.storeCfQz, flippedQuiz_of]
  cases s
  · exact agree_store (agree_store h _) _
  · exact agree_store h _

theorem agree_none : Agree (noEntries 112) QuizTree.empty := by
  refine ⟨length_none _, ⟨trivial, fun a => ⟨?_, fun b hb => ?_⟩⟩, fun a b c _ _ => ?_⟩
  · cases a <;> trivial
  · cases a <;> cases b <;> first | trivial | (simp [QArity.toNat] at hb)
  · rw [entriesAt_none, Hypermap.QuizTree.get3_empty]; rfl

/-! ### The quiz of a configuration -/

structure Edge where
  inside : Bool
  arity : ℕ
  question : Ask

abbrev Edges := List Edge

def ofEdge (e : RingQuestion) : Edge := ⟨e.isKernel, e.outerArity, ofAsk e.question⟩

def smallArity (n : ℕ) : ℕ :=
  bif eqb n 3 then 5 else bif eqb n 4 then 6 else bif eqb n 5 then 7 else bif eqb n 6 then 8
  else bif eqb n 7 then 10 else 9

def largeArity (n : ℕ) : ℕ :=
  bif eqb n 7 then 9 else bif eqb n 8 then 10 else bif eqb n 9 then 11 else smallArity n

theorem smallArity_of (n : ℕ) : smallArity n = (smallQArity n).toNat := by
  rcases lt_or_ge n 8 with h | h
  · interval_cases n <;> rfl
  · have e : smallQArity n = .qa9 := by unfold smallQArity; split <;> first | omega | rfl
    rw [e]; simp [smallArity, cond_eq_ite]; split_ifs <;> first | omega | rfl

theorem largeArity_of (n : ℕ) : largeArity n = (largeQArity n).toNat := by
  rcases lt_or_ge n 10 with h | h
  · interval_cases n <;> rfl
  · have e : largeQArity n = smallQArity n := by unfold largeQArity; split <;> first | omega | rfl
    rw [e, ← smallArity_of]; simp [largeArity, cond_eq_ite]; split_ifs <;> first | omega | rfl

def isNone : Ask → Bool
  | .ask0 => true
  | .ask1 _ => false
  | .askL _ _ => false
  | .askR _ _ => false
  | .askLR _ _ _ => false
  | .askLL _ _ => false
  | .askRR _ _ => false

def moreOf (e : Edge) (q : Ask) : Edge := ⟨e.inside, e.arity + 1, q⟩

def mergedAsk (a : ℕ) (p q : Ask) : Ask :=
  bif isNone p then (bif isNone q then .ask1 a else .askL a q)
  else (bif isNone q then .askR a p else .askLR a q p)

def yEdges (e1 e3 : Edge) (rest : Edges) (q : Ask) : Edges := moreOf e1 q :: moreOf e3 e3.question :: rest

def isOuter (n : ℕ) : Bool := !eqb n 0 && ltb n 5

def yOuter : Edge → Edge → Edges → Ask → Ask → Edges
  | e1, e3, rest, .ask0, .ask0 => yEdges e1 e3 rest .ask0
  | e1, e3, rest, .ask0, .askL a q => yEdges e1 e3 rest (.askLL a q)
  | _, _, _, .ask0, .ask1 _ => []
  | _, _, _, .ask0, .askR _ _ => []
  | _, _, _, .ask0, .askLR _ _ _ => []
  | _, _, _, .ask0, .askLL _ _ => []
  | _, _, _, .ask0, .askRR _ _ => []
  | e1, e3, rest, .askR a q, other => bif isNone other then yEdges e1 e3 rest (.askRR a q) else []
  | _, _, _, .ask1 _, _ => []
  | _, _, _, .askL _ _, _ => []
  | _, _, _, .askLR _ _ _, _ => []
  | _, _, _, .askLL _ _, _ => []
  | _, _, _, .askRR _ _, _ => []

def afterY (e1 e2 e3 : Edge) (rest : Edges) : Edges :=
  bif e2.inside then
    bif ltb 8 (smallArity e2.arity) then []
    else yEdges e1 e3 rest (mergedAsk (smallArity e2.arity) e1.question e2.question)
  else bif isOuter e2.arity then yOuter e1 e3 rest e1.question e2.question else []

def hEdges (e1 e3 : Edge) (rest : Edges) (p q : Ask) : Edges :=
  moreOf e1 p :: ⟨true, 1, q⟩ :: moreOf e3 e3.question :: rest

def hInner (e1 e3 : Edge) (rest : Edges) (a : ℕ) (p q : Ask) : Edges :=
  bif isNone p then
    bif isNone q then
      bif e1.inside then hEdges e1 e3 rest (.ask1 a) .ask0 else hEdges e1 e3 rest .ask0 (.ask1 a)
    else hEdges e1 e3 rest .ask0 (.askL a q)
  else bif isNone q then hEdges e1 e3 rest (.askR a p) .ask0 else []

def afterH (e1 e2 e3 : Edge) (rest : Edges) : Edges :=
  bif e2.inside then
    bif ltb 8 (smallArity (e2.arity + 1)) then []
    else hInner e1 e3 rest (smallArity (e2.arity + 1)) e1.question e2.question
  else bif ltb (e2.arity + 1) 5 && (isNone e1.question && isNone e2.question) then hEdges e1 e3 rest .ask0 .ask0
  else []

def noQuiz : Asks := ⟨.ask0, .ask0⟩

def lastQuiz : Edges → Asks
  | [] => noQuiz
  | _ :: [] => noQuiz
  | e1 :: e2 :: _ =>
      bif e1.inside && (e2.inside && (eqb (largeArity (e1.arity - 1)) (e1.arity + 1) &&
          leb (smallArity (e2.arity - 1)) 8)) then
        ⟨.askR (largeArity (e1.arity - 1)) e2.question, .askR (smallArity (e2.arity - 1)) e1.question⟩
      else noQuiz

def turnedEdges (n : ℕ) (l : Edges) : Edges :=
  l.drop (l.length - n % l.length) ++ l.take (l.length - n % l.length)

def compile : List CpStep → Edges → Asks
  | [], l => lastQuiz l
  | _ :: _, [] => noQuiz
  | _ :: _, _ :: [] => noQuiz
  | _ :: _, _ :: _ :: [] => noQuiz
  | .R n :: r, e1 :: e2 :: e3 :: rest => compile r (turnedEdges n (e1 :: e2 :: e3 :: rest))
  | .Y :: r, e1 :: e2 :: e3 :: rest => compile r (afterY e1 e2 e3 rest)
  | .H :: r, e1 :: e2 :: e3 :: rest => compile r (afterH e1 e2 e3 rest)
  | .R' :: _, _ :: _ :: _ :: _ => noQuiz
  | .U :: _, _ :: _ :: _ :: _ => noQuiz
  | .K :: _, _ :: _ :: _ :: _ => noQuiz
  | .A :: _, _ :: _ :: _ :: _ => noQuiz

theorem noQuiz_of : noQuiz = ofQuiz noquiz := rfl

theorem isNone_of (q : Question) : isNone (ofAsk q) = decide (q = .ask0) := by cases q <;> rfl

theorem isOuter_of (n : ℕ) : isOuter n = !decide (BadRingArity n) := by
  by_cases h : BadRingArity n <;> simp only [isOuter, eqb_eq, ltb_eq, h, decide_true, decide_false] <;>
    unfold BadRingArity at h <;> rw [Bool.eq_iff_iff] <;> simp <;> omega

theorem afterY_of (e1 e2 e3 : RingQuestion) (rest : List RingQuestion) :
    afterY (ofEdge e1) (ofEdge e2) (ofEdge e3) (rest.map ofEdge) = (cfquizY e1 e2 (rqsY e1 e3 rest)).map ofEdge := by
  obtain ⟨i1, a1, q1⟩ := e1
  obtain ⟨i2, a2, q2⟩ := e2
  simp only [afterY, ofEdge, smallArity_of, cfquizY, isOuter_of, ltb_eq, cond_eq_ite, BadSmallArity]
  cases i2
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hb : BadRingArity a2
    · simp [hb]
    · simp only [hb, decide_false, Bool.not_false, ite_true, ite_false]
      cases q1 <;> cases q2 <;> rfl
  · simp only [ite_true, decide_eq_true_eq]
    by_cases h : 8 < (smallQArity a2).toNat
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false]; cases q1 <;> cases q2 <;> rfl

theorem afterH_of (e1 e2 e3 : RingQuestion) (rest : List RingQuestion) :
    afterH (ofEdge e1) (ofEdge e2) (ofEdge e3) (rest.map ofEdge) = (cfquizH e1 e2 (rqsH e1 e3 rest)).map ofEdge := by
  obtain ⟨i1, a1, q1⟩ := e1
  obtain ⟨i2, a2, q2⟩ := e2
  simp only [afterH, ofEdge, smallArity_of, cfquizH, ltb_eq, cond_eq_ite, BadSmallArity]
  cases i2
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hb : a2 + 1 < 5
    · have hb' : ¬ BadRingArity (a2 + 1) := by unfold BadRingArity; omega
      simp only [hb, hb', decide_true, Bool.true_and, ite_false]
      cases q1 <;> cases q2 <;> rfl
    · have hb' : BadRingArity (a2 + 1) := by unfold BadRingArity; omega
      simp [hb, hb']
  · simp only [ite_true, decide_eq_true_eq]
    by_cases h : 8 < (smallQArity (a2 + 1)).toNat
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false]; cases i1 <;> cases q1 <;> cases q2 <;> rfl

theorem lastQuiz_of (l : List RingQuestion) : lastQuiz (l.map ofEdge) = ofQuiz (cfquizRec [] l) := by
  rcases l with _ | ⟨⟨i, a, p⟩, _ | ⟨⟨j, b, q⟩, l⟩⟩
  · rfl
  · rfl
  · simp only [List.map, lastQuiz, ofEdge, cfquizRec, largeArity_of, smallArity_of, eqb_eq, leb_eq, BadSmallArity,
      not_lt, cond_eq_ite]
    cases i <;> cases j <;> simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ite_false, ite_true,
      Bool.and_eq_true, decide_eq_true_eq, noQuiz_of]
    split <;> rfl

theorem turnedEdges_of (n : ℕ) (l : List RingQuestion) :
    turnedEdges n (l.map ofEdge) = (l.rotate (l.length - n % l.length)).map ofEdge := by
  rw [turnedEdges, List.length_map, List.rotate_eq_drop_append_take (Nat.sub_le ..), List.map_append, List.map_drop,
    List.map_take]

theorem compile_of (p : CProg) (l : List RingQuestion) : compile p (l.map ofEdge) = ofQuiz (cfquizRec p l) := by
  induction p generalizing l with
  | nil => exact lastQuiz_of l
  | cons s p ih =>
    rcases l with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, l⟩⟩⟩
    · cases s <;> rfl
    · cases s <;> rfl
    · cases s <;> rfl
    · cases s <;> try rfl
      · rename_i n
        have h := turnedEdges_of n (e1 :: e2 :: e3 :: l)
        simp only [List.map] at h
        simp only [List.map, compile, h, ih, cfquizRec]; rfl
      · simp only [List.map, compile, afterY_of, ih, cfquizRec]
      · simp only [List.map, compile, afterH_of, ih, cfquizRec]

def isCenter (p : List CpStep) (i : ℕ) : Bool :=
  allTrue (near p ((oneFace p i).1, (near p (oneFace p i)).2)).2

def hasCenter : List CpStep → ℕ → Bool
  | _, 0 => false
  | p, i + 1 => isCenter p i || hasCenter p i

theorem hasCenter_eq (p : CProg) (n : ℕ) : hasCenter p n = cpradius2 p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := near_eq p ⟨(cfmask1 p n).ring, (cpadj (cfmask1 p n) p).kernel⟩
    simp only [ofMask] at h
    have h0 := near_eq p (cfmask1 p n)
    simp only [ofMask] at h0
    simp only [hasCenter, cpradius2, ih, isCenter, oneFace_eq, ofMask, h0, h, allTrue_eq]

def firstEdges : ℕ → Edges
  | 0 => []
  | n + 1 => ⟨false, 0, .ask0⟩ :: firstEdges n

theorem firstEdges_of (n : ℕ) : firstEdges n = (List.replicate n initRingQuestion).map ofEdge := by
  induction n with
  | zero => rfl
  | succ n ih => rw [firstEdges, ih]; rfl

def quiz (c : Config) : Asks :=
  bif hasCenter c.prog (kernelSize c.prog) then compile c.prog (firstEdges (ringSize c.prog)) else noQuiz

theorem quiz_of (c : Config) : quiz c = ofQuiz (cfquiz c) := by
  rw [quiz, hasCenter_eq, kernelSize_eq, ringSize_eq, firstEdges_of, compile_of, cfquiz]
  cases cpradius2 c.prog (cpksize c.prog) <;> rfl

def addAll : List Config → Table → Table
  | [], t => t
  | c :: r, t => addAll r (addQuiz (quiz c) c.sym t)

def table (l : List Config) : Table := addAll l (noEntries 112)

theorem agree_addAll (l : List Config) {tab : Table} {t : QuizTree} (h : Agree tab t) :
    Agree (addAll l tab) (cfquizTreeRec t l) := by
  induction l generalizing tab t with
  | nil => exact h
  | cons c l ih =>
    have h' := agree_add h (cfquiz c) c.sym
    rw [addAll, quiz_of, cfquizTreeRec, List.map_cons, quizTreeRec]
    have hs := h'.shaped.1
    cases e : QuizTree.storeCfQz (cfquiz c) c.sym t with
    | hubNode a b d f => rw [e] at h'; exact ih h'
    | _ => rw [e] at hs; exact hs.elim

theorem agree_table (l : List Config) : Agree (table l) (cfquizTree l) := agree_addAll l agree_none

end FourColor.Twin
