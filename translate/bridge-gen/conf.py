CRATES={'trees':['Color','Tree','Gram','Restrict','Start','Kempe','Program','Contract'],'rules':['Range','Part','Quiz','Compile','Discharge','Find','Hubcap','Script']}
TWINS={'trees':['Trees'],'rules':['Parts','Quizzes','Search','Rules']}
BASE={'State':'to_state','Config':'to_config','Ctree':'to_tree','Gtree':'to_grams','Color':'to_color','Step':'to_step'}
ALIAS={'Grams':'List Bool × Gtree','Colorings':'List Bool × Ctree','Cpair':'Ctree × Ctree','Gpair':'Gtree × Gtree','Mask':'List Bool × List Bool','Steps':'Option (List Step)'}
LIB={'++':['append-to'],'+':['add-is'],'-':['sub-is'],'*':['mul-is'],'%':['mod-is'],'leb':['ble-is'],'ltb':['ble-is'],'eqb':['beq-is'],'length':['length-to'],'drop':['drop-to'],'take':['take-to'],'reverse':['reverse-to'],'replicate':['replicate-to'],'get_or':['get_or-to'],'set':['set-to']}
EXTRA={'Program':['Color','Tree']};HEAD={};TAC={};SPECS={'Program':['Color','Tree']}
OVER={'Start':{
'repeat':"""pub repeat-to : (f : ℕ → Ctree → Ctree) (g : ℕ → tree_c.Ctree → tree_c.Ctree) → ((n : ℕ) (t : Ctree) → to_tree (f n t) ≡ g n (to_tree t))
    → (n : ℕ) (t : Ctree) → to_tree (our.repeat f n t) ≡ wTrees.repeat_from g n (to_tree t)
repeat-to f g h zero t = refl
repeat-to f g h (suc k) t = h (suc k) (our.repeat f k t) ∙ ap (g (suc k)) (repeat-to f g h k t)
""",
'dyck':"""pub dyck-to : (n m : ℕ) (t : Ctree) → to_tree (our.dyck n m t) ≡ wTrees.FourColor-Twin-dyck n m (to_tree t)
dyck-to zero m t = refl
dyck-to (suc n) m t = repeat-to (our.dyck n) (wTrees.FourColor-Twin-dyck n) (dyck-to n) (suc m) t
""",
'merge_line':"""pub merge_line-to : (x0 x1 x2 : Gpair) (x3 : List Gpair) (x4 : ℕ)
    → to_list (to_pair to_grams to_grams) (our.merge_line x0 x1 x2 x3 x4)
      ≡ wTrees.merge_line (to_pair to_grams to_grams x0) (to_pair to_grams to_grams x1) (to_pair to_grams to_grams x2)
        (to_list (to_pair to_grams to_grams) x3) x4
merge_line-to p q r [] zero = refl
merge_line-to p q r (o ∷ list) zero = refl
merge_line-to p q r [] (suc d) = refl
merge_line-to p q r (o ∷ list) (suc d) = simp (merge_line-to o p q list d)
""",
},'Program':{
'rotate':"""pub rotate-to : {A B : Type 0} ⦃c : Coded B⦄ (f : A → B) (n : ℕ) (l : List A) → to_list f (our.rotate n l) ≡ wTrees.rotate n (to_list f l)
rotate-to f n l = simp (append-to, drop-to, take-to, length-to, mod-is)
""",
'extend_step':"""pub extend_step-to : (x : Step) (f : List Color → Ctree) (g : prelude.List mc.Color → tree_c.Ctree)
    → ((l : List Color) → to_tree (f l) ≡ g (to_list to_color l)) → (l : List Color)
    → to_tree (our.extend_step x f l) ≡ wTrees.extend_step (to_step x) g (to_list to_color l)
extend_step-to (R n) f g h l = h (our.rotate n l) ∙ ap g (rotate-to to_color n l)
extend_step-to Back f g h l =
  cond-tree (ltb (length l) 2) empty (f (our.rotate (length l - 1) l))
    ∙ ap (λ t. cond (ltb (length l) 2) (to_tree empty) t) (h (our.rotate (length l - 1) l) ∙ ap g (rotate-to to_color (length l - 1) l))
    ∙ last-is (to_tree empty) (λ n. g (wTrees.rotate n (to_list to_color l))) (length l)
    ∙ ap (λ n. choose (numbers.Nat-ble (suc n) 2) (to_tree empty) (g (wTrees.rotate (numbers.Nat-sub n 1) (to_list to_color l)))) (sym (length-to to_color l))
extend_step-to U f g h l =
  bTree.union-to (f (C1 ∷ C1 ∷ l)) (specTree.union (f (C2 ∷ C2 ∷ l)) (f (C3 ∷ C3 ∷ l)))
    ∙ λ i. wTrees.union (h (C1 ∷ C1 ∷ l) i)
        ((bTree.union-to (f (C2 ∷ C2 ∷ l)) (f (C3 ∷ C3 ∷ l)) ∙ λ j. wTrees.union (h (C2 ∷ C2 ∷ l) j) (h (C3 ∷ C3 ∷ l) j)) i)
extend_step-to Y f g h [] = refl
extend_step-to Y f g h (a ∷ l) =
  bTree.union-to (f (specColor.next a ∷ specColor.previous a ∷ l)) (f (specColor.previous a ∷ specColor.next a ∷ l))
    ∙ λ j. wTrees.union ((h (specColor.next a ∷ specColor.previous a ∷ l) ∙ λ i. g (prelude.List-cons-con (bColor.next-to a i) (prelude.List-cons-con (bColor.previous-to a i) (to_list to_color l)))) j)
        ((h (specColor.previous a ∷ specColor.next a ∷ l) ∙ λ i. g (prelude.List-cons-con (bColor.previous-to a i) (prelude.List-cons-con (bColor.next-to a i) (to_list to_color l)))) j)
extend_step-to K f g h [] = refl
extend_step-to K f g h (a ∷ []) = refl
extend_step-to K f g h (a ∷ b ∷ l) =
  cond-out to_tree (specColor.same a b) empty (f (specColor.add a b ∷ l))
    ∙ λ i. choose (bColor.same-to a b i) (to_tree empty)
        ((h (specColor.add a b ∷ l) ∙ λ j. g (prelude.List-cons-con (bColor.add-to a b j) (to_list to_color l))) i)
extend_step-to H f g h [] = refl
extend_step-to H f g h (a ∷ []) = refl
extend_step-to H f g h (a ∷ b ∷ l) =
  cond-out to_tree (specColor.same a b) (specTree.union (f (specColor.next a ∷ specColor.next a ∷ l)) (f (specColor.previous a ∷ specColor.previous a ∷ l))) (f (b ∷ a ∷ l))
    ∙ λ k. choose (bColor.same-to a b k)
        ((bTree.union-to (f (specColor.next a ∷ specColor.next a ∷ l)) (f (specColor.previous a ∷ specColor.previous a ∷ l))
          ∙ λ j. wTrees.union ((h (specColor.next a ∷ specColor.next a ∷ l) ∙ λ i. g (prelude.List-cons-con (bColor.next-to a i) (prelude.List-cons-con (bColor.next-to a i) (to_list to_color l)))) j)
              ((h (specColor.previous a ∷ specColor.previous a ∷ l) ∙ λ i. g (prelude.List-cons-con (bColor.previous-to a i) (prelude.List-cons-con (bColor.previous-to a i) (to_list to_color l)))) j)) k)
        (h (b ∷ a ∷ l) k)
extend_step-to A f g h [] = refl
extend_step-to A f g h (a ∷ []) = refl
extend_step-to A f g h (a ∷ b ∷ l) =
  cond-out to_tree (specColor.same a b) (f (our.after_a a b l)) empty
    ∙ λ i. choose (bColor.same-to a b i) ((h (our.after_a a b l) ∙ ap g (after_a-to a b l)) i) (to_tree empty)
""",
'extend':"""pub extend-to : (x : List Step) (l : List Color) → to_tree (our.extend x l) ≡ wTrees.FourColor-Twin-extend (to_list to_step x) (to_list to_color l)
extend-to [] l = branch-to l
extend-to (x ∷ r) l = extend_step-to x (our.extend r) (wTrees.FourColor-Twin-extend (to_list to_step r)) (extend-to r) l
""",
}}
HEAD={'Program':['use ml.FourColor.Color as mc','from ml.Base.Iter use Coded']}


OLD={}
EXPAND={
'Restrict.restrict':[(0,{0:['zero','(suc h)'],1:['(split a b c)','(leaf t)','gone']})],
'Restrict.restrict_grams':[(2,{0:['leaf0','leaf1','leaf2','leaf3','leaf01','leaf12','leaf13','leaf23','empty']})],
}
OLD['Restrict.restrict_grams.1']="""gram_pairs-to (node a b c d) (our.restrict_grams a (our.push_all (p ∷ r))) (our.restrict_grams b (our.skip_all (p ∷ r)))
    (our.restrict_grams c (our.pop0_all (p ∷ r))) (our.restrict_grams d (our.pop1_all (p ∷ r)))
  ∙ rw (RS) (rw (push_all-to (p ∷ r), skip_all-to (p ∷ r), pop0_all-to (p ∷ r), pop1_all-to (p ∷ r)))"""

OLD['Contract.band.1']="""ap (λ q. (q, to_list (λ x. x) (our.band r mask).1)) (bProgram.rotate-to (λ x. x) n (our.band r mask).0)
  ∙ ap (λ q. (wTrees.rotate n q.0, q.1)) (band-to r mask)"""
OLD['Contract.near.1']="""ap (λ q. (q, to_list (λ x. x) (our.near r (our.rotate_back n m.0, m.1)).1))
    (bProgram.rotate-to (λ x. x) n (our.near r (our.rotate_back n m.0, m.1)).0)
  ∙ ap (λ q. (wTrees.rotate n q.0, q.1)) (near-to r (our.rotate_back n m.0, m.1) ∙ ap (λ q. wTrees.FourColor-Twin-near (to_list to_step r) (q, to_list (λ x. x) m.1)) (rotate_back-to n m.0))"""

PATH={'Contract.is_reducible','Kempe.unreached','Restrict.restrict_grams.1','Restrict.restrict.6','Restrict.restrict','Contract.band','Contract.near'}
POLY={'rotate':('bProgram.rotate-to','wTrees.rotate','nl'),'take':('take-to','lists.List-take','nl'),'drop':('drop-to','lists.List-drop','nl'),'reverse':('reverse-to','lists.List-reverse','l'),'replicate':('replicate-to','lists.List-replicate','ne')}
CTORS={'Some':(['?'],'prelude.Option-some-con')}

BASE.update({'Range':'to_range','Relation':'to_relation','Sector':'to_sector','Place':'to_place','Question':'to_question','Quiz':'to_quiz','Entries':'to_entries','Normal':'to_normal','Edge':'to_edge','Rules':'to_rules','Spot':'to_spot','Dart':'to_dart','Slot':'to_slot','Side':'to_side','Cap':'to_cap','Script':'to_plan'})
ALIAS.update({'Part':'List Sector','Table':'List Entries','Edges':'List Edge'})
MK={'between':'mk_range','quiz_of':'mk_quiz','asks':'mk_normal','edge':'mk_edge','rules_of':'mk_rules','dart':'mk_dart','slot':'mk_slot','side':'mk_side'}
P,Z,R,F='wParts.','wQuizzes.','wRules.','wSearch.'
TWN={('Range','compare'):P+'compare_range',('Range','meet'):P+'meet_range',('Part','at'):P+'range_of',('Part','«with»'):P+'with_range',
 ('Quiz','add'):Z+'add_quiz',('Quiz','size'):None,('Compile','more'):Z+'more_of',('Compile','merged'):Z+'merged_ask',('Compile','turned'):Z+'turned_edges',
 ('Script','turned'):R+'turned',('Find','is_reducible'):F+'is_reducible_part',('Part','compare'):P+'FourColor-Twin-compare',('Part','meet'):P+'FourColor-Twin-meet'}
RG='Range';QN='Question'
def c_(n,ts,m,k): CTORS[n]=(ts,m)
CTORS.update({'Plain':([RG]*2,P+'Sector-plain-con'),'Six':([RG]*2,P+'Sector-six-con'),'Seven':([RG]*3,P+'Sector-seven-con'),'Eight':([RG]*4,P+'Sector-eight-con'),
 'Ask1':(['ℕ'],Z+'Ask-ask1-con'),'AskL':(['ℕ',QN],Z+'Ask-ask_l-con'),'AskR':(['ℕ',QN],Z+'Ask-ask_r-con'),'AskLR':(['ℕ',QN,QN],Z+'Ask-ask_lr-con'),
 'AskLL':(['ℕ',QN],Z+'Ask-ask_ll-con'),'AskRR':(['ℕ',QN],Z+'Ask-ask_rr-con'),'More':([QN]*3+['Entries'],Z+'Entries-more-con'),'suc':(['ℕ'],'suc'),
 'One':(['ℕ']*3,R+'Cap-one-con'),'Two':(['ℕ']*4,R+'Cap-two-con'),'Split':(['Place','ℕ','ℕ','Bool','Script','Script'],R+'Plan-split-con'),
 'Similar':(['ℕ','ℕ','Bool'],R+'Plan-similar-con'),'Capped':(['List Cap'],R+'Plan-capped-con'),'R':(['ℕ'],'maps_step_r')})
LP='List Part'
FIELDS={('Rules','source'):LP,('Rules','target'):LP,('Side','part'):'Part',('Side','target'):LP,('Side','source'):LP,('Side','excluded'):LP}
TACT=set()
OVER['Quiz']={'place':None}
del OVER['Quiz']['place']
OVER['Range']={}
OVER['Part']={'sector_at':"""pub sector_at-to : (p : Part) (i : ℕ) → to_sector (our.sector_at p i) ≡ wParts.sector_at (to_list to_sector p) i
sector_at-to [] i = refl
sector_at-to (x ∷ p) zero = refl
sector_at-to (x ∷ p) (suc i) = sector_at-to p i
"""}
OVER['Quiz']={'no_entries':"""pub blank-to : (n : ℕ) → to_list to_entries (nl.replicate n End) ≡ wQuizzes.no_entries n
unfolding nl.replicate
blank-to zero = refl
blank-to (suc n) = λ i. prelude.List-cons-con wQuizzes.Entries-done-con (blank-to n i)

pub no_entries-to : to_list to_entries our.no_entries ≡ wQuizzes.no_entries 112
no_entries-to = blank-to 112

pub entries_at-to : (t : Table) (i : ℕ) → to_entries (nl.get_or t i End) ≡ wQuizzes.entries_at (to_list to_entries t) i
entries_at-to [] i = refl
entries_at-to (x ∷ t) zero = refl
entries_at-to (x ∷ t) (suc i) = entries_at-to t i

pub set_at-to : (t : Table) (i : ℕ) (e : Entries) → to_list to_entries (nl.set t i e) ≡ wQuizzes.set_at (to_list to_entries t) i (to_entries e)
set_at-to [] i e = refl
set_at-to (x ∷ t) zero e = refl
set_at-to (x ∷ t) (suc i) e = λ j. prelude.List-cons-con (to_entries x) (set_at-to t i e j)
""",
'put':"""pub put-to : (a b c : ℕ) (p q r : Question) (t : Table) → to_list to_entries (our.put a b c p q r t)
    ≡ wQuizzes.FourColor-Twin-put a b c (to_question p) (to_question q) (to_question r) (to_list to_entries t)
put-to a b c p q r t =
  let e = nl.get_or t (our.place a b c) End in
  cond-out (to_list to_entries) (our.in_table a b c) (nl.set t (our.place a b c) (More p q r e)) t
    ∙ λ i. choose (in_table-to a b c i)
        ((set_at-to t (our.place a b c) (More p q r e)
          ∙ λ j. wQuizzes.set_at (to_list to_entries t) (place-to a b c j)
              (wQuizzes.Entries-more-con (to_question p) (to_question q) (to_question r)
                ((entries_at-to t (our.place a b c) ∙ ap (wQuizzes.entries_at (to_list to_entries t)) (place-to a b c)) j))) i)
        (to_list to_entries t)
"""}
HEAD['Quiz']=['use native.List as nl']

EXPAND['Part.compare']=[(0,{0:['[]','(x ∷ p)']})]
TP='prelude.List wParts.Sector'; TL='prelude.List ('+TP+')'
SD='wRules.FourColor-Twin-Side'
FT={'Part → Bool':(TP+' → Bool',['Part']),'Part → List Part → ℕ → Bool':(f'{TP} → {TL} → ℕ → Bool',['Part',LP,'ℕ']),
 'OneSide':(f'{TP} → {TL} → {TL} → {TL} → ℕ → Bool',['Part',LP,LP,LP,'ℕ']),
 'TwoSides':(f'{TP} → {TL} → {TL} → {TL} → {SD} → ℕ → ℕ → Bool',['Part',LP,LP,LP,'Side','ℕ','ℕ'])}
# where our sum groups its terms otherwise than the twin: the proof that regroups it, and the sum
REGROUP={'Hubcap.times.2':('plus-assoc (cond (eqb i j) 1 0) (cond (eqb i k) 1 0) (our.times i caps)','cond (eqb i j) 1 0 + (cond (eqb i k) 1 0 + times i caps)')}
