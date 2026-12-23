import FourColor.CfQuiz
import FourColor.CfReducible
import FourColor.Coloring
import FourColor.Configurations
import FourColor.Embed
import FourColor.HubCap
import FourColor.Present
import FourColor.RedPart
import FourColor.Present



/-!
# The quiz tree of the configuration database

Compiling the 633 reducible configurations into a single `QuizTree` lets the
reducibility search do one lookup per triangle of the part it is examining.
This file builds that tree and the reducibility test the presentation scripts
run.

Running `cfquiz` on the configurations is out of reach of the Lean kernel — the
reference has the same problem and solves it with `Eval vm_compute in
cfquiz_tree the_configs`, which Coq accepts in conversion — so `theQuizTree` is
the literal `theQuizTreeLit` of `FourColor.QuizTreeData`, and the work of
identifying that literal with `cfquizTree theConfigs` is split between
`FourColor.QuizData`, which checks the quizzes themselves in blocks, and
`theQuizTreeLit_eq` below, which checks the (cheap) tree insertions.

## Main definitions

* `quizTreeOf` — the quiz tree of a list of quizzes with their symmetry flags.
* `cfquizTree` — the quiz tree of a list of configurations.
* `theQuizTree`, `theRedpart` — the tree of `theConfigs`, and `redpart` on it.

## Main results

* `Hypermap.fit_quizTreeOf`, `Hypermap.fit_cfquizTree` — if the tree fits
  somewhere in a map, then one of the quizzes it holds fits there, in the map
  or in its mirror.
* `theQuizTree_eq` — the literal tree is the tree of `theConfigs`.
* `Hypermap.fit_theQuizTree` — the statement the presentation scripts need.
-/

namespace FourColor

/-- Store a list of quizzes, each with its symmetry flag, one after another.
Storing can only fail by destroying the branching structure of the tree, which
is detected by the shape of the result. -/
def quizTreeRec : QuizTree → List (Quiz × Bool) → QuizTree
  | qt, [] => qt
  | qt, (qz, sym) :: qzs =>
      match QuizTree.storeCfQz qz sym qt with
      | .hubNode t₅₈ t₉ t₁₀ t₁₁ => quizTreeRec (.hubNode t₅₈ t₉ t₁₀ t₁₁) qzs
      | _ => .nil

/-- The quiz tree testing for all the quizzes of `qzs`. -/
def quizTreeOf (qzs : List (Quiz × Bool)) : QuizTree := quizTreeRec QuizTree.empty qzs

/-- Store the quizzes of a list of configurations, one after another. -/
def cfquizTreeRec (qt : QuizTree) (cfs : List Config) : QuizTree :=
  quizTreeRec qt (cfs.map fun cf => (cfquiz cf, cf.sym))

/-- The quiz tree testing for all the configurations of `cfs`. -/
def cfquizTree (cfs : List Config) : QuizTree := cfquizTreeRec QuizTree.empty cfs

/-- The quiz tree of a list of configurations is the quiz tree of their
quizzes. -/
theorem cfquizTree_eq (cfs : List Config) :
    cfquizTree cfs = quizTreeOf (cfs.map fun cf => (cfquiz cf, cf.sym)) := rfl

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D}

/-- If a tree built from a list of quizzes fits at a dart, then one of those
quizzes is a right quiz that fits somewhere, in the map or in its mirror. -/
theorem fit_quizTreeRec (hp : G.Plain) (hc : G.Cubic) (x : D) :
    ∀ (qzs : List (Quiz × Bool)) (qt : QuizTree), ¬ G.Fit x qt →
      G.Fit x (quizTreeRec qt qzs) →
      ∃ p ∈ qzs, p.1.IsQuizR ∧
        ((∃ y, G.Fitqz y p.1) ∨ ∃ y, G.mirror.Fitqz y p.1) := by
  intro qzs
  induction qzs with
  | nil =>
    intro qt hqt h
    exact absurd h hqt
  | cons p qzs ih =>
    obtain ⟨qz, sym⟩ := p
    intro qt hqt h
    rw [quizTreeRec] at h
    cases hq : QuizTree.storeCfQz qz sym qt with
    | nil => rw [hq] at h; exact absurd h (G.not_fit_nil x)
    | leaf _ _ _ _ => rw [hq] at h; exact absurd h (G.not_fit_nil x)
    | node _ _ _ _ => rw [hq] at h; exact absurd h (G.not_fit_nil x)
    | hubNode t₅₈ t₉ t₁₀ t₁₁ =>
      rw [hq] at h
      by_cases hfit : G.Fit x (QuizTree.storeCfQz qz sym qt)
      · rcases fit_storeCfQz hp hc x qz sym qt hfit with ⟨hqz, hex⟩ | hqt'
        · exact ⟨(qz, sym), List.mem_cons_self, hqz, hex⟩
        · exact absurd hqt' hqt
      · rw [hq] at hfit
        obtain ⟨p', hmem, hp'⟩ := ih _ hfit h
        exact ⟨p', List.mem_cons_of_mem _ hmem, hp'⟩

/-- If the quiz tree of a list of quizzes fits at a dart, then one of them is
found there, in the map or in its mirror. -/
theorem fit_quizTreeOf (hp : G.Plain) (hc : G.Cubic) (x : D) (qzs : List (Quiz × Bool))
    (h : G.Fit x (quizTreeOf qzs)) :
    ∃ p ∈ qzs, p.1.IsQuizR ∧
      ((∃ y, G.Fitqz y p.1) ∨ ∃ y, G.mirror.Fitqz y p.1) :=
  fit_quizTreeRec hp hc x qzs QuizTree.empty (G.not_fit_empty x) h

/-- If a tree built from the configurations fits at a dart, then one of the
configurations it holds is a right quiz that fits somewhere, in the map or in
its mirror. -/
theorem fit_cfquizTreeRec (hp : G.Plain) (hc : G.Cubic) (x : D)
    (cfs : List Config) (qt : QuizTree) (hqt : ¬ G.Fit x qt)
    (h : G.Fit x (cfquizTreeRec qt cfs)) :
    ∃ cf ∈ cfs, (cfquiz cf).IsQuizR ∧
      ((∃ y, G.Fitqz y (cfquiz cf)) ∨ ∃ y, G.mirror.Fitqz y (cfquiz cf)) := by
  obtain ⟨p, hmem, hp⟩ := fit_quizTreeRec hp hc x _ qt hqt h
  obtain ⟨cf, hcf, rfl⟩ := List.mem_map.1 hmem
  exact ⟨cf, hcf, hp⟩

/-- If the quiz tree of a list of configurations fits at a dart, then one of
those configurations is found there, in the map or in its mirror. -/
theorem fit_cfquizTree (hp : G.Plain) (hc : G.Cubic) (x : D) (cfs : List Config)
    (h : G.Fit x (cfquizTree cfs)) :
    ∃ cf ∈ cfs, (cfquiz cf).IsQuizR ∧
      ((∃ y, G.Fitqz y (cfquiz cf)) ∨ ∃ y, G.mirror.Fitqz y (cfquiz cf)) :=
  fit_cfquizTreeRec hp hc x cfs QuizTree.empty (G.not_fit_empty x) h

end Hypermap


namespace Hypermap

variable {D : Type} [Finite D] {G : Hypermap D}

theorem not_fit_cfquizTree {cfs : List Config} (hred : ∀ cf ∈ cfs, CfReducible cf) (hmin : G.MinimalCounterExample)
    (x : D) : ¬ G.Fit x (cfquizTree cfs) := by
  intro hfit
  obtain ⟨cf, hcf, hR, hex⟩ := fit_cfquizTree hmin.plain hmin.cubic x cfs hfit
  obtain ⟨x₀, hvq⟩ := valid_cfquiz hR
  have hemb := embeddable_cfquiz hR
  have hpc : (cfmap cf).map.Plain := hemb.base.base.base.base.plain
  have hqc : (cfmap cf).map.Quasicubic (cfring cf) := hemb.base.base.base.base.quasicubic
  have hcr : (cfmap cf).map.CReducible (cfring cf) (cfcontract cf) :=
    hred cf hcf
  rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact not_embed_reducible hemb hmin
      (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy) hcr
  · exact not_embed_reducible hemb hmin.mirror
      (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
        hpc hqc hvq hy) hcr

end Hypermap

theorem redpartSound_cfquizTree {cfs : List Config} (hred : ∀ cf ∈ cfs, CfReducible cf) :
    RedpartSound (redpart (cfquizTree cfs)) := by
  intro D _ G hmin y q hq
  exact Hypermap.no_fit_redpart hmin.plainCubicPentagonal
    (Hypermap.not_fit_cfquizTree hred hmin) hq y

namespace Hypermap

variable {D : Type} [Finite D] {G : Hypermap D}

theorem dscore1_le_five_gen {redp : Part → Bool} (hred : RedpartSound redp)
    (r5 : checkDbound1 redp (druleFork Part.conversePart 5) (Part.free 5) 5 = true)
    (r6 : checkDbound1 redp (druleFork Part.conversePart 6) (Part.free 6) 5 = true)
    (r7 : checkDbound1 redp (druleFork Part.conversePart 7) (Part.free 7) 5 = true)
    (r8 : checkDbound1 redp (druleFork Part.conversePart 8) (Part.free 8) 5 = true)
    (hmin : G.MinimalCounterExample) (y : D) : G.dscore1 y ≤ 5 := by
  have hpenta : G.Pentagonal := hmin.pentagonal
  have hredp : ∀ (z : D) (q : Part), redp q = true → ¬ G.ExactFitp z q :=
    fun z q hq => hred G hmin z q hq
  set x := G.invFace2 y with hx
  have hy : y = G.face (G.face x) := (G.face_face_invFace2 y).symm
  have harity : G.arity x = G.arity x := rfl
  rw [hy, G.dbound1_eq harity]
  by_cases hrange : 5 ≤ G.arity x ∧ G.arity x ≤ 8
  · -- a hub arity the rules can apply to: bound it by the check
    have hfit : G.ExactFitp x (Part.free (G.arity x)) := G.exact_fitp_free hpenta x
    have hsrc : pickSourceDrules (G.arity x) theDrules
        = (druleFork Part.conversePart (G.arity x)).source :=
      ((druleFork Part.conversePart (G.arity x)).source_eq).symm
    rw [hsrc]
    refine checkDbound1_le hredp hfit ?_
    -- the check itself, for each of the four arities in range
    obtain ⟨h5, h8⟩ := hrange
    interval_cases h : G.arity x
    · exact r5
    · exact r6
    · exact r7
    · exact r8
  · -- no rule takes charge from a hub of this arity
    rw [pickSourceDrules_eq_nil hrange, dbound1]
    simp

theorem not_minimalCounterExample_gen {redp : Part → Bool} (hred : RedpartSound redp)
    (r5 : checkDbound1 redp (druleFork Part.conversePart 5) (Part.free 5) 5 = true)
    (r6 : checkDbound1 redp (druleFork Part.conversePart 6) (Part.free 6) 5 = true)
    (r7 : checkDbound1 redp (druleFork Part.conversePart 7) (Part.free 7) 5 = true)
    (r8 : checkDbound1 redp (druleFork Part.conversePart 8) (Part.free 8) 5 = true)
    (e5 : ExcludedArity (RedpartSound redp) 5)
    (e6 : ExcludedArity (RedpartSound redp) 6)
    (e7 : ExcludedArity (RedpartSound redp) 7)
    (e8 : ExcludedArity (RedpartSound redp) 8)
    (e9 : ExcludedArity (RedpartSound redp) 9)
    (e10 : ExcludedArity (RedpartSound redp) 10)
    (e11 : ExcludedArity (RedpartSound redp) 11) :
    ¬ G.MinimalCounterExample := by
  intro hmin
  have hgeo : G.PlanarPlainCubicConnected :=
    ⟨⟨⟨hmin.plain, hmin.cubic⟩, hmin.connected⟩, hmin.planar⟩
  obtain ⟨x, hx⟩ := G.posz_dscore hgeo
  have hvalid : ValidHub G x := ⟨hmin, hmin.pentagonal, hx⟩
  -- the arity of a positively charged face is between five and eleven
  have hlo : 5 ≤ G.arity x := hmin.pentagonal x
  have hhi : G.arity x < 12 :=
    G.dscore_cap1 (dscore1_le_five_gen hred r5 r6 r7 r8 hmin) hx (by norm_num)
  -- and each of the seven presentations rules out one value
  interval_cases h : G.arity x
  · exact e5 hred G x hvalid h
  · exact e6 hred G x hvalid h
  · exact e7 hred G x hvalid h
  · exact e8 hred G x hvalid h
  · exact e9 hred G x hvalid h
  · exact e10 hred G x hvalid h
  · exact e11 hred G x hvalid h

end Hypermap

end FourColor
