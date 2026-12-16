import KPLevels.PhaseTask

/-! Solve the entire finite-dimensional clock in one ordinary
real-domain recursion, then return a bounded reading of the graph
in the common old-head universe. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
open Reduct Thin Thin.HeadClock
noncomputable section
variable {G : Local.Ground B}
open Windowed NameEval NameEval.Schedule
namespace Wide
variable {k : ℕ}
attribute [local instance] ordNum
variable {p q : Moment G k} {z : Item G} {I E F T : B.F} {x y : B.R}
    {P : OldDef.Hist.Body k}

def answers (G : Ground B) (k : ℕ) (F : B.F) : Rel G k :=
  fun p z => ∃x y, Name G p x ∧ Payload G y z ∧ G.edge F x y

def call (G : Ground B) (P : OldDef.Hist.Body k) (F : B.F) (x y : B.R) :=
  ∃p z, Name G p x ∧ Payload G y z ∧
    P (base G) p z (OmegaY.PTO.Gap.Uniform.prev (answers G k F) p)

theorem answers_low {p : X → Moment G k} {z : X → Item G} {f : X → B.F}
    (v : Seen G Γ p) (w : Obs G Γ z) (a : Term Γ.fam f) :
    Simple Γ (fun x => answers G k (f x) (p x) (z x)) := by
  refine exR ?_
  intro Y Δ π m i u
  refine exR ?_
  intro Z Θ ρ e j t
  have k := m.trans e
  exact (name_low (v.comp _ (visible_map G k)) (e.real u)).and
    ((payload_low t (carry (unpack w) k)).and (G.edge_def (k.fam a) (e.real u) t))

theorem past_low {p : X → Moment G k} {f : X → B.F}
    (w : Seen G Γ p) (a : Term Γ.fam f) :
    LowRead G Γ (fun x => OmegaY.PTO.Gap.Uniform.prev (answers G k (f x)) (p x)) := by
  intro Y Δ π e q z l u
  exact (time_lt l (w.comp _ (visible_map G e))).and (answers_low l u (e.fam a))

theorem call_low (G : Ground B) (h : OldDef.Hist.Elementary P) :
    RealClock.Step (M:=B) (call G P) := by
  refine RealClock.make_step ?_
  intro X Γ f x y a u b
  refine some_time (G:=G) ?_
  intro Y Δ π m p l
  refine exOld (G:=G) ?_
  intro Z Θ ρ j z d
  let e := m.trans j
  have w := l.comp ρ (visible_map G j)
  exact (name_low w (e.real u)).and
    ((payload_low (e.real b) d).and (body (F:=P)
      (g:=fun y => OmegaY.PTO.Gap.Uniform.prev (answers G k (f (π (ρ y)))) (p (ρ y)))
      h w (known_term d) (past_low w (e.fam a))))

theorem read_past (s : Clock G k I E) (h : Name G p x) (u : RealClock.Restricts G I E F x T) :
    OmegaY.PTO.Gap.Uniform.prev (answers G k T) p =
    OmegaY.PTO.Gap.Uniform.prev (answers G k F) p := by
  funext q z
  apply propext
  refine and_congr_right fun l => ?_
  exact exists_congr fun j => exists_congr fun y =>
    and_congr_right fun a => and_congr Iff.rfl (u.read.trans
      (and_iff_left ⟨(s.dom _).mpr ⟨_,a⟩,(s.cmp a h).mpr l⟩))

theorem equation (s : Clock G k I E)
    (a : ∀x, B.upper x I → ∃T, RealClock.Restricts G I E F x T ∧
      ∀y, G.edge F x y ↔ call G P T x y) :
    answers G k F p z ↔ P (base G) p z (OmegaY.PTO.Gap.Uniform.prev (answers G k F) p) := by
  constructor
  · rintro ⟨x,y,t,m,f⟩
    obtain ⟨T,u,l⟩ := a x ((s.dom _).mpr ⟨_,t⟩)
    obtain ⟨p',w,j,o,v⟩ := (l _).mp f
    obtain rfl := t.single j
    obtain rfl := m.single o
    rwa [read_past s t u] at v
  intro d
  obtain ⟨x,b,_⟩ := name_exists G p
  obtain ⟨y,m⟩ := payload z
  obtain ⟨T,u,l⟩ := a x ((s.dom _).mpr ⟨_,b⟩)
  exact ⟨_,_,b,m,(l _).mpr ⟨_,_,b,m,by rw [read_past s b u];exact d⟩⟩

theorem solve (s : RealClock.Scheme G) (h : OldDef.Hist.Elementary P) :
    Aux.Script.Solved P (base G) := by
  obtain ⟨I,E,c⟩ := clock G k
  obtain ⟨F,u⟩ := s.solve c.valid (call_low G h)
  exact ⟨answers G k F,collect (R:=answers G k F) (fun a b => answers_low a b (.const F)),
    fun _ _ => equation c u⟩

#print axioms solve
end Wide
end
end GapStudy.GapNext.Rich
