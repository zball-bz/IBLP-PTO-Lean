import KPLevels.OldClock

/-! One external block over the entire real-coded old ordinal
clock. The two counters within a block are retained by placeAt.
This construction requires no simultaneous choice for arbitrary
real presentations of an ordinal. -/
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
namespace OldClock
variable {p q u v : Time G} {z : Item G} {F T I E : B.F} {x y : B.R} {r s : ℕ}
    {U : Rel G}
attribute [local instance] ordNum

def Label (G : Ground B) (r : ℕ) (p : Time G) (x : B.R) :=
  band G p=nth G (r+1) ∧ OrdinalName G (placeAt G p) x

def Row (G : Ground B) (r : ℕ) (F : B.F) (p : Time G) (z : Item G) :=
  ∃x y, Label G r p x ∧ Payload G y z ∧ G.edge F x y

def write (G : Ground B) (r : ℕ) (U : Rel G) (F : B.F) : Rel G :=
  fun p z => U p z ∨ Row G r F p z

def query (G : Ground B) (r : ℕ) (U : Rel G) (F : B.F) (x y : B.R) :=
  ∃ p z, Label G r p x ∧ Payload G y z ∧
    process 0 (base G) p z (OmegaY.PTO.Gap.Uniform.prev (write G r U F) p)

theorem Label.single (a : Label G r p x) (b : Label G r q x) : p=q :=
  place_unique (a.1.trans b.1.symm) (a.2.single b.2)

theorem label_low {p : X → Time G} {x : X → B.R}
    (v : Vis G Γ p) (u : Term Γ.real x) (r : ℕ) :
    Simple Γ (fun w => Label G r (p w) (x w)) := by
  refine (band_low v _).and ?_
  have a : Simple Γ (fun y => ∃ z : O (H G), placeAt G (p y)=z ∧ OrdinalName G z (x y)) := by
    refine exOrd (G:=G) ?_
    intro Y Δ π m z w
    exact (place_low (v.comp _ (visible_map G m)) w).and (ordinal_low w (m.real u))
  exact a.congr fun _ => ⟨by rintro ⟨_,rfl,f⟩;exact f,fun t => ⟨_,rfl,t⟩⟩

theorem row_low {p : X → Time G} {z : X → Item G} {f : X → B.F}
    (v : Vis G Γ p) (w : Obs G Γ z) (a : Term Γ.fam f) (r : ℕ) :
    Simple Γ (fun x => Row G r (f x) (p x) (z x)) := by
  refine exR ?_
  intro Y Δ π m i u
  refine exR ?_
  intro Z Θ ρ e j t
  have k := m.trans e
  exact (label_low (v.comp _ (visible_map G k)) (e.real u) r).and
    ((payload_low t (carry (unpack w) k)).and (G.edge_def (k.fam a) (e.real u) t))

theorem uniform (k : Uniform G U) (F : B.F) (r : ℕ) : Uniform G (write G r U F) :=
  fun a b => (k a b).or (row_low a b (.const _) r)

theorem earlier_low {p : X → Time G} {f : X → B.F} (h : Uniform G U)
    (w : Vis G Γ p) (a : Term Γ.fam f) (r : ℕ) :
    LowRead G Γ (fun x => OmegaY.PTO.Gap.Uniform.prev (write G r U (f x)) (p x)) := by
  intro Y Δ π e q z l u
  exact (lt_time l (w.comp _ (visible_map G e))).and ((h l u).or (row_low l u (e.fam a) r))

theorem step (h : Uniform G U) (r : ℕ) : RealClock.Step (M:=B) (query G r U) := by
  refine RealClock.make_step ?_
  intro X Γ f x y a u b
  refine quantTime (G:=G) ?_
  intro Y Δ π m p l
  refine exOld (G:=G) ?_
  intro Z Θ ρ j z d
  let k := m.trans j
  have w := l.comp ρ (visible_map G j)
  exact (label_low w (k.real u) _).and
    ((payload_low (k.real b) d).and (body (F:=process 0)
      (g:=fun y => OmegaY.PTO.Gap.Uniform.prev (write G r U (f (π (ρ y)))) (p (ρ y)))
      (Schedule.elementary 0) w (known_term d) (earlier_low h w (k.fam a) _)))

theorem mask (s : OldClock G I E) (h : Label G r p x) (u : RealClock.Restricts G I E F x T) :
    OmegaY.PTO.Gap.Uniform.prev (write G r U T) p =
    OmegaY.PTO.Gap.Uniform.prev (write G r U F) p := by
  funext q z
  apply propext
  refine and_congr_right fun l => or_congr Iff.rfl ?_
  refine exists_congr fun j => exists_congr fun y =>
    and_congr_right fun a => and_congr Iff.rfl ?_
  exact u.read.trans (and_iff_left ⟨(s.dom _).mpr ⟨_,a.2⟩,(s.cmp a.2 h.2).mpr
    (place_strict (a.1.trans h.1.symm) l)⟩)

theorem row_equation (s : OldClock G I E) (q : band G p=nth G (r+1))
    (a : ∀x, B.upper x I → ∃T, RealClock.Restricts G I E F x T ∧
      ∀y, G.edge F x y ↔ query G r U T x y) :
    Row G r F p z ↔ process 0 (base G) p z
      (OmegaY.PTO.Gap.Uniform.prev (write G r U F) p) := by
  constructor
  · rintro ⟨x,y,t,m,f⟩
    obtain ⟨T,u,k⟩ := a x ((s.dom _).mpr ⟨_,t.2⟩)
    obtain ⟨p',w,j,o,v⟩ := (k _).mp f
    obtain rfl := t.single j
    obtain rfl := m.single o
    rwa [mask s t u] at v
  intro d
  obtain ⟨x,b,_⟩ := ordinal_name G (placeAt G p)
  obtain ⟨y,m⟩ := payload z
  obtain ⟨T,u,k⟩ := a x ((s.dom _).mpr ⟨_,b⟩)
  have t : Label G r p x := ⟨q,b⟩
  exact ⟨_,_,t,m,(k _).mpr ⟨_,_,t,m,by rw [mask s t u];exact d⟩⟩

#print axioms row_equation
end OldClock
end
end GapStudy.GapNext.Rich
