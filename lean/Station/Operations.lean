import Station.Return

/-! Physical conditions sufficient for the proof-theoretic bound.
All roles here are positions and explicit arrow derivations. -/
namespace GapStudy.Station
open GapStudy.Refutation Refutation.Lineage
variable {m s : ℕ} {a b : Mark m}

open scoped Classical in
noncomputable def finish (f : Move a b) : Move a b where
  act := fun x => if x=a then b else f.act x
  prior := by
    intro i x t
    rw [if_neg (Earlier.ne (a:=x) (b:=a) ⟨i,t⟩)]
    exact f.prior t
  inside := by
    intro y h i x t
    rw [if_neg (Earlier.ne h),if_neg (Earlier.ne (a:=x) (b:=a)
      (Lineage.Prev.trans (T:=lineages m) ⟨i,t⟩ h))]
    exact f.inside h t

theorem finish_head (f : Move a b) : (finish f).act a=b := if_pos rfl
theorem finish_moves (f : Move a b) : f.agrees (finish f) :=
  fun _ l => (if_neg (Earlier.ne l)).symm

namespace Geometry
variable (G : Geometry m)

structure SimpleStep (w v : G.W) : Prop where
  height : G.height v ≤ G.height w
  retained : G.Retained w v
  edge : ∃ f : G.Step w v, Arc m f

def Reserve :=
  ∀ n, ∃ d, ∀ w, d ≤ G.pay w →
    ∃ u, G.atM w=G.atM u ∧ G.height u ≤ G.height w ∧ G.Retained w u ∧ n ≤ G.pay u ∧
      ∃ v, n ≤ G.pay v ∧ G.stored u v ∧ Mark.same (G.atM u) (G.atM v) ∧ G.SimpleStep u v

def StartNew :=
  ∀ n, ∃ d, ∀ w, d ≤ G.pay w → ∃ v,
    n ≤ G.pay v ∧ Mark.prev (G.atM w) (G.atM v) ∧ G.SimpleStep w v ∧ G.height v < G.height w

def Batch :=
  ∀ s, ∃ d, ∀ w, d ≤ G.pay w → ∀ n : ℕ, ∃ v : ℕ → G.W,
    (∀ i, G.height (v i) ≤ G.height w ∧ G.Retained w (v i) ∧
        Continues (m+1) (G.atM w) (G.atM (v i))) ∧
    (∀ i, i≤n → s ≤ G.pay (v i)) ∧
    ∀ i, i<n → G.stored (v (i+1)) (v i) ∧ Mark.same (G.atM (v (i+1))) (G.atM (v i))

structure Local : Prop where
  reserve : G.Reserve
  start : G.StartNew
  batch : G.Batch
  restore : G.Restore
  retreat : G.Retreat

variable {G} {w v : G.W}

theorem SimpleStep.strong (h : G.SimpleStep w v) :
    ∃ f : G.scale.G.Hom w v, Arc m f.val := by
  obtain ⟨f,l⟩ := h.edge
  have e := l.eq (finish_moves f)
  exact ⟨⟨finish f,simple h.height (finish_head f) h.retained e⟩,e⟩

theorem StartNew.ticks (h : G.StartNew) : G.Ticks := by
  intro n
  obtain ⟨d,e⟩ := h n
  refine ⟨d,?_⟩
  intro w l
  obtain ⟨v,u,_,j,q⟩ := e w l
  obtain ⟨f,_⟩ := j.strong
  exact ⟨v,⟨f⟩,u,q⟩

theorem Local.realize (h : G.Local) : (G.atlas h.start.ticks).Operations := by
  constructor
  · exact fun _ _ f => f.property.active _
  · exact fun _ _ f => f.property.can.align
  · intro s
    obtain ⟨k,b⟩ := h.reserve s
    refine ⟨k,?_⟩
    intro w l
    obtain ⟨u,p,z,d,c,v,r,t,k,q⟩ := b w l
    have y : Continues (m+1) (G.atM w) (G.atM u) := by rw [p];exact Continues.refl _ _
    obtain ⟨g,j⟩ := q.strong
    exact ⟨u,⟨y.move,d.full z y⟩,c,v,g,r,t,k,j⟩
  · intro s
    obtain ⟨k,b⟩ := h.start s
    refine ⟨k,?_⟩
    intro w l
    obtain ⟨v,r,t,q,_⟩ := b w l
    obtain ⟨g,j⟩ := q.strong
    exact ⟨v,g,r,t,j⟩
  · exact fun _ _ _ _ l f v => h.restore.command _ l f v
  · exact fun _ _ l _ _ _ _ _ _ _ _ a b c => h.restore.main _ l a b c
  · exact fun _ _ l _ _ a b k e => h.retreat.gate _ l a b k e
  intro s
  obtain ⟨d,l⟩ := h.batch s
  refine ⟨d,?_⟩
  intro w z n
  obtain ⟨v,f,t,b⟩ := l w z n
  refine ⟨v,fun i => ⟨(f i).2.2.move,(f i).2.1.full (f i).1 (f i).2.2⟩,t,?_⟩
  intro i l
  refine ⟨(b _ l).1,(b _ l).2,?_⟩
  intro x j
  have y : Earlier x (G.atM w) := ⟨false,j⟩
  exact ((f (i+1)).2.2.unmoved x y).trans ((f i).2.2.unmoved x y).symm

theorem Local.upper (h : G.Local) (l : ∀ d, ∃ w, d ≤ G.pay w ∧
    G.height w < IBLP.Shift.R (Fragments.point m)) :
    Fragments.B ThreeSort.Arithmetic.Primitive.reading (ThreeSort.Tagged.T (m+1)) (Fragments.point m) :=
  h.realize.bound l

#print axioms Local.upper
end Geometry
end GapStudy.Station
