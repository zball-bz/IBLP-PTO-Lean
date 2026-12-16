import ZThree.DoubleFrame

/-! Internal ranks transfer the least-member property back to
arbitrary old reals. The old set used in the last minimization is
allowed to be absent from the set-theoretic working scope. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
open Arithmetic OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term)

theorem image_low (u : M.R) (g : Obj D) :
    Unary false 0 (fun y => ∃ i, M.lower i u ∧ At g (natObj D i) y) := by
  have d : Binary false 0 (At g) :=
    ((constant g).entry (Mark.left _) (Mark.right _)).small.cost
  obtain ⟨A,k⟩ := d
  obtain ⟨V,h,t⟩ := Space.common A (counts D)
  refine ⟨V,?_⟩
  intro X Γ S ι s v a
  have y : Address Γ S ι := a id rfl
  refine zero.mpr (exN ?_)
  intro Y Δ π m i p
  have w := NatRead ((Forward.fixed t).trans (v.comp m)) (num p)
  exact (Simple.mem p (Term.const u)).and
    (zero.mp (k (s.comp m) ((Forward.fixed h).trans (v.comp m)) (seen_two w (y.comp m))))

namespace Frame
variable (A : Frame W) {q : Declared.Order}

include A in
theorem domain (d : Option ℕ) :
    ∃ a, W.has a ∧ Sub a (omegaObj D) ∧
      ∀ i, mem (natObj D i) a ↔ Descent.inside M.pred d i := by
  cases d with
  | none => exact ⟨_,A.nums.omega,fun _ => id,fun i => iff_of_true (nat_mem _ _) trivial⟩
  | some k =>
    obtain ⟨a,h,e⟩ := (A.test k (Mark.id W) (Mark.id W)).fast.sep A.nums.omega
    exact ⟨a,h,fun _ m => ((e _).mp m).1,fun i =>
      (e _).trans ((and_iff_right (nat_mem D i)).trans (A.values k i i))⟩

theorem intersects (h : W.has b) :
    ∃ X : A.view.R, ∀ i, A.view.lower i X ↔ mem (natObj D i) b := by
  obtain ⟨u,v,l⟩ := ((Mark.id W).mem (Mark.const h)).sep A.nums.omega
  exact ⟨A.real v (fun _ m => ((l _).mp m).1),fun i => (l _).trans (and_iff_right (nat_mem D i))⟩

theorem well (h : WO A.view q) (s : Sub a (omegaObj D))
    (p : ∀ i, mem (natObj D i) a ↔ Descent.inside M.pred q.dom i) :
    Well W a (A.rel q.rel) := by
  rintro b v ⟨x,l,m⟩
  obtain ⟨i,rfl⟩ := (numbers _).mp (s x l)
  obtain ⟨X,k⟩ := A.intersects v
  obtain ⟨j,e,o,t⟩ := h.2 X ⟨i,(p _).mp l,(k _).mpr m⟩
  refine ⟨_,(p _).mpr e,(k _).mp o,?_⟩
  intro y u r d
  obtain ⟨n,rfl⟩ := (numbers _).mp (s y u)
  exact t n ((p _).mp u) ((A.values _ _ _).mp r) ((k _).mpr d)

theorem wo_back (s : Schemas W (r+1)) (h : WO A.view q) : WO M q := by
  obtain ⟨a,u,m,t⟩ := A.domain q.dom
  obtain ⟨f,⟨g,_,e⟩,c⟩ := collapse s u (A.test _) (A.well h m t)
  refine ⟨h.1,?_⟩
  rintro X ⟨x,b,l⟩
  obtain ⟨y,⟨i,v,j⟩,w⟩ := (image_low X g).first (zero_iff.mpr D.B.low)
    ⟨_,x,l,(e _ _).mpr ⟨(t _).mpr b,rfl⟩⟩
  obtain ⟨z,rfl⟩ := (e _ _).mp j
  refine ⟨i,(t _).mp z,v,?_⟩
  intro n d r a
  have y := (t n).mpr d
  exact w _ (earlier (c.image y z ((A.values _ _ _).mpr r))) ⟨n,a,(e _ _).mpr ⟨y,rfl⟩⟩

end Frame
#print axioms Frame.wo_back
end GapStudy.ThreeSort.Double
