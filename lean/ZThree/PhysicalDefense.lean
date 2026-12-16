import ZThree.ActualReply

/-! Introduction for actual boards, including the room invariant.
The presentation equation is maintained exactly. All quantified
counterexamples are bounded by the one chosen outer endpoint. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable [_root_.Countable M.R] [_root_.Countable M.F]
    {v : Generic W K P} {θ : Query} {c r : Obj D}
    {Q : Obj D → Prop}

def Internal (t : History.TrueArithmetic M) (v : Generic W K P) (c r : Obj D)
    (Q : Obj D → Prop) (y : Obj D) :=
  (Paint t v (actualCode c y) ∧ RoomFor t c r (actualCode c y) ∧
    display c (actualCode c y)=y) ∧ Q (actualCode c y)

theorem internal_support (H : Gauge W K P G) (t : History.TrueArithmetic M)
    (b : W.has c) (j : Here r) (h : v.Supported (OneArg D) Q) :
    v.Supported (OneArg D) (Internal t v c r Q) := by
  have d := (Datum.var (H:=H) (x:=id) (τ:=OneArg D) rfl).fst.fst
  have i := (Datum.snd H (OneArg D)).fst
  have y := Datum.snd H (extra (OneArg D))
  have w := cert_actualCode d y
  have m := (cert_Paint t w).and
    ((cert_RoomFor t d i w).and ((cert_display d w).eq y))
  have s := (m.supported v (.eq 0 0) (Mark.const H.numbers.zero)).and (w.supported h)
  have f : Subst W (OneArg D) (extra (extra (OneArg D))) (fun z => ((c,r),z)) :=
    ((Subst.one (Mark.const b)).bind (Mark.const (Scope.down H.numbers.omega j))).bind (Mark.id W)
  have p := s.comp f
  unfold Internal
  dsimp only [Function.comp_apply,id] at p
  exact p

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Paint.internal (p : Paint t v d) (u : RoomFor t c r d) (k : Q d) :
    Internal t v c r Q (display c d) := by
  unfold Internal
  rw [p.roundtrip]
  exact ⟨⟨p,u,rfl⟩,k⟩

theorem defend (e : Plays t H v θ) (b : Workspace v c) (j : Here r)
    (w : W.has d) (p : Paint t v d) (l : RoomFor t c r d)
    (h : Q d) (a : v.Supported (OneArg D) Q)
    (g : ∀ x, W.has x → Paint t v x → RoomFor t c r x → Q x → Good t G x)
    (next : ∀ x, W.has x → Paint t v x → RoomFor t c r x → Q x →
      ∀ k u, Challenge t v G θ x k u →
      ∃ y, W.has y ∧ Result t v x k u y ∧ (Q y ∨ Cert v G θ c r y)) :
    Cert v G θ c r d := by
  have named (x) (t : before x c) : W.has (actualCode c x) :=
    rebase_owned H H.numbers.zero b.present (Scope.lower b.present t)
  have lit (x) (m : before x c) (q : Internal t v c r Q x) : Visible t v c r x :=
    Eq.mp (congrArg (Visible t v c r) q.1.2.2)
      (q.1.1.visible H (named _ m) b q.1.2.1)
  refine p.win (establish e b j (p.display_in H w b l) (p.internal l h)
    (internal_support H t b.present j a) lit ?_ ?_)
  · intro x m q
    have k := g _ (named x m) q.1.1 q.1.2.1 q.2
    unfold Good at k ⊢
    rwa [rebase_sheet] at k
  intro x m q k u z
  have f := lit x m q
  have η := z.material e f b.present m
  obtain ⟨y,y',t',r'⟩ := next _ (named x m) q.1.1 q.1.2.1 q.2 _ _ η
  have r := t'.bound η e q.1.1 (named x m) y' b j q.1.2.1
  have l := t'.render η e q.1.1 (named x m) y' b j q.1.2.1
  rw [z.same_cut f,z.restore e f b.present m,q.1.2.2] at l
  exact ⟨_,t'.paint.display_in H y' b r,l,r'.imp (t'.paint.internal r)
    (fun q => q.literal e b.present)⟩

#print axioms defend
end GapStudy.ThreeSort.Local.Obj.Lab
