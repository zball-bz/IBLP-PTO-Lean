import ZThree.CertProgress

/-! Projection along a relation between actual boards. An old
witness can be quantified via its displayed code, which has a
fixed bound even though its decoded endpoint is that bound.
-/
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

variable {v : Generic W K P} {θ : Query} {c r l j' : Obj D} {R : Obj D → Obj D → Prop}

theorem Datum.supportedPair (a : Datum H τ x) (b : Datum H τ y)
    (s : v.Supported (extra (OneArg D)) (fun z => R z.1 z.2)) :
    v.Supported τ (fun z => R (x z) (y z)) := by
  obtain ⟨F,h,e⟩ := s
  refine ⟨fun z => F (x z,y z),?_,fun _ t =>
    e _ ((Active.one (a.owned _ t)).extra (b.owned _ t))⟩
  refine a.fst.price (R:=fun u i => F (i,y u.1) u.2) ?_
  refine b.fst.fst.price (R:=fun u j => F (u.2,j) u.1.2) ?_
  exact h.comp (((Subst.one (Mark.snd _ _).fst).bind (Mark.snd _ _)).bind
    (Mark.snd _ _).fst.fst)

def Shown (v : Generic W K P) (G : Obj D) (θ : Query) (c r : Obj D)
    (R : Obj D → Obj D → Prop) (x : Obj D) :=
  ∃ d, Cert v G θ c r d ∧ R d x

theorem shown_support (H : Gauge W K P G) (c' : W.has c) (k : Here r)
    (a : v.Supported (extra (OneArg D)) (fun z => R z.1 z.2)) :
    v.Supported (OneArg D) (Shown v G θ c r R) := by
  let τ := extra (extra (OneArg D))
  have x := (Datum.var (H:=H) (x:=id) (τ:=OneArg D) rfl).fst.fst
  have y := (Datum.snd H (OneArg D)).fst
  have z := Datum.snd H (extra (OneArg D))
  have h := (cert_actualCode x z).supportedPair y a
  have l : Subst W (extra (OneArg D)) τ (fun z => ((c,z.1),z.2)) :=
    ((Subst.one (Mark.const c')).bind (Mark.id W).fst).bind (Mark.snd _ _)
  have d := h.comp l
  have g := v.gamma H θ (Mark.const c') (Mark.const (Scope.down H.numbers.omega k))
    (Mark.snd W (OneArg D))
  have u := Generic.Supported.some (R:=fun y w =>
    v.marking (G:=G) θ c r w ∧ R (actualCode c w) y) true (Mark.const c') (g.and d)
  refine u.congr ?_
  intro x _
  exact ⟨fun ⟨w,b,m,h⟩ => ⟨_,⟨w,b,m,rfl⟩,h⟩,
    fun ⟨_,⟨w,b,m,rfl⟩,h⟩ => ⟨w,b,m,h⟩⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem project (p : Plays t H v θ) (b : Workspace v l) (m : Here j') (h : W.has c)
    (a : Cert v G θ c r d) (e : R d s) (w : W.has s) (f : Paint t v s)
    (u : RoomFor t l j' s) (k : v.Supported (extra (OneArg D)) (fun z => R z.1 z.2))
    (g : ∀ x y, R x y → Good t G x → Good t G y)
    (move : ∀ x y, Cert v G θ c r x → W.has y → Paint t v y → RoomFor t l j' y → R x y →
      ∀ k u, Challenge t v G θ y k u → ∃ x' y', Cert v G θ c r x' ∧ W.has y' ∧
        Result t v y k u y' ∧ R x' y') :
    Cert v G θ l j' s := by
  refine defend p b m w f u (Q:=Shown v G θ c r R)
    ⟨_,a,e⟩ (shown_support H h a.index k) ?_ ?_
  · rintro _ _ _ _ ⟨_,q,j⟩
    exact g _ _ j (q.good p h)
  rintro y v l z ⟨x,q,j⟩ k u f
  obtain ⟨x',y',r,d,o,e⟩ := move x y q v l z j _ _ f
  exact ⟨y',d,o,.inl ⟨x',r,e⟩⟩

#print axioms project
end GapStudy.ThreeSort.Local.Obj.Lab
