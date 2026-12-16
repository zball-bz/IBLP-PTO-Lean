import GapNext.OldSum

/-! A lexicographic sum chart gives a boundedly readable shift on all
offsets through q, including q itself. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g h i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K L P R S T W : U}


/-- The values of the first column are the ordinary ordinals themselves. -/
theorem first_column (H : HeadData V) (o : Head.Ord V a) (z0 : Index.Zero V z)
    (G : PacketTower.Chart V false a q c) (e : Index.Row V G.graph z j t) : j=t := by
  have col (u v : U) (r : Index.Row V G.graph z u v) : Mem V u a := by
    rcases (G.clean.typed r).1 with b|⟨h,_⟩
    · exact b.2
    exact (z0 _ (zero_in_one H z0 h)).elim
  have p : Def V {id} (fun u => ∀ x, Mem V x c → Index.Row V G.graph z u x → u=x) :=
    forall_mem (.const c) ((PacketTower.row H _ (.const _) (ident.fst id) (Term.snd _ id)).imp
      (Def.eq (ident.fst id) (Term.snd _ id)))
  suffices f : ∀ u, Levels.Through V a u → ∀ x, Mem V x c → Index.Row V G.graph z u x → u=x from
    f _ (.inl (col _ _ e)) _ (G.clean.typed e).2 e
  refine PacketTower.induction H o p ?_
  intro u m ih y my h
  apply Check.ext H
  intro x
  constructor
  · intro mu
    obtain ⟨v,d⟩ := G.total z x (.inl ⟨z0,m.down o mu⟩)
    have l := (G.cmp _ _ _ d _ _ _ h).2.mpr (.inr ⟨rfl,mu⟩)
    exact (ih _ mu _ (G.clean.typed d).2 d).symm ▸ l
  intro l
  obtain ⟨i,k,d⟩ := G.onto _ (G.ord.1 _ my _ l)
  obtain ⟨rfl,b⟩ := ((G.cmp _ _ _ d _ _ _ h).2.mp l).resolve_left (z0 _)
  exact ih _ b _ (G.clean.typed d).2 d ▸ b

/-- No clock computation on external ordinals. -/
structure Clock (H : HeadData V) (a q c : U) where
  index : U → U
  base : Head.Ord V a
  span : Head.Ord V q
  ord : Head.Ord V c
  end_eq : index q = c
  through : ∀ {i}, Levels.Through V q i → Levels.Through V c (index i)
  chart : ∀ {i}, Levels.Through V q i → ∀ x, Mem V x (index i) ↔
      Mem V x a ∨ ∃ j, Mem V j i ∧ index j = x
  small : HeadClock.Small₂ V (fun i v => index i = v)

theorem clock (H : HeadData V) (sum : Index.Plus V a q c) : Nonempty (Clock H a q c) := by
  classical
  obtain ⟨G⟩ := PacketTower.chart sum
  obtain ⟨o,t⟩ := PacketTower.one H
  have entry (i) (m : Mem V i q) := G.total o i (.inr ⟨t,m⟩)
  let f := fun i => if h : Mem V i q then (entry i h).choose else c
  have e (i) (m : Mem V i q) : Index.Row V G.graph o i (f i) := by
    rw [show f i = (entry i m).choose from dif_pos m]
    exact (entry i m).choose_spec
  have final : f q=c := dif_neg (irreflexive H q)
  have read (i j) (m : Mem V i q) : f i=j ↔ Index.Row V G.graph o i j :=
    ⟨fun l => l ▸ e i m,HeadClock.chart_injective G (e i m)⟩
  have inside {i} (m : Levels.Through V q i) : Levels.Through V c (f i) :=
    m.elim (fun l => .inl (G.clean.typed (e _ l)).2) (fun r => .inr (r.symm ▸ final))
  refine ⟨⟨f,sum.1,sum.2.1,G.ord,final,inside,?_,?_⟩⟩
  · intro i m x
    constructor
    · intro v
      obtain ⟨k,j,r⟩ := G.onto x ((inside m).down G.ord v)
      rcases (G.clean.typed r).1 with ⟨z,h⟩|⟨s,h⟩
      · exact .inl (first_column H sum.1 z G r ▸ h)
      obtain rfl := one_eq H s t
      refine .inr ⟨j,?_,(read _ _ h).mpr r⟩
      rcases m with mi|rfl
      · exact ((G.cmp _ _ _ r _ _ _ (e i mi)).2.mp v).resolve_left (irreflexive H _) |>.2
      exact h
    rintro (u|⟨j,l,rfl⟩)
    · rcases m with mi|rfl
      · exact sum_left H (HeadClock.cut_sum H G sum.1 sum.2.1 (e _ mi) t) _ u
      exact final.symm ▸ sum_left H sum _ u
    have r := e _ (m.down sum.2.1 l)
    rcases m with mi|rfl
    · exact (G.cmp _ _ _ r _ _ _ (e i mi)).2.mpr (.inr ⟨rfl,l⟩)
    exact final.symm ▸ (G.clean.typed r).2
  intro X Γ i v u w
  have test := Def.mem (V:=V) u (.const q)
  apply ((test.and (PacketTower.row H G.graph (.const o) u w)).or
    (test.neg.and (Def.eq (.const c) w))).congr
  intro x
  by_cases m : Mem V (i x) q
  · simp only [m,true_and,not_true_eq_false,false_and,or_false]
    exact (read _ _ m).symm
  simp only [m,false_and,not_false_eq_true,true_and,false_or]
  exact (show f (i x)=c from dif_neg m).symm ▸ Iff.rfl

namespace Clock
variable (A : Clock H a q c)

theorem zero (h : Levels.Through V q i) (e : Index.Zero V i) : A.index i = a := by
  apply Check.ext H
  intro x
  exact (A.chart h x).trans ⟨fun w => w.resolve_right (fun ⟨_,t,_⟩ => e _ t),Or.inl⟩

theorem monotone (m : Levels.Through V q j) (t : Mem V i j) : Mem V (A.index i) (A.index j) :=
  (A.chart m _).mpr (.inr ⟨i,t,rfl⟩)

theorem successive (m : Levels.Through V q j) (t : Levels.Before V i j) :
    Levels.Before V (A.index i) (A.index j) := by
  refine ⟨A.monotone m t.1,?_⟩
  intro y l
  have mi : Levels.Through V q i := .inl (m.down A.span t.1)
  rcases (A.chart m y).mp l with b|⟨r,v,rfl⟩
  · exact .inl ((A.chart mi y).mpr (.inl b))
  exact (t.2 _ v).imp (A.monotone mi) (congrArg A.index)

theorem limit (m : Levels.Through V q i) (ne : ¬Index.Zero V i) (u : ¬∃ j, Levels.Before V j i) :
    Endpoint.Limit V (A.index i) := by
  intro x h
  rcases (A.chart m x).mp h with b|⟨j,f,rfl⟩
  · obtain ⟨j,l⟩ := not_forall_not.mp ne
    exact ⟨A.index j,(A.chart (.inl (m.down A.span l)) x).mpr (.inl b),A.monotone m l⟩
  obtain ⟨y,k,p⟩ := PacketTower.succ H (m.ord A.span) f
  have l := k.resolve_right (by rintro rfl;exact u ⟨j,p⟩)
  exact ⟨A.index y,A.monotone (.inl (m.down A.span l)) p.1,A.monotone m l⟩

end Clock
#print axioms clock
#print axioms Clock.limit
#print axioms Clock.successive
end GapStudy.GapNext

