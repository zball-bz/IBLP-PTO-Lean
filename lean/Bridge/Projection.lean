import Bridge.Product
import Bridge.Padding

/-! Restrict a high-dimensional packet to a fixed row, keep an initial
block of letters constant and compose with the start-time graph. The
result is an actual set of ordered pairs, built by bounded separation. -/
namespace GapStudy.Window
open OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.BoundedDef OmegaY.PTO.Gap.Thin.PacketTower
open OmegaY.PTO.Gap.Thin.Canonical OmegaY.PTO.Gap.Thin.GridFormula
open OmegaY.PTO.Gap.Thin.RowRec OmegaY.PTO.Gap.Thin.RowRec.Padded
open HeadBackground (base)
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {p x y z : U} {k m w : ℕ} {N : Num V}
noncomputable section

theorem letters (H : HeadData V) (h : Mem V H.height p) (t : Head.Trans V p)
    (q : Levels.History.Closed V p) (a : Word V (List.replicate k H.height) x) :
    Mem V x p := by
  induction k generalizing x with
  | zero =>
    obtain ⟨u,b,c⟩ := PacketTower.zero H
    have e := zero_eq H c (show Index.Zero V x from a)
    exact e ▸ t _ h _ (H.height_ord.1 _ (omega_below H) _ b)
  | succ k ih =>
    rw [List.replicate_succ] at a
    obtain ⟨i,u,r,l,b⟩ := a
    obtain ⟨v,m,o⟩ := q.pair i u (l.elim (t _ h _) (fun e => e.symm ▸ h)) (ih b)
    exact ((base H).pair_eq o |>.trans ((base H).pair_eq r).symm) ▸ m

theorem room_all {i : ℕ} (M : Universe Truth.checks i true V) (a : U) :
    ∃ p, Head.Trans V p ∧ Levels.History.Closed V p ∧ Mem V M.height p ∧ Mem V a p := by
  obtain ⟨N,D,o,mo,b,_⟩ := tail M {a}
  have e : Levels.Through V D.c M.height := .inl (D.run.1.1 _ (D.stage _ mo).2 _ (D.stage _ mo).1)
  let G : Book M.toHeadData D.c := ⟨D.g,D.last,D.L,⟨D.run,D.rows⟩,D.head,e⟩
  have l := book_closed G (D.stage _ mo).2 (D.stage _ mo).1 (D.lim o mo)
  exact ⟨_,D.trans _ (.inl (D.stage o mo).2),l,D.height _ mo,b _ (Finset.mem_singleton_self _)⟩

theorem thin_products {i : ℕ} (M : Universe Truth.checks i true V) : Products V := by
  apply products M.toHeadData
  intro a b
  obtain ⟨u,e⟩ := (base M.toHeadData).double a b
  obtain ⟨p,t,q,_,r⟩ := room_all M u
  have ma := t _ r _ ((e a).mpr (.inl rfl))
  have mb := t _ r _ ((e b).mpr (.inr rfl))
  exact ⟨p,fun _ _ l h => q.pair _ _ (t _ ma _ l) (t _ mb _ h)⟩

def keyAt (H : HeadData V) (N : Num V) (w : ℕ) (z : U) :=
  (base H).pair N.val (pad H w z)

def traceAt (D : Data H m N) (w : ℕ) (x y : U) :=
  ∃ i, Mem V i D.d ∧ Graph.Entry V D.f (keyAt H N w x) i ∧ Graph.Entry V D.startGraph i y

theorem trace_small (D : Data H m N) (w : ℕ) :
    HeadClock.Small₂ V (traceAt D w) := by
  intro X Γ f g a b
  obtain ⟨p,t⟩ := parts H D.f
  have init : GraphOf V Γ f := fun _ _ π l _ u => Def.eq (l.term a) u
  have r : GraphOf V Γ (fun x => keyAt H N w (f x)) :=
    cons_graph H (Term.const _) (graph_pad H w init)
  let i := Term.snd (up Γ (id : U → U)) (id : U → U)
  let h := Term.snd Γ (id : U → U)
  apply (exists_mem (Term.const p)
    ((r Prod.fst (Map.fst Γ id) _ h).and
      (exists_mem (Term.const D.d)
        ((Def.entry (Term.const D.f) (h.fst id) i).and
          (Def.entry (Term.const D.startGraph) i ((b.fst id).fst id)))))).congr
  intro x
  constructor
  · rintro ⟨u,_,e,j,l,o,s⟩
    change keyAt H N w (f x) = u at e
    subst u
    exact ⟨j,l,o,s⟩
  rintro ⟨i,m,e,s⟩
  obtain ⟨j,mj,v⟩ := e
  exact ⟨_,(t _ mj _ _ v).1,rfl,i,m,⟨j,mj,v⟩,s⟩

theorem project {D : Data H (k+w) N} (pr : Products V)
    (allWords : ∀ u, Word V (List.replicate k H.height) u → Mem V u p)
    (o : U) (old : Mem V x (D.L (D.start o)))
    (post : ∀ u v z, Word V (List.replicate (k+w) H.height) z →
      Graph.Pair V u N.val z → Graph.Entry V D.f u v → Mem V o v) :
    ∃ f, Table V k D.c D.g H.height x f := by
  obtain ⟨f,h⟩ := graph H pr p D.c (trace_small D w)
  have placed (z) (l : Word V (List.replicate k H.height) z) :
      Vertex V (k+w) N.val H.height (keyAt H N w z) :=
    ⟨_,_,(base H).pair_spec _ _,.inr rfl,legal_pad w l⟩
  refine ⟨f,?_,?_⟩
  · intro z a
    obtain ⟨i,r,b⟩ := D.grid.2.2.2.2.1 _ (placed _ a)
    have mi := (D.grid.2.2.2.2.2.1 i).mpr ⟨_,r⟩
    have lt := post _ _ _ (legal_pad w a) ((base H).pair_spec _ _) r
    have l := (D.stage _ mi).2
    obtain ⟨_,_,row⟩ := D.rows _ (.inl l)
    refine ⟨D.start i,(h _ _).mpr ⟨allWords z a,l,i,mi,r,(D.startEntry _ mi _).mpr rfl⟩,
      ?_,l,(D.stage _ mi).1,D.lim _ mi,_,_,_,row,
      D.nested _ _ (D.inc _ _ lt mi) (.inl l) _ old⟩
    intro j e
    obtain ⟨_,_,u,mu,q,s⟩ := (h _ _).mp e
    obtain rfl := b _ q
    exact ((D.startEntry _ mu _).mp s).symm
  intro z y i j _ _ l r e
  obtain ⟨_,_,u,mu,q,s⟩ := (h _ _).mp l
  obtain ⟨_,_,v,mv,b,t⟩ := (h _ _).mp r
  rw [←(D.startEntry _ mu _).mp s,←(D.startEntry _ mv _).mp t]
  exact D.inc u v ((D.grid.2.2.2.2.2.2 _ _ _ _ ⟨q,b⟩).2.mp
    ⟨_,_,_,_,(base H).pair_spec _ _,(base H).pair_spec _ _,.inr ⟨rfl,earlier_pad H w e⟩⟩) mv

theorem supply_from {m : ℕ} (M : Universe Truth.checks m true V)
    (l : k ≤ m) : Supply M.toHeadData k := by
  obtain ⟨p,t,q,h,_⟩ := room_all M M.height
  have pr := thin_products M
  have b : ∀ z, Word V (List.replicate k M.height) z → Mem V z p :=
    fun _ => letters M.toHeadData h t q
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
  intro x
  obtain ⟨N,D,o,mo,par,e⟩ := tail M {x}
  obtain ⟨f,q⟩ := project (k:=k) (w:=w) (D:=D) pr b o (par _ (Finset.mem_singleton_self _)) e
  have ma : Levels.Through V D.c M.height := .inl (D.run.1.1 _ (D.stage _ mo).2 _ (D.stage _ mo).1)
  obtain ⟨v,t,u⟩ := D.rows _ ma
  exact ⟨D.c,D.g,D.last,f,D.run,⟨v,t,D.head ▸ u⟩,q⟩

end
#print axioms trace_small
#print axioms project
#print axioms supply_from
end GapStudy.Window
