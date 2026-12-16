/-
Some proof steps adapted from Gap/PacketNest in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BarePlace
import OneYTruth.BareGap.Done

/-! The ordinal of a stage and its carrier occur in each later
level of the same packet. The induction predicate is bounded. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


open Levels.History

structure Book (H : HeadData V) (c : U) where
  g : U
  last : U
  L : U → U
  F : Family V c g last L
  head : L H.height = H.carrier
  atHead : Levels.Through V c H.height

theorem testOrd {e : X → U} (f : Term Γ e) :
    Def V Γ (fun x => Head.Ord V (e x)) :=
  (trans_set f).and (forall_mem f (trans_set (Term.snd _ id)))

theorem traceTest {e d : X → U} (f : Term Γ e) (g : Term Γ d) :
    Def V Γ (fun x => HeadClock.Trace V (e x) (d x)) := by
  have r := (PacketTower.sub (V:=V) g f).and (forall_mem f
    ((testOrd (Term.snd _ id)).imp (Def.mem (Term.snd _ _) (g.fst id))))
  have m := forall_mem g (testOrd (V:=V) (Term.snd _ id))
  refine (r.and m).congr ?_
  intro x
  constructor
  · rintro ⟨⟨s,t⟩,u⟩
    exact fun z => ⟨fun h => ⟨s _ h,u _ h⟩,fun h => t _ h.1 h.2⟩
  intro h
  exact ⟨⟨fun _ p => ((h _).mp p).1,fun _ l q => (h _).mpr ⟨l,q⟩⟩,fun _ p => ((h _).mp p).2⟩

namespace Book
variable (D : Book H c)
theorem through (D : Book H c) (i : U) (m : Levels.Through V c i) (h : Levels.Through V i H.height) :
    PacketTower.Below V H.carrier (D.L i) := by
  rcases h with b|rfl
  · rw [←D.head]
    exact D.F.nested H _ _ b m
  rw [D.head]
  exact fun _ p => p

theorem room (m : Levels.Through V c i) (u : Mem V H.height i) : RoomFor H (D.L i) :=
  ⟨D.F.trans H _ m,D.through i m (.inl u),at_height H D.F D.head m u⟩

theorem step (m : Levels.Through V c j) (n : Levels.Before V i j) : Step V (D.L i) (D.L j) :=
  (D.F.step H m n (D.F.trans H _ (.inl (m.down D.F.run.1 n.1)))).1

theorem contains (m : Levels.Through V c j) (n : Mem V i j) (a : Levels.Through V i H.height) :
    Mem V (D.L i) (D.L j) := by
  obtain ⟨u,h,d⟩ := PacketTower.succ H (m.ord D.F.run.1) n
  have w := D.through i (.inl (m.down D.F.run.1 n)) a _ ((H.old _).mp H.shared)
  have l := (D.step (m.trans D.F.run.1 h) d).level H w
  rcases h with e|rfl
  · exact D.F.nested H _ _ e m _ l
  exact l

theorem trace :
    ∀ i, Levels.Through V c i → Levels.Through V i H.height → HeadClock.Trace V (D.L i) i := by
  let Q := fun i y => Levels.Through V i H.height → HeadClock.Trace V y i
  have b : Def V (up {id} id) (fun x : U × U => Q x.1 x.2) :=
    ((Def.mem (Term.const _) (ident.fst id)).or (Def.eq (Term.const _) (ident.fst id))).imp
      (traceTest (Term.snd _ id) (ident.fst id))
  apply D.F.process H (Q:=Q) b
  intro i m ih e
  rcases e with ai|rfl
  case inr =>
    rw [D.head]
    exact fun z => (H.ordinals _).trans (and_congr (H.old z) Iff.rfl)
  have o := m.ord D.F.run.1
  obtain ⟨_,_,p⟩ := D.F.rows _ m
  obtain ⟨_,_,_,_,lim,_⟩ := D.F.run.2.2.2.1 _ _ _ _ p
  by_cases h : ∃ j, Levels.Before V j i
  · obtain ⟨j,v⟩ := h
    have t := ih j v.1 (v.2 _ ai)
    have tr := D.F.trans H _ (.inl (m.down D.F.run.1 v.1))
    have st := D.F.step H m v tr
    have mj : Mem V j (D.L i) := by
      obtain ⟨s,ms,d⟩ := HeadClock.trace_exists st.1 (D.contains m v.1 (v.2 _ ai))
      have eq := Check.ext H s j fun z => (d _).trans (t _).symm
      exact eq ▸ ms
    intro z
    constructor
    · intro l
      refine ⟨?_,PairLex.member_ord o l⟩
      rcases v.2 _ l with f|rfl
      · exact st.1.sub H ((t _).mp f).1
      exact mj
    rintro ⟨l,k⟩
    by_cases y : Mem V z (D.L j)
    · exact o.1 _ v.1 _ ((t _).mpr ⟨y,k⟩)
    rw [←HeadClock.Trace.born H tr t k (st.2 _ l) y]
    exact v.1
  have eq := lim ⟨fun f => f _ ai,h⟩
  intro z
  constructor
  · intro l
    have oz := PairLex.member_ord o l
    by_cases a : Mem V z H.height
    · exact ⟨(D.room m ai).2.1 _ ((H.old _).mp ((H.ordinals _).mp a).1),oz⟩
    have down := PacketTower.smaller H oz H.height_ord a
    have lo : Levels.Through V z H.height := by
      by_cases q : Mem V H.height z
      · exact .inl q
      exact .inr (HeadClock.initial_eq H oz H.height_ord.1 down q).symm
    obtain ⟨u,r,f⟩ := PacketTower.succ H o l
    have inside := r.resolve_right (by rintro rfl; exact h ⟨_,f⟩)
    exact ⟨D.F.nested H _ _ inside m _ ((ih _ inside (Levels.Through.trans (PairLex.member_ord o inside) (.inl f.1) lo) _).mp f.1).1,oz⟩
  rintro ⟨l,k⟩
  obtain ⟨j,mj,a,v,t,e,mz⟩ := (eq _).mp l
  obtain rfl := D.F.unique e
  by_cases aj : Mem V H.height j
  · exact o.1 _ mj _ ((ih _ mj (.inl aj) _).mpr ⟨mz,k⟩)
  have le := smaller H H.height_ord (PairLex.member_ord o mj) aj
  have mz' : Mem V z H.carrier := by
    rw [←D.head]
    by_cases y : Mem V j H.height
    · exact D.F.nested H _ _ y D.atHead _ mz
    obtain rfl := HeadClock.initial_eq H H.height_ord (o.2 _ mj) le y
    exact mz
  exact o.1 _ ai _ ((H.ordinals _).mpr ⟨(H.old _).mpr mz',k⟩)
end Book
#print axioms Book.trace
end OmegaY.PTO.Gap.Thin.Bare.Reglue
