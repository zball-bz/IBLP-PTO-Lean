import Tiers.Position

/-! Bounded lookup in a finite stack of windows, independent of the
actual coding of nonstandard numbers in the head. -/
namespace OmegaY.PTO.Gap.Thin.RowRec.Stacked
open Function Reduct BoundedDef RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open GapStudy.Window Bare.Reglue
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {k r : ℕ} {c x f : U} {Γ : Set (X → U)}
variable {s t : Request H k r} {i j : U} {G : Book H c}
noncomputable section

theorem small_place {s : X → Request H k r} {z : X → Axis H}
    (v : Var H Γ s) (e : Point H Γ z) (n : ℕ) :
    Def V Γ (fun x => Place (s x) n (z x)) := by
  unfold Place
  refine v.split (P:=fun x u =>
    (∃ b : HeadClock.O H, (s x).target = b.val ∧ n = 0 ∧
      GOne.Low b (numberAt H u.val) ((s x).digits 0) (z x)) ∨
    ((s x).target = a H ∧ n = u.val+1 ∧ z x = (s x).digits 0)) ?_
  intro j
  refine Def.or (HullTriangle.exOrd ?_) ?_
  · intro Y Δ π m b l
    exact (Eval.axis_eq (m.point v.target) (Eval.axis (a:=fun y => (b y).val) l)).and
      ((Def.constProp H.height (n=0)).and (GOne.low_small (b:=b)
        (m:=fun _ => numberAt H j.val) l (Term.const _) (m.point (v.digits 0)) (m.point e)))
  exact (Eval.axis_eq v.target (Eval.constAxis (a H))).and
    ((Def.constProp H.height (n=j.val+1)).and (Eval.axis_eq e (v.digits 0)))

theorem entry_small (g : U) {s : X → Request H k r} {z : X → Axis H} {i : X → U}
    (v : Var H Γ s) (e : Point H Γ z) (u : Term Γ i) :
    Def V Γ (fun x => Graph.Entry V g (addressOf (s x) (z x)) (i x)) := by
  have a : GraphOf V Γ (fun x => addressOf (s x) (z x)) :=
    push_graph (g:=fun x => pack H k (tailDigits (s x))) e
      (pack_graph (f:=fun x => tailDigits (s x)) (fun j => v.digits j.succ))
  obtain ⟨p,t⟩ := PacketTower.parts H g
  apply (PacketTower.exists_mem (Term.const p)
    ((a Prod.fst (Map.fst Γ id) _ (Term.snd _ id)).and
      (Def.entry (Term.const g) (Term.snd _ _) (u.fst id)))).congr
  intro x
  constructor
  · rintro ⟨y,_,h,b⟩
    change addressOf (s x) (z x) = y at h
    subst y
    exact b
  rintro ⟨y,m,b⟩
  exact ⟨_,(t _ m _ _ b).1,rfl,y,m,b⟩

variable (S : Stack G x (k+1) (r+2))

def Located (s : Request H k r) (i : U) :=
  ∃ n : Fin (r+1), ∃ z, Place s n.val z ∧ Graph.Entry V (S.clock n.val) (addressOf s z) i

theorem small_located {s : X → Request H k r} {p : X → U}
    (v : Var H Γ s) (e : Term Γ p) :
    Def V Γ (fun x => Located S (s x) (p x)) := by
  refine Def.any H.height ?_
  intro j
  refine exAxis ?_
  intro Y Δ π m z b
  exact (small_place (v.comp m) b j.val).and (entry_small _ (v.comp m) b (m.term e))

theorem find (p : Live s) : ∃! i, Located S s i := by
  obtain ⟨n,z,h⟩ := exists_place p
  have valid := S.piece n (h.bound.trans (Nat.lt_succ_self _))
  obtain ⟨i,e,b,_⟩ := valid.1 _ (letter s z)
  refine ⟨i,⟨⟨n,h.bound⟩,z,h,e⟩,?_⟩
  rintro j ⟨y,t,q,a⟩
  obtain ⟨rfl,rfl⟩ := h.unique q
  exact b _ a

variable {S}

theorem Located.stamp (u : Located S s i) : Slot V c G.g H.height x i := by
  obtain ⟨n,z,p,e⟩ := u
  exact (S.piece _ (p.bound.trans (Nat.lt_succ_self _))).get (letter _ _) e

theorem Located.lt (h : Located S s i) (e : Located S t j) (p : s<t) : Mem V i j := by
  obtain ⟨l,z,q,y⟩ := h
  obtain ⟨n,u,b,f⟩ := e
  have v := b.bound.trans (Nat.lt_succ_self _)
  rcases q.lt b p with a|⟨a,m⟩
  · exact S.across a v (letter _ _) (letter _ _) y f
  obtain rfl := Fin.ext a
  exact (S.piece _ v).2 _ _ _ _ (letter _ _) (letter _ _) y f m

theorem Located.later (h : Located S s i) :
    ∃ j, Mem V j c ∧ Mem V i j ∧ Bare.Endpoint.Limit V j := by
  obtain ⟨l,z,q,y⟩ := h
  obtain ⟨w,v⟩ := PacketTower.word_exists H (k+1)
  obtain ⟨j,b,_,m,_,u,_⟩ := (S.piece (r+1) (Nat.lt_succ_self _)).1 _ v
  exact ⟨j,m,S.across q.bound (Nat.lt_succ_self _) (letter _ _) v y b,u⟩

end
#print axioms small_located
#print axioms Located.lt
end OmegaY.PTO.Gap.Thin.RowRec.Stacked
