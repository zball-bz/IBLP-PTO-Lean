import PanelTack.Finish

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

def Mentions (A : World) (s r : A.N) :=
  ∀ i, occurs A i (pts A r) → i<nxt A s → on A s i
theorem Mentions_def {Γ : Context} {s r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) :
    Def Γ (fun A ctx => Mentions A (s A ctx) (r A ctx)) := by
  unfold Mentions
  route_form


theorem Mentions.refs (l : Literal A r) (h : Mentions A s r) :
    Refs A s (append A (raw A s) r) := by
  intro i b t x e p
  rw [append_size] at t
  have f : i=nxt A s := le_antisymm t b
  rw [f,nxt,append_read,l] at e
  exact h x e p

theorem added_live (a : Live A s) (l : Literal A x)
    (d : Reach A (append A (raw A s) x)) (u : father A x=tip A s)
    (g : Mentions A s x) (n o h r : A.N)
    (v : Route A (addRow A s x n o h r)) :
    Live A (addRow A s x n o h r) := by
  have b := added a x n o h r
  exact ⟨v,(added_tack a l u n o h r).covers a (b.rows.symm ▸ g.refs l),b.rows.symm ▸ d⟩

structure Silent (A : World) (s u : A.N) : Prop where
  src : Live A s
  ready : Live A u
  norm : Normalize A u
  tack : Tack A s u
  idle : ¬hot A u (nxt A s)

theorem Silent_iff {A : World} {s u : A.N} : Silent A s u ↔
    (Live A s) ∧
    (Live A u) ∧
    (Normalize A u) ∧
    (Tack A s u) ∧
    (¬hot A u (nxt A s)) := by
  constructor
  · intro t;exact ⟨t.src,t.ready,t.norm,t.tack,t.idle⟩
  rintro ⟨v0,v1,v2,v3,v4⟩
  exact ⟨v0,v1,v2,v3,v4⟩

theorem Silent_def {Γ : Context} {s u : Value Γ} (h0 : Term Γ s) (h1 : Term Γ u) :
    Def Γ (fun A ctx => Silent A (s A ctx) (u A ctx)) := by
  simp only [Silent_iff]
  route_form


theorem full_refs (a : Live A s) (l : Literal A x)
    (d : Reach A (append A (raw A s) x)) (u : father A x=tip A s)
    (g : Mentions A s x) (n o r : A.N)
    (next : n=0 ∨ n=A.raw.S (slot A s (tip A s))) (opens : o≠0 → n=0)
    (cold : hot A s (tip A s) → pivot A x=rho A s (tip A s) ∧ n=0) :
    Silent A s (addRow A s x n o 0 r) := by
  have b := added a x n o 0 r
  have t := added_tack a l u n o 0 r
  have v := fun e => b.hot.mp e rfl
  refine ⟨a,added_live a l d u g n o 0 r ?_,b.norm,t,v⟩
  apply t.route a.1
  · rw [b.rows,append_size]
  · rw [Successor,b.slot];exact next
  · rw [b.start,b.slot];exact opens
  · rw [p,b.rows,nxt,append_read,l]
    change hot A s (tip A s) → _ ∧ slot A _ (nxt A s)=0
    rw [b.slot];exact cold
  exact fun h => (v h).elim

theorem copied_silent {o h r' : A.N}
    (left : Silent A s u) (right : Silent A t v)
    (a : Written A s x n o h r u) (b : Written A t y n o h r' v)
    (d : Receipt A s k t) (g : Gate A k u)
    (z : Supply A k u w) (l : LowCopy A k s w t)
    (p : done A k (size A x)=y) : Step A u k w v := by
  have ic : Icon A u v (nxt A s) (nxt A t) :=
    ⟨b.installed,b.slot.trans a.slot.symm,b.start.trans a.start.symm⟩
  exact d.finish right.tack.early l z right.norm
    (d.arrived left.tack right.tack ic left.ready right.ready g
      (by rw [a.rows,b.rows,p]) left.idle right.idle)

theorem Gate.limit (d : Gate A k t) : size A (raw A t)<size A (X A k) :=
  before_control _ _ _ d.verified d.sub

theorem drop_initial (A : World) : ∀ x, initial A (drop A x) x := by
  apply Arith.transfer (P:=fun A => ∀ x, initial A (drop A x) x)
  · route_form
  intro x
  rw [initial,drop_std,size_std,History.diagram_encode,take_std]
  exact congrArg Encodable.encode (List.prefix_iff_eq_take.mp (List.dropLast_prefix _)).symm

theorem Gate.atFirst (d : Gate A k t) {o h} (a : Written A s (append A (raw A s) x) n o h r t)
    (l : Literal A x) : row A (X A k) (nxt A s)=x := by
  have b := (initial_facts _ _ _ (initial_trans _ _ _ _ d.sub (drop_initial A _))).2.2 (nxt A s) ((zero_bound A _).trans_lt (lt_succ.mpr le_rfl))
    (by rw [a.rows,append_size])
  rw [a.rows,nxt,append_read,l] at b
  exact b.symm

#print axioms copied_silent

end
end GapStudy.ThreeSort.Local.Arith.Moves
