import YNext.Role

/-! Only the station owner changes across a vertical arrow, including
in a composition of such arrows. A position gives both slots of one
fee group. Its order is well founded without ordering interlaced
groups that could never occur together on a route. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n m : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}


structure Tag (r : ℕ) where
  owner : Cluster r 4
  band : ℕ
  role : Role r
  real : Bool := true

instance tag_countable : Countable (Tag r) :=
  Function.Injective.countable (f:=fun u : Tag r => (u.owner,u.band,u.role,u.real))
    (by intro x y e;cases x;cases y;obtain ⟨_,⟨_,⟨_,_⟩⟩⟩ := e;congr)

namespace Tag
variable {u v w : Tag r}

def Before (u v : Tag r) := u.owner.Before v.owner ∨
  u.owner=v.owner ∧ (u.band<v.band ∨ u.band=v.band ∧ 0<v.band ∧ (Role.Before u.role v.role ∨
    u.role=v.role ∧ u.real=false ∧ v.real=true))

def fee (u : Tag r) (i : Fin 4) := Role.fee u.band u.role i

def grade (u : Tag r) (i : Fin 4) : Grade r 4 := ⟨u.owner.high,u.fee i⟩

theorem Before.trans (a : u.Before v) (b : v.Before w) : u.Before w := by
  rcases a with a|⟨a,q⟩ <;> rcases b with b|⟨b,l⟩
  · exact .inl (a.trans b)
  · exact .inl (by rw [←b];exact a)
  · exact .inl (by rw [a];exact b)
  refine .inr ⟨a.trans b,?_⟩
  rcases q with q|⟨q,_,j⟩ <;> rcases l with l|⟨l,r,k⟩
  · exact .inl (q.trans l)
  · exact .inl (q.trans_eq l)
  · exact .inl (q.trans_lt l)
  refine .inr ⟨q.trans l,r,?_⟩
  rcases j with j|⟨j,c,d⟩ <;> rcases k with k|⟨k,f,g⟩
  · exact .inl (Role.Before.trans j k)
  · rw [←k];exact .inl j
  · rw [j];exact .inl k
  rw [d] at f;contradiction

theorem ordered (q : u.Before v) (e : u.real=true ∨ v.real=false) (i j : Fin 4) :
    (u.grade i).earlier (v.grade j) := by
  rcases q with a|⟨a,b⟩
  · exact .inl a.high
  refine .inr ⟨congrArg Cluster.high a,?_⟩
  rcases b with b|⟨b,_,d⟩
  · exact Role.later_band b _ _ _ _
  change (u.fee i).Before (v.fee j)
  rw [fee,fee,b]
  rcases d with d|⟨d,x,y⟩
  · exact Role.same_band d _ _ _
  rw [x,y] at e;simp at e

def number (u : Tag r) : Ordinal.{0} :=
  2*(u.grade 0).height+(if u.real then 1 else 0)

theorem increase (q : u.Before v) : u.number<v.number := by
  have a : (u.grade 0).earlier (v.grade 0) ∨
      (u.grade 0)=(v.grade 0) ∧ u.real=false ∧ v.real=true := by
    rcases q with b|⟨b,e⟩
    · exact .inl (.inl b.high)
    rcases e with e|⟨e,_,g⟩
    · exact .inl (.inr ⟨congrArg Cluster.high b,Role.later_band e _ _ _ _⟩)
    rcases g with g|⟨g,x,y⟩
    · exact .inl (.inr ⟨congrArg Cluster.high b,by
        change (u.fee 0).Before (v.fee 0)
        rw [fee,fee,e];exact Role.same_band g _ _ _⟩)
    exact .inr ⟨by rw [grade,grade,fee,fee,b,e,g],x,y⟩
  unfold number
  rcases a with h|⟨h,x,y⟩
  · exact segment_step (Grade.ordered h) (by split <;> norm_num)
  rw [h,x,y];simp

theorem wf (r : ℕ) : WellFounded (@Before r) :=
  (InvImage.wf number wellFounded_lt).mono (fun _ _ q => increase q)

theorem neq (q : u.Before v) : u≠v := by rintro rfl;exact (increase q).ne rfl

theorem at_home (q : u.Before v) (e : u.owner=v.owner) :
    u.band<v.band ∨ u.band=v.band ∧ 0<v.band ∧ (Role.Before u.role v.role ∨
    u.role=v.role ∧ u.real=false ∧ v.real=true) := by
  rcases q with l|⟨_,h⟩
  · rw [e] at l;exact (v.owner.span.not_ge (LT.lt.le l)).elim
  exact h

theorem paid_band (q : u.Before v) (e : u.owner=v.owner) : 0<v.band :=
  (at_home q e).elim (fun h => Nat.zero_lt_of_lt h) (fun h => h.2.1)

theorem owner_le (q : u.Before v) : u.owner.Before v.owner ∨ u.owner=v.owner :=
  q.imp_right And.left

def send (C D : Cluster r 4) (u : Tag r) : Tag r :=
  if u.owner=C then {u with owner:=D} else u

theorem keep (h : u.owner.Before C) : send C D u=u :=
  if_neg (by intro e;rw [e] at h;exact C.span.not_ge (LT.lt.le h))

theorem swap (h : u.owner=C) : send C D u={u with owner:=D} := if_pos h

theorem same_fee (C D : Cluster r 4) (u : Tag r) (i : Fin 4) :
    (send C D u).fee i=u.fee i := by rw [send];split <;> rfl

theorem leave (p : C.Before D) : u=send C D u ∨ u.Before (send C D u) := by
  rw [send];split
  · rename_i h;exact .inr (.inl (by rw [h];exact p))
  exact .inl rfl

theorem compose (p : C.Before D) (a : u.owner.Before C ∨ u.owner=C) :
    send D E (send C D u)=send C E u := by
  rcases a with t|t
  · rw [keep t,keep (t.trans p),keep t]
  rw [swap t,swap t,send,if_pos rfl]

theorem rising (p : C.Before D) (a : v.owner.Before C ∨ v.owner=C) (l : u.Before v) :
    (send C D u).Before (send C D v) := by
  rcases a with t|t
  · have b : u.owner.Before C := (owner_le l).elim (fun h => h.trans t) (fun h => by rw [h];exact t)
    rw [keep t,keep b];exact l
  rcases owner_le l with h|h
  · rw [t] at h
    rw [keep h,swap t];exact .inl (h.trans p)
  rw [swap (h.trans t),swap t]
  have t := at_home l h;exact .inr ⟨rfl,t⟩

end Tag
#print axioms Tag.wf
#print axioms Tag.rising
end
end YNext.Rates
