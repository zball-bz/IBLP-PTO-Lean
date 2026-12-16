import YNext.Release

/-! Every earlier recorded expense still has both its incoming
edge and the internal reserve needed to perform another transfer.
The finite support includes the four fixed names. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n : ℕ}
variable {x y z : Name r 4} {C D E M N U : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}
open IBLP IBLP.WF030.Board IBLP.WF030.Block
variable {s t : Board} {k₀ : Block} {g h : Graph}

variable {L K V : ℕ→Tag r}


def Pins (S : Finset (Name r 4)) := ∀ x : Name r 4, x.anchor → x∈S

def keepPins (S : Finset (Name r 4)) := S ∪ Finset.univ.image (Name.pin r (H:=4))

theorem pins (S : Finset (Name r 4)) : Pins (keepPins S) := by
  intro x a
  rw [Name.is_pin x a]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem add_pins (v : Cluster.Full S D) (t : D.low.free) : Cluster.Full (keepPins S) D := by
  intro x u
  rcases Finset.mem_union.mp u with g|g
  · exact v x g
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp g
  exact .inl (Name.focus t i)

theorem moved_cheap (a : Chart S f) (u : p.root∈S) (v : q.root∈S) (l : cheap p q) :
    cheap (p.map f) (q.map f) := by
  rcases l with l|rfl
  · exact .inl (l.imp_right (fun b => ⟨b.1,a.strict _ u _ v b.2⟩))
  exact .inr rfl

section Moving
variable (w : Shift S D E p f) (v : Pins S)
include w v

theorem restore_bank (m : Moved S f C M) (u : C.Before D)
    (z : q.root∈S) (a : Backed C q) : Backed M (q.map f) := by
  obtain ⟨t,i,j,h⟩ := a
  have b : t.root∈S := j.elim (fun x => by rw [x];exact m.mem 0) (v _)
  have k := w.internal t C.low C.high b (m.mem 0) (m.mem 3) u h
  rw [m.low,m.high] at k
  refine ⟨_,moved_cheap (chart w) z b i,?_,k⟩
  rcases j with j|j
  · left;rw [Fee.map,j,m.low]
  right;rw [Fee.map,w.pins _ j];exact j

theorem internal_lease (a : Lease q C N) (m : Moved S f C M) (b : Moved S f N U)
    (g : N.Before D) (z : q.root∈S) : Lease (q.map f) M U := by
  have h := w.internal q C.high N.high z (m.mem 3) (b.mem 3) g a.edge
  rw [m.high,b.high] at h
  exact ⟨w.ordering m b a.pos,h,restore_bank w v m (a.pos.trans g) z a.hold⟩

theorem last_lease (a : Lease q C D) (m : Moved S f C M)
    (z : q.root∈S) (l : q.Before p) : Lease (q.map f) M E := by
  have h := w.terminal q C.high z (m.mem 3) a.pos l a.edge
  rw [m.high] at h
  exact ⟨w.earlier m a.pos,h,restore_bank w v m a.pos z a.hold⟩

theorem inner_credit (a : Credit C k A) (m : Moved S f C M) (b : SameRole S f A B)
    (g : C.Before D) : Credit M k B := by
  cases b with
  | same =>
    have u := w.internal (Role.fee k none 2) C.low C.high
      (v (Name.pin r (2:Fin 4)) (2:Fin 4).isLt) (m.mem 0) (m.mem 3) g a
    have z := (SameRole.same (f:=f) (S:=S)).fee (k:=k) (chart w) 2
    rw [m.low,m.high,z] at u
    exact u
  | step t =>
    have u := internal_lease w v (q:=Role.fee k _ 1) a t.body m g (t.body.mem 0)
    rw [(SameRole.step t).fee (chart w) 1] at u
    exact u

theorem target_credit (a : Credit D k A) (b : SameRole S f A B)
    (l : (Role.fee k A 2).Before p) (e : Backed E p) : Credit E k B := by
  cases b with
  | same =>
    exact (e.carry (.inl l)).bank (Name.focus e.free _).le
  | step t =>
    have h := (Role.within k _ (by decide : (1:Fin 4)<2)).trans l
    have u := last_lease w v (q:=Role.fee k _ 1) a t.body (t.body.mem 0) h
    rw [(SameRole.step t).fee (chart w) 1] at u
    exact u
end Moving

#print axioms inner_credit
#print axioms target_credit
end
end YNext.Rates
