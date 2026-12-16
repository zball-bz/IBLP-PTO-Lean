import YNext.Ticket

/-! Given an original previous block whose upper ticket is paid by a
vertical map, produce an original Supply with its exact cut ticket.
There is no hypothesis here that any of the boards wins a game. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}
open IBLP IBLP.WF030.Board IBLP.WF030.Block
variable {s t : Board} {k₀ : Block} {g h : Graph}

variable {L K V : ℕ→Tag r}

variable {a b : Tag r} {line : Line}

def domain (t : Board) (K : ℕ→Tag r) (a : Tag r) := keepPins (support t K ∪ cells a)

theorem contained (t : Board) (K : ℕ→Tag r) (a : Tag r) : In a (domain t K a) :=
  fun _ u => Finset.mem_union_left _ (Finset.mem_union_right _ u)

theorem carried (a : Tag r) (K : ℕ→Tag r) (u : t.on i) : In (K i) (domain t K a) :=
  fun _ x => Finset.mem_union_left _ (Finset.mem_union_left _ (uses K u x))

theorem room_sent (g : C.Before D) (e : a.owner=C) (u : Room a) : Room (Tag.send C D a) := by
  rw [Tag.swap e];refine ⟨Name.above (e.symm ▸ g.low.le) u.1,?_⟩
  intro k v
  have l := u.2 k v
  rw [e] at l
  exact l.trans g.low

theorem paid_domain (w : Visible t K) (u : Room a) (e : a.owner=D)
    (h : InsideB (limit a j) t) : Cluster.Full (domain t K a) D := by
  have v : (K t.tip).owner.Before D ∨ (K t.tip).owner=D := by
    have b := h.lt t.tip
    change prior (t.pos t.tip,t.slot t.tip) _ at b
    rw [w.at_pos _ w.live.top] at b
    rw [←e]
    rcases b with b|⟨b,l⟩
    · exact Tag.owner_le (Tag.prior_iff.mp b)
    exact .inr (congrArg _ (Tag.unique b))
  apply add_pins _ (e ▸ u.1)
  intro x m
  rcases Finset.mem_union.mp m with g|g
  · exact w.heads v _ g
  exact packed u (.inr e) _ g

theorem remap (u : Room a) (h : a.owner=C) (w : Shift S D C p f)
    (g : In (Tag.send C D a) S) : Same S f (Tag.send C D a) a := by
  obtain ⟨b,c⟩ := (chart w).relocate g
  rwa [Tag.shift_back u (.inr h) w c] at c

theorem reflect (z : k₀.Gate s) (u : Visible s L) (v : Visible t K)
    (x : (L k₀.P).owner=C) (cost : Lease p C D)
    (a : PaidImageSide (grant C D) k₀ s t)
    (g : InsideB ((grant C D).back (s.pos k₀.P),s.slot k₀.P) t) :
    let R := domain t K (Tag.send C D (L k₀.P))
    ∃ f V, Shift R D C p f ∧ Rename t K V R f ∧ Visible (repaint t V) V ∧
      InsideB (s.rank k₀.P) (repaint t V) ∧
      ∃ y, Prune (repaint t V) y ∧ InsideB (s.rank k₀.P) y ∧
        (∀ i, y.on i → Icon (repaint t V) y i i) ∧ k₀.Supply s y := by
  let B := Tag.send C D (L k₀.P)
  let R := domain t K B
  have room := u.room _ z.cut
  have gp : InsideB (limit B (s.slot k₀.P)) t := by
    change InsideB (Tag.rise C D (s.pos k₀.P),s.slot k₀.P) t at g
    rw [u.at_pos _ z.cut,Tag.apply_rise] at g
    exact g
  have full : Cluster.Full R D :=
    paid_domain v (room_sent cost.pos x room) (Tag.owner_send x D) gp
  obtain ⟨f,w⟩ := cost.shift full
  obtain ⟨V,m⟩ := Written.mapping (s:=t) (L:=K) (chart w) (fun _ o => carried B _ o)
  have r := v.recolor (chart w) m
  have b : InsideB (s.rank k₀.P) (repaint t V) := by
    change InsideB (s.pos k₀.P,s.slot k₀.P) _
    rw [u.at_pos _ z.cut]
    exact v.budget (chart w) m (remap room x w (contained _ _ _)) gp
  have l : Front C D k₀ s t := ⟨a.point,a.leg,fun _ o q j => ⟨_,a.relay _ o q j⟩⟩
  have y := l.lowSide u v.toWritten w m z x
  have o := u.live.parent z.cut z.cutGt
  refine ⟨f,V,w,m,r,b,y.paidSupply z u.live.toRoute r.live a.raw ?_ ?_⟩
  · exact fun q => (Paint.form _ _).keepClosed (a.closed q)
  exact fun q => b.graph (y.relay _ o.left o.lt q).active

theorem work (u : Visible s L) (v : Visible t K)
    (x : (L line.pivot).owner=C) (cost : Lease p C D)
    (a : PaidWork (grant C D) ((grant C D).back (s.pos line.pivot)) s line)
    (g : InsideB ((grant C D).back (s.pos line.pivot),s.slot line.pivot) t)
    (b : Previous s line n t) (z : (block s line n).Gate s) :
    ∃ (V : ℕ→Tag r) (y : Board), Visible (repaint t V) V ∧ Prune (repaint t V) y ∧ (block s line n).Supply s y := by
  have c := (a.usable u.live.toRoute).side u.live.toRoute v.live.toRoute b z
  obtain ⟨_,V,_,_,j,_,y,w,_,_,m⟩ :=
    reflect z u v (by rw [block_P];exact x) cost c (by rw [block_P];exact g)
  exact ⟨V,y,j,w,m⟩

#print axioms reflect
#print axioms work
end
end YNext.Rates
