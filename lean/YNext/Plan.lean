import YNext.Sheet

/-! A two-layer step, parametrised by the genuine mountains, their
copy coordinates, and the chosen direct parent. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {a b c d e i j l m n q t u v x y z : ℕ}


structure Plan where
  L : RowMountain
  U : RowMountain
  Q : CopyCoordinates.Context
  upper : Bool
  slot : ℕ
  cap : ℕ
  lowPay : upper=false → (L.row slot).parent Q.x = some Q.y
  topPay : upper=true → (U.row slot).parent Q.x = some Q.y
  room : upper=true → slot< cap
  nested : ∀ {i j t}, (U.row t).parent j=some i →
    L.rootAt (L.height i) j=i ∧ L.height i<L.height j

namespace Plan
variable (p : Plan)
abbrev src := p.Q.y
abbrev last := p.Q.x
abbrev floor := p.L.height p.src
abbrev top := p.L.height p.last
abbrev new (b : ℕ) := p.Q.parentCopy b
abbrev edge (b : ℕ) := p.Q.width b
def old : Profile where
  height := p.L.height
  low t := (p.L.row t).parent
  high t := (p.U.row t).parent

def cone (j : ℕ) := p.upper=true ∧ p.L.rootAt p.floor j=p.src
instance (j : ℕ) : Decidable (p.cone j) := by unfold cone;infer_instance

def inc (b j : ℕ) :=
  if p.cone j then b*(p.top-p.floor) else 0

def point (h : ℕ) : ℕ := if p.upper then H (h+1)+p.slot else A p.slot
def span (R : Profile) (n j : ℕ) :=
  if j=n then p.point (R.height j)-1 else R.endAt p.cap j
def through := if p.upper then skip (p.floor+1) (p.top+1) else id

abbrev seam := B (p.floor+1)
def stretch (b j : ℕ) := liftAt p.seam (2*p.inc b j)

/-- At and above the floor, new reference positions read the old
floor parent. Higher positions read their shifted old row. -/
def back (b j t : ℕ) := if t<p.floor then t else max p.floor (t-p.inc b j)

theorem sl : p.src < p.last := p.Q.root_lt_last
theorem initial (j : ℕ) : p.new 0 j=j := p.Q.parentCopy_zero _
theorem stable (l : j<p.src) (b : ℕ) : p.new b j=j := p.Q.parentCopy_good _ l
theorem forward (l : p.src≤j) (b : ℕ) : p.new b j=j+b*p.Q.length := p.Q.parentCopy_bad _ l
theorem edge_0 : p.edge 0=p.last := by simp [edge,CopyCoordinates.Context.width,last]
theorem overlap (b : ℕ) : p.new (b+1) p.src=p.edge b := by
  rw [p.forward le_rfl,Nat.succ_mul,edge,CopyCoordinates.Context.width,src]
  have := p.Q.root_add_length
  omega
theorem last_at (b : ℕ) : p.new b p.last=p.edge b := p.forward p.sl.le _
theorem progress (b : ℕ) : p.edge b<p.edge (b+1) := by
  unfold edge CopyCoordinates.Context.width;rw [Nat.succ_mul]
  have := p.Q.length_pos;omega
theorem edge_gt (b : ℕ) : p.src<p.edge b := p.sl.trans_le (Nat.le_add_right _ _)
theorem new_lt (l : i<j) (b : ℕ) : p.new b i < p.new b j := by
  unfold new CopyCoordinates.Context.parentCopy
  split_ifs <;> omega
theorem eq_of_new (e : p.new b i=p.new b j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((p.new_lt h b).ne e).elim
  · exact h
  exact ((p.new_lt h b).ne e.symm).elim

theorem cover (a : p.edge b≤y) (l : y≤p.edge (b+1)) :
    ∃ j, p.src≤j ∧ j≤p.last ∧ y=p.new (b+1) j := by
  rw [←p.overlap,p.forward le_rfl] at a
  rw [←p.last_at,p.forward p.sl.le] at l
  refine ⟨y-(b+1)*p.Q.length,by omega,by omega,?_⟩
  rw [p.forward (by omega),Nat.sub_add_cancel (by omega)]

theorem point_pos (h : ℕ) : 0<p.point h := by
  unfold point H A B;split <;> omega
theorem small_pay (e : p.upper=false) : p.slot≤p.floor ∧ p.slot<p.top :=
  ⟨p.L.parent_endpoint (p.lowPay e),p.L.parent_source (p.lowPay e)⟩
theorem big_pay (e : p.upper=true) :
    p.L.rootAt p.floor p.last=p.src ∧ p.floor<p.top :=
  p.nested (p.topPay e)
theorem hit (e : p.upper=true) : p.cone p.last := ⟨e,(p.big_pay e).1⟩
theorem origin (e : p.upper=true) : p.cone p.src := ⟨e,p.L.top_root p.src⟩
theorem cone_le (h : p.cone j) : p.src≤j := h.2 ▸ p.L.rootAt_le p.floor j
theorem cone_lt (h : p.cone j) (l : p.src<j) : p.floor<p.L.height j := by
  have a := (p.L.rootAt_eq_iff_path (r:=p.floor) rfl).mp h.2
  rcases a with g|g
  · exact (ancestor_bounds p.L g).2
  exact (l.ne g).elim

theorem cone_height (h : p.cone j) : p.floor≤p.L.height j := by
  rcases (p.cone_le h).eq_or_lt with e|e
  · rw [←e]
  exact (p.cone_lt h e).le

@[simp] theorem inc_zero (j : ℕ) : p.inc 0 j=0 := by simp [inc]
theorem inc_early (l : j<p.src) (b : ℕ) : p.inc b j=0 :=
  if_neg (fun h => l.not_ge (p.cone_le h))
theorem inc_off (e : p.upper=false) (b j : ℕ) : p.inc b j=0 :=
  if_neg (fun h => by have := h.1;cases e.symm.trans this)
theorem inc_pos (h : 0<p.inc b j) : p.cone j :=
  of_not_not (fun l => by rw [inc,if_neg l] at h;omega)

theorem inc_step (e : p.upper=true) (b : ℕ) :
    p.floor + p.inc (b+1) p.src = p.top + p.inc b p.last := by
  rw [inc,inc,if_pos (p.origin e),if_pos (p.hit e),Nat.succ_mul]
  have := (p.big_pay e).2
  omega

theorem span_left (l : j<n) : p.span R n j=R.endAt p.cap j := if_neg l.ne
theorem span_last (R : Profile) (n : ℕ) : p.span R n n=p.point (R.height n)-1 := if_pos rfl

theorem slot_left : p.point p.floor+1≤p.old.endAt p.cap p.src := by
  change p.point p.floor+1≤H (p.floor+1)+p.cap
  cases e : p.upper with
  | false =>
    rw [point,if_neg (by rw [e];decide)]
    have := (p.small_pay e).1
    unfold H A B;omega
  | true =>
    rw [point,if_pos e]
    have := p.room e;omega

theorem slot_right : p.point p.top+1≤p.old.endAt p.cap p.last := by
  change p.point p.top+1≤H (p.top+1)+p.cap
  cases e : p.upper with
  | false =>
    rw [point,if_neg (by rw [e];decide)]
    have := (p.small_pay e).2
    unfold H A B;omega
  | true =>
    rw [point,if_pos e]
    have := p.room e;omega

theorem through_lt (l : i<p.point p.floor) :
    p.through i<p.point p.top := by
  cases e : p.upper with
  | false => simp only [through,point,e,Bool.false_eq_true,if_false,id_eq] at l ⊢;exact l
  | true =>
    have g := (p.big_pay e).2
    rw [through,if_pos e,point,if_pos e,skip]
    rw [point,if_pos e] at l
    unfold H liftAt B at *
    split <;> omega

end Plan
end YNext.Band
