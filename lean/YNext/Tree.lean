import YNext.Motion

/-! The untrimmed copy is a planar tree. Above the seam it reflects
ancestry. Below the seam there are two cases, according as the last
row has a positive number of interfaces or is a two-point row. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

namespace Cut
local notation "C" => active X
local notation "P" => Line.pivot (active X)
local notation "L" => Line.minPt (active X)
local notation "N" => X.length
local notation "K" => dim (active X)
local notation "W" => IBLP.copy X
local notation "σ" => shiftPt X
variable (a : Cut X)
include a

theorem upwards (h : Under X x y) (l : P ≤ x) : Under W (σ x) (σ y) :=
  h.acts fun _ _ e _ q => Under.one (a.shift_edge q ((l.trans e).trans q.lt.le))

theorem tail_under (l : P ≤ i) (h : i ≤ N) : Under W N (σ i) := by
  simpa only [a.topAt] using a.upwards (a.allUnder l h) le_rfl

theorem seam_at (h : Under W x (σ i)) (l : P ≤ i) (b : i ≤ N)
    (e : x ≤ N) : Under W x N := h.left (a.tail_under l b) e

theorem back_inside (h : Under W (σ x) (σ y)) (l : P ≤ x) (u : P ≤ y) (b : y ≤ N) :
    Under X x y := by
  have le : x ≤ y := by
    have q := h.le
    rw [a.strip l,a.strip u] at q
    omega
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rcases le.eq_or_lt with rfl|lt
    · exact .refl
    have f := a.row (a.live u b)
    let j := (line X y).father
    have e : Qedge X j y := ⟨f.sh.left,b,rfl⟩
    have p := (a.allUnder u b).pop e (l.trans_lt lt)
    have q := a.shift_edge e u
    have v : σ x<σ y := by rw [a.strip l,a.strip u];omega
    have d := h.pop q v
    have t := d.le
    rw [a.strip l,a.strip p.le] at t
    exact .step (ih _ e.lt d p.le (e.lt.le.trans b) (by omega)) e

theorem bounds (h : Under W x (σ y)) (u : P ≤ y) (b : y ≤ N)
    (e : x<N) : Under X x N := by
  have g := a.seam_at h u b e.le
  rcases Nat.eq_zero_or_pos K with z|p
  · exact ((a.boundary_zero e z).mp g).2.trans a.top.root
  exact (a.boundary e p).mp g

theorem old_below (h : Under W x (σ y)) (u : P ≤ y) (b : y ≤ N)
    (e : x<P) : Under X x P :=
  (a.bounds h u b (e.trans a.room)).left a.top.root e.le

theorem fixed_under (h : Under X x y) (u : P ≤ y) (b : y ≤ N) (e : x<P) :
    Under W x (σ y) := by
  have l := h.left (a.allUnder u b) e.le
  apply Under.trans _ (a.tail_under u b)
  rcases Nat.eq_zero_or_pos K with z|p
  · exact (a.boundary_zero (e.trans a.room) z).mpr ⟨e,l⟩
  exact (a.boundary (e.trans a.room) p).mpr (l.trans a.top.root)

theorem send_under (h : Under X x y) (u : P ≤ y) (b : y ≤ N) :
    Under W (σ x) (σ y) := by
  by_cases m : P ≤ x
  · exact a.upwards h m
  have l := Nat.lt_of_not_ge m
  rcases a.cases_low (a.send_dom h u b) l with d|⟨i,w,rfl⟩
  · rw [a.past d]
    exact a.fixed_under h u b l
  rw [a.maps w.le]
  exact ((a.boundary (a.top.tail w) (Nat.zero_lt_of_lt w)).mpr
    (a.top.reach w.le)).trans (a.tail_under u b)

theorem below_tree (h : Under W i N) (ij : i ≤ j) (jn : j ≤ N) : Under W i j := by
  rcases jn.eq_or_lt with rfl|lt
  · exact h
  have l := ij.trans_lt lt
  rcases Nat.eq_zero_or_pos K with z|p
  · obtain ⟨v,w⟩ := (a.boundary_zero l z).mp h
    have eq := (a.top.flat z).2
    have d : Qedge X P N := ⟨a.room,le_rfl,by rw [activeLine,eq]⟩
    exact a.kept_path (a.tree (w.step d) ij jn) lt
  exact a.kept_path (a.tree ((a.boundary l p).mp h) ij jn) lt

theorem inside_tree (p : P ≤ x) (b : x ≤ N) (h : Under W i (σ x)) (l : i ≤ j)
    (u : j ≤ σ x) : Under W i j := by
  have h' := a.tail_under p b
  by_cases f : j<N
  · exact a.below_tree (h.left h' (l.trans f.le)) l f.le
  let y := j-(N-P)
  have np := a.room
  rw [a.strip p] at u
  have ly : P ≤ y := by unfold y;omega
  have byx : y ≤ x := by unfold y;omega
  have ej : σ y=j := by rw [a.strip ly];unfold y;omega
  rw [←ej]
  by_cases g : i<N
  · exact (h.left h' g.le).trans (a.tail_under ly (byx.trans b))
  let z := i-(N-P)
  have lz : P ≤ z := by unfold z;omega
  have uz : z ≤ y := by unfold z y;omega
  have ei : σ z=i := by rw [a.strip lz];unfold z;omega
  rw [←ei] at h ⊢
  exact a.upwards (a.tree (a.back_inside h lz p b) uz byx) lz

theorem ordered : Planar W := by
  intro i j k h l u
  by_cases q : k<N
  · exact a.kept_path (a.tree (a.early_path h q) l u) (u.trans_lt q)
  rcases h.le.eq_or_lt with e|e
  · rw [show j=i by omega];exact .refl
  obtain ⟨_,_,s⟩ := h.last e
  have b := a.room
  obtain ⟨x,d,f,rfl⟩ := (a.old_or_new (show Site W k from
    ⟨by omega,s.bound⟩)).resolve_left (fun t => q t.2)
  exact a.inside_tree d f h l u

theorem carries_edge (l : P ≤ i) (b : i ≤ N) (g : Qedge X x y)
    (m : Used (line X i) y) : Qedge W (σ x) (σ y) := by
  have h := (a.row (a.live l b)).member m
  rcases Nat.eq_zero_or_pos K with z|p
  · by_cases v : P ≤ y
    · exact a.shift_edge g v
    exact a.lift_edge g (a.dom l b h) (by rw [(a.top.flat z).1];omega)
  exact a.lift_edge g (a.dom l b h) (fun e => a.block p l b (e ▸ m))

theorem straight (l : P ≤ i) (b : i ≤ N) :
    Straight W (line W (σ i)) (σ i) := by
  have h := a.row (a.live l b)
  have t := a.face l b
  have r := a.shifted l b
  refine ⟨a.next.rows _ r.1 r.2,by rw [Kind,t.count,t.per];exact h.kind,?_,?_,?_⟩
  · rw [t.count]
    constructor
    intro j u
    rw [t.val (by have:=h.sh.within;omega),t.val (by have:=h.sh.within;omega)]
    exact a.carries_edge l b (h.front.edge _ u) (.inl ⟨_,by omega,u,rfl⟩)
  · rw [dim_map t]
    constructor
    intro j u
    rw [dst_map t h.sh u.le,dst_map t h.sh u]
    exact a.carries_edge l b (h.back.edge _ u) (.inr ⟨_,by omega,u,rfl⟩)
  intro x m
  rw [t.pts] at m
  obtain ⟨y,g,rfl⟩ := List.mem_map.mp m
  exact a.send_under (h.filled _ g) l b

theorem kept_row (s : Site X i) (h : i<N) :
    Straight W (line W i) i := by
  rw [a.kept s.1 h]
  have v := a.row s
  have u : X.dropLast <+: W := List.prefix_append _ _
  have l : i ≤ X.dropLast.length := by rw [List.length_dropLast];omega
  have r := v.trim (List.dropLast_prefix X) l
  exact ⟨r.sh,r.kind,r.front.extend u,r.back.extend u,fun _ m => (r.filled _ m).extend u⟩

#print axioms ordered
#print axioms straight
end Cut
end YNext
