import IBLPShift.StripeMove

/-! Lengthening one stripe leaves all later lengths unchanged.
The extra ticks past the last delimiter are spent one at a time. -/
namespace IBLP.Shift
open WF030
variable {X Y Z : Diagram} {C : Line} {i j k m n a b c x y z p v u t : Nat} {L : List Nat}

def port (X : Diagram) (a : Nat) := X++[two a (X.length+1)]

theorem prefix_at (lo : 0<v) (hi : v≤X.length) :
    X.take (v-1)++[line X v] <+: X := by
  rw [line,List.getElem?_eq_getElem (by omega),Option.getD_some,List.take_append_getElem]
  exact List.take_prefix _ _

theorem trim_tick (d : Path IBLP.D X) (base : InkBase X) (w : Tick X y z) :
    Path X (port (X.take (z-1)) y) := by
  have l := w.lt
  have u := w.high
  have h := w.bound
  have q := Path.ofPrefix (prefix_at (by omega : 0<z) h)
  have s : OK (X.take (z-1)) (line X z) := d.trans q
  have r := base.initial (List.take_prefix (z-1) X) (by rw [List.length_take];omega)
  have e : Cell (line X z) 0 1 y := by rw [w.row];exact ⟨0,Nat.lt_succ_self 1,rfl,rfl,rfl⟩
  have m := r.one.sweep s (by rw [w.row];rfl) (Nat.zero_le _) (by
    rw [s.active_point e,w.father])
  rw [w.father] at m
  exact q.trans m

theorem keep_le (q : X.take x <+: Y) (l : y≤x) : X.take y <+: Y :=
  (List.take_prefix_take_left l).trans q

theorem keep_app (q : X.take x <+: Y) (u : Y.take x <+: Z) :
    X.take x <+: Z :=
  (List.prefix_take_iff.mpr ⟨q,by rw [List.length_take];omega⟩).trans u

structure Tape (X : Diagram) (x : Nat) (L : List Nat) (n y z : Nat) : Prop where
  valid : Path IBLP.D (port X z)
  base : InkBase X
  high : 2<x
  data : Stripes X x L y
  rest : Stroke X y n z
  endAt : z≤X.length

namespace Tape
variable (d : Tape X x L n y z)
include d

theorem step_to (g : Back X v z) : Path (port X z) (port X v) := g d.valid

omit d

theorem trim (d : Tape X x L (n+1) y z) :
    ∃ u, Tape X x L n y u ∧ Path (port X z) (port X u) := by
  obtain ⟨u,l,w⟩ := d.rest.last
  have g := d.step_to (w.back d.base)
  exact ⟨u,⟨d.valid.trans g,d.base,d.high,d.data,l,
    Nat.le_trans (Nat.le_of_lt w.lt) w.bound⟩,g⟩

theorem widen (d : Tape X v L (n+1) y z)
    (e : Tick X a b) (r : Divider X b v) (m : Nat) :
    ∃ Y t u, Tape Y a (m::L) n t u ∧ X.take a <+: Y ∧ Path (port X z) (port Y u) := by
  have hi := e.high
  have ab := e.lt
  have bv := r.lt
  have vy := d.data.le
  have yz := d.rest.lt
  have endZ := d.endAt
  cases m with
  | zero =>
    obtain ⟨u,h,p⟩ := d.trim
    exact ⟨X,y,u,⟨h.valid,h.base,hi,.cons (.cons e (.nil _)) r h.data,h.rest,h.endAt⟩,
      List.take_prefix _ _,p⟩
  | succ m =>
    have q := d.step_to ((d.data.back d.base).trans (d.rest.back d.base))
    have w := r.row
    rw [e.father] at w
    let R := X++[three a b (X.length+1)]
    have r0 : Path (port X v) R :=
      triple_back (d.valid.trans q) (Path.here _) (v:=v) (by omega) w
    have s : Path (port X z) R := q.trans r0
    have pref : X <+: R := List.prefix_append _ _
    have len : R.length=X.length+1 := List.length_append
    have run : ThreeRun R a b :=
      ⟨d.valid.trans s,by unfold R;rw [lastLine,List.length_append,List.length_singleton],
        (e.lift pref).toQedge⟩
    let k := Block.mk R m
    have h : AtBlock k := run.atBlock m
    have kl : k.X.length=X.length+1 := len
    have p : k.P=b := run.pivot
    have sm : k.A=a := by change (active R).minPt=a;rw [run.row];rfl
    have base := d.base.lift pref
    have low : X <+: AtBlock.out k := by
      have g := h.retained
      change R.dropLast <+: _ at g
      rwa [show R.dropLast=X from List.dropLast_concat] at g
    have d0 := d.base.lift low
    have g : Stroke (AtBlock.out k) a (m+2) (k.φ b) :=
      run.lengthen (e.lift pref) base m
    have t := h.divider (r.lift (by omega) pref) (by omega) (by omega) (.inl p)
    have main := h.stripes (d.data.lift pref) base (by omega) (by omega) (by omega)
    have all : Stripes (AtBlock.out k) a ((m+1)::L) (k.φ y) := .cons g t main
    have extra := h.stroke (d.rest.lift pref) base (by omega) (by omega) (by omega)
    obtain ⟨u,rest,j⟩ := extra.last
    have qu := rest.le
    have xa := all.le
    have uq := j.lt
    have zh := j.bound
    have go := trim_tick h.out_std d0 j
    let Y := (AtBlock.out k).take (k.φ z-1)
    have le : u≤Y.length := by unfold Y;rw [List.length_take];omega
    have yy : Y <+: AtBlock.out k := List.take_prefix _ _
    have ready : Tape Y a ((m+1)::L) n (k.φ y) u := ⟨h.out_std.trans go,
      d0.initial yy (by omega),hi,all.initial yy (by omega),rest.initial yy le,le⟩
    refine ⟨Y,_,_,ready,?_,s.trans (h.reaches.trans go)⟩
    exact List.prefix_take_iff.mpr ⟨(List.take_prefix _ X).trans low,by rw [List.length_take];omega⟩

end Tape
end IBLP.Shift
