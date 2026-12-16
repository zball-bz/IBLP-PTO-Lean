import YNext.Scaffold

/-! Each next trigger survives the previous widenings. The move
sequence seeking its triple uses only op 1 and preserves the preceding
physical rows. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g F G M N S T C D₀ D₁ : Sizes}
variable {i j m n q t u v x y z b : ℕ}

variable {d h a : ℕ}
namespace Init


structure Armed (X : Diagram) (f g : Sizes) (d a n : ℕ) : Prop extends
    Scaffold X f g d a n where
  far : Track X f (n+1)
  limit : f (n+1)<g 0
  live : a<d
  run : ThreeRun X (g (4*a+2)) (g (4*a+3))
  tail : g (spread a n)<X.length

namespace Ready
variable (w : Ready X f g d h a) (l : a<d)
local notation "N" => reserve d h a
local notation "M" => reserve d h (a+1)
local notation "T" => spread a (2*a+4)
include w l

theorem read : ∃ Y r, X=Y++[r] ∧
    Seek Y r (three (g (4*a+2)) (g (4*a+3)) (Y.length+1)) := by
  have s := w.toScaffold
  have n := s.large
  have u := s.row (2*a+4) (by omega) (by omega) (by intro i h;omega)
  have z := s.route.strict ((spread a).lt (by omega : 2*a+4<N)) le_rfl
  have pos := s.frame.pos (by omega : 0<2*a+4) (by omega)
  have before : f (2*a+4)<g T := by
    exact (s.old (by omega)).trans_le (s.route.le (Nat.zero_le _) ((spread a).mon (by omega)))
  have ne : X≠[] := List.ne_nil_of_length_pos (by rw [←w.stop];omega)
  obtain ⟨Y,r,e⟩ : ∃ Y r, X=Y++[r] :=
    ⟨X.dropLast,X.getLast ne,(List.dropLast_append_getLast ne).symm⟩
  refine ⟨Y,r,e,?_⟩
  have p : OK Y r := by unfold OK;rw [←e];exact w.valid
  have sub : Y <+: X := by rw [e];exact List.prefix_append _ _
  have len : X.length=Y.length+1 := by rw [e,List.length_append,List.length_singleton]
  have k := w.stop
  have y : T<spread a N := (spread a).lt (by omega)
  have reach : Under Y (g T) r.father := by
    have f0 : Qedge X r.father X.length := by
      rw [e,List.length_append,List.length_singleton]
      exact ⟨p.form.left,by simp,by rw [last_new _ _ rfl]⟩
    have h := s.route.between y.le le_rfl
    rw [k] at h z
    exact (h.pop f0 z).trim sub (Nat.le_of_lt_succ p.form.left)
  have low := s.trigs a l
  rw [lineInitial sub (by omega : f (2*a+4)≤Y.length) pos] at low
  have saved : line X (g T)=line Y (g T) := lineInitial sub (by omega) (by omega)
  apply Seek.blue p reach before low
  · have c := u.cell (2*a+2) (by omega)
    rw [Function.comp_apply,saved,Function.comp_apply,blue_spread] at c
    exact c
  · have c := u.cell (2*a+3) (by omega)
    rw [Function.comp_apply,saved,Function.comp_apply,next_spread] at c
    exact c
  rw [←saved]
  exact u.pivot

theorem arm : ∃ Y, Path X Y ∧ Armed Y f g d a M := by
  obtain ⟨Z,r,e,q⟩ := w.read l
  let Y := Z++[three (g (4*a+2)) (g (4*a+3)) (Z.length+1)]
  have p : Path X Y := e.symm ▸ q.reads
  have before : Z <+: X := by rw [e];exact List.prefix_append _ _
  have after : Z <+: Y := List.prefix_append _ _
  have len : X.length=Z.length+1 := by rw [e,List.length_append,List.length_singleton]
  have k : Y.length=Z.length+1 := List.length_append
  have next : M+1=N := reduce l
  have bound : g (spread a M)≤Z.length := by
    have z := w.route.strict ((spread a).lt (by omega : M<N)) le_rfl
    rw [w.stop] at z;omega
  have t : Scaffold Y f g d a M := w.toScaffold.trim (by omega) (ghost ..)
    (bound.trans after.length_le) (fun i u v =>
       (lineInitial after (v.trans bound) u).trans (lineInitial before (v.trans bound) u).symm)
  have e0 : f (M+1)<g 0 := next.symm ▸ w.sep
  have e1 : f (M+1)≤Z.length := e0.le.trans ((t.route.le (Nat.zero_le _) le_rfl).trans bound)
  have e2 := ((show Track X f (M+1) by rw [next];exact w.frame).trim before e1).extend after
  refine ⟨Y,p,t,e2,e0,l,⟨w.valid.trans p,?_,t.route.edge _ ?_⟩,by omega⟩
  · rw [k];exact lastLine _ _
  rw [later (by have:=t.large;omega)]
  have := t.large;omega

end Ready
#print axioms Ready.arm
end Init
end YNext.Tower
