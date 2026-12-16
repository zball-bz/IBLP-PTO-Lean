import YNext.Repaint

/-! Soundness of the finite relabelling test, including arbitrary
older rays and the pending exit. -/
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
open IBLP IBLP.WF030.Board IBLP.WF030.Block
variable {s t u : Board} {k₀ : Block} {g h : Graph}

variable {L K : ℕ→Tag r}

namespace Tones
variable (w : Written s L) (v : Tones s K)
include w v
local notation "W" => repaint s K

theorem stem : Stem W := by
  have a := Paint.form s K
  have y := w.live.toStem
  refine ⟨y.root,y.top,fun h => y.max h,fun h b => y.parent h b,
    fun d h b => y.tight d h b,(a.slot _).trans y.first,?_,?_⟩
  · intro i j e
    have p : s.edge i j := e
    by_cases h : s.slot j=0
    · exact .inl ⟨by
        change (W).pos i<(W).pos j
        rw [Paint.write p.left,Paint.write p.right]
        exact Tag.before (v.red _ _ p h),(a.slot _).trans h⟩
    refine .inr ⟨?_,?_⟩
    · change (W).pos i=(W).pos j
      rw [Paint.write p.left,Paint.write p.right,v.blue _ _ p h]
    change (W).slot j=(W).slot i+1
    rw [a.slot,a.slot]
    exact ((y.follow p).resolve_left (fun g => h g.2)).2
  intro i b h;rw [a.slot];exact y.begins b ((a.start i).mp h)

theorem head (a : s.on i) (b : s.hot i) : Hot W i := by
  have p := Paint.form s K
  have t := w.live.link a b
  have e := t.fromSource
  refine ⟨e,?_,(p.slot _).trans t.boundary,mt (p.start i).mp t.cont,?_,?_⟩
  · obtain ⟨j,o,l,u,g⟩ := t.opens
    exact ⟨j,o,l,u,(p.start _).mpr g⟩
  · rw [p.rho];exact p.keepClosed t.stack
  change Pass ((W).pos (s.e i)) ((W).pos (s.p i)) ((W).pos i) ((W).J i)
  rw [Paint.outgoing _ a b,Paint.write e.right,Paint.write e.left,Paint.write a]
  have l := v.red _ _ e t.boundary
  have k := Tag.pass (v.jump _ a b) rfl (Tag.before l)
  rwa [Tag.apply_rise,v.relay _ a b] at k

theorem route : Route W := by
  have q := Paint.form s K
  refine ⟨v.stem w,fun x h => v.head w x ((q.hot _).mp h),?_⟩
  intro i j e h
  have a : s.edge i j := e
  have n := (q.hot _).mp h
  obtain ⟨z,u,_⟩ := w.live.next a n
  refine ⟨?_,(q.slot _).trans u,?_⟩
  · rw [q.rho];exact z
  have m := (w.live.link a.left n).fromSource.right
  rw [Paint.outgoing _ a.left n,Paint.write a.right]
  exact Tag.has_of (v.jump _ a.left n) rfl (v.exit i j a n)

theorem written : Written W K := by
  have q := Paint.form s K
  refine ⟨⟨⟨v.route w,w.live.covers,w.live.sound⟩,w.live.indexed⟩,fun _ h => Paint.write h,
    v.real,fun i h => (q.slot _).trans_le (w.ceiling i h),
    fun _ h b => v.jump _ h ((q.hot _).mp b),?_⟩
  intro i h b
  have a := (q.hot i).mp b
  have m := (w.live.link h a).fromSource.right
  rw [Paint.outgoing (s:=s) _ h a]
  change _=graphOf ((W).pos (s.e i)) _
  rw [Paint.write m];rfl
end Tones

#print axioms Tones.written
end
end YNext.Rates
