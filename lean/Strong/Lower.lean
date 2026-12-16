import Strong.Iterate
import Bridge.External

namespace GapStudy.GapNext.Strong
open ThreeSort ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open Weak (Before)
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}


open Reduct Thin Bare Bare.Reglue
open SetTree.Build.Relative Rich
open GapStudy.Fragments

theorem places {G : Local.Ground M} (s : Scheme G) (r : ℕ) :
    Bare.Placed (r+1) M.pred (Arithmetic.Reals M) := by
  letI := M.num
  letI := M.real
  rcases SetTree.Build.Relative.dichotomy G.ar with t|⟨a,h⟩
  · obtain ⟨R,j⟩ := Rich.actual_rows t s r
    let N := Rich.ground G t
    have u : Aux.Joint.Packed.Instance r M.pred (Arithmetic.Reals M) :=
      ⟨Rich.base G,R,N.vl,N.ac,N.hc,N.no,⟨Rich.placed G⟩,j⟩
    exact (HeadClock.Segment.Assembly.realize u).restrict (Nat.succ_pos _) (by omega)
  exact Shell.bounded_case (Weak.Finite.plain (M:=M) (n:=0) Fin.elim0 G)
    (D:=G.ar) h (Nat.succ_pos _)

theorem from_placed {n : ℕ} (h : Bare.Placed n M.pred (Arithmetic.Reals M)) (m : Numeric M)
    {Q : Declared.Order} (pr : Bare.proves (plus n) Q) : WO M Q := by
  obtain ⟨U,V,K,b,⟨p⟩⟩ := h
  let H := K.toHeadData
  letI := M.num
  letI : Nonempty (Num V) := ⟨p.e (Classical.arbitrary M.N)⟩
  obtain ⟨s,r⟩ := (plus_iff n Q).mp pr K b
  let f : {x // Descent.inside M.pred Q.dom x} →
      {x // Descent.inside (Eliminate.relation H) Q.dom x} :=
    fun x => ⟨p.e x.val,(p.agree_dom _ _).mpr x.property⟩
  refine ⟨?_,(min_iff m Q).mpr ?_⟩
  · exact {
      irrefl := fun x l => s.irrefl (f x) ((p.agree _ _ _).mpr l)
      trans := fun x y z l k => (p.agree _ _ _).mp
        (s.trans (f x) (f y) (f z) ((p.agree _ _ _).mpr l) ((p.agree _ _ _).mpr k))
      trichotomous := fun x y l k =>
        Subtype.ext (p.e.injective (congrArg Subtype.val
          (s.trichotomous (f x) (f y) (mt (p.agree _ _ _).mp l) (mt (p.agree _ _ _).mp k))))
    }
  have mi := Readback.minima (arithmetic H) (Declared.induction (arithmetic H) r)
  have ti := p.lift _ _ mi
  apply (Descent.restrict_iff m Q.dom Q.rel).mp
  intro P e g
  exact ti P e fun x step => g x fun y l => step y ((Declared.within l.1 l.2.1).mpr l.2.2)



theorem from_finite {Q : Declared.Order} {r : ℕ} (h : Bare.proves (plus (r+1)) Q) : derives S Q :=
  (strong_wo Q).mpr fun _ B s => from_placed (places s r) B.ar.model h

theorem from_union {Q : Declared.Order} (h : Bare.proves bareScheme Q) : derives S Q := by
  obtain ⟨r,d⟩ := (bare_proof _).mp h
  exact from_finite (r:=r) d

theorem lower : OneY.PairPTO.alpha ≤ Fragments.size convention S := by
  rw [←three_unions.2.2]
  exact Bare.pto_le fun Q p => instance_le convention (from_union p)

#print axioms places
#print axioms from_union
#print axioms lower

end GapStudy.GapNext.Strong
