import YNext.GameAddLaw

/-! Given an old clear prefix, answer a question below the new
point there. A question at the new point already has the required
prefix in the supplied board. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)}


structure Got (T : Case.Table B) (R : Table B (m+1)) (s : B.O) (k : B.N) (g f : B.O) : Prop where
  receipt : Receipt B.A (sheet s) k (sheet f)
  low : LowCopy B.A k (sheet s) (sheet g) (sheet f)
  copied : Copies m k g f
  moved : Moved m s k f
  result : Clear T R f
  old : P B.A k<nxt B.A (sheet s) → Use m s k g f

theorem Added.receive (v : Added s d U) (a : Clear T R s) (z : Game T R)
    (c : Call R d k g) : ∃ f, Got T R s k g f := by
  obtain ⟨⟨h,w,b⟩,u⟩ := c
  have p := v.step
  have y := p.limit a.1.stem h.cut
  have g₀ := ((z.read _ _).mp u).2
  rcases y.eq_or_lt with l|l
  · refine ⟨g,p.prior h a.1.live v.legal.route g₀.1.live l.le
      (fun e => (e.ne l).elim) (fun _ => w),fun _ _ => Identical.refl ..,
      fun _ _ _ => rfl,?_,g₀,fun e => (e.ne l).elim⟩
    exact fun i n => (b i (p.inOld a.1.stem n)
      ((a.1.stem.below n).trans_eq l.symm)).trans (v.keep _ n)
  obtain ⟨q,t⟩ := p.query a.1.route h w l
  have x : Call R s k g :=
    z.call ⟨q,t,fun _ n e => (b _ (p.inOld a.1.stem n) e).trans (v.keep _ n)⟩ a.1 g₀
  obtain ⟨f,r,d₀⟩ := a.play x
  exact ⟨f,p.prior h a.1.live v.legal.route r.legal.live l.le (fun _ => r.reply)
    (fun e => (l.ne e).elim),r.step.low,r.low,r.old,d₀,fun _ => r⟩

namespace Got
variable (a : Got T R s k g f)
include a

theorem blue (h : Lawful m s) : Blue B.A (sheet s) k (sheet f) := by
  intro i n p z
  have q := a.receipt
  have e := h.stem.parent _ n p
  have b := h.clone a.result.1 e ((h.tone n).one.mp ((h.tone n).ne z))
    (q.icon e.left).marked (q.icon n).marked (q.strict e.left n e.lt) (a.moved _ e.left)
    (a.moved _ n)
  exact arc_single _ _ _ _ a.result.1.stem b

theorem image_edge (v : Lawful m s) (e : edge B.A (sheet s) i j)
    (h : slot B.A (sheet s) j=1) : edge B.A (sheet f) (φ B.A k i) (φ B.A k j) :=
  a.receipt.single e (a.blue v _ e.right ((zero_bound _ _).trans_lt e.lt)
    (h.trans_ne (pos_one B.A).ne'))

theorem ends (u : ¬hot B.A (sheet s) (tip B.A (sheet s))) :
    stamp m f (tip B.A (sheet f))=stamp m s (tip B.A (sheet s)) := by
  rw [a.receipt.cold u,a.moved _ a.receipt.src.1.stem.top]

end Got
#print axioms Added.receive
#print axioms Got.blue
end
end YNext.Inside.Language
