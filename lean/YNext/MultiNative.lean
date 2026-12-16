import YNext.MultiTraverse

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)


namespace Native
variable (n₀ : Native T R δ s r k g f)
local notation "N" => countNew B.A k (sheet s)
local notation "Y₀" => familyTable B.A k (sheet s)
local notation "L" => laterRow B.A (sheet f) Y₀
local notation "V₀" => result B.A k (sheet s) (sheet f)
local notation "W₀" => placeAt δ m s (center B.A r)
include n₀


theorem centre (w : ChainMarks δ m f Y₀ i d) (u : i≤N) :
    placeAt δ m d (center B.A (L i))=
      placeAt δ m f (center B.A (Arith.Moves.member B.A k (sheet s) i)) := by
  have q := n₀.grown.scan
  rw [q.actual,placeAt,w.carry _ (q.center_edge u).right];rfl

theorem before (w : ChainMarks δ m f Y₀ i d) (e : i<N) :
    placeAt δ m d (center B.A (L i))<W₀ := by
  have p := n₀.grown.scan
  have y := n₀.got
  have l := n₀.cap.1.center_owner n₀.lawful n₀.cap.2
  have a := y.result.1.strict (p.center_edge e.le).right
    (p.got.icon p.work.central.right).marked (p.earlier e)
  rw [y.moved _ p.work.central.right] at a
  rw [n₀.centre w e.le]
  exact ((rise_ready (y.result.1.valid (p.center_edge e.le).right)
    ((Moment.owner_le a.le).trans l.le)).lt (rise_ok.mpr l.le)).mpr a

theorem terminal (w : ChainMarks δ m f Y₀ N d) :
    placeAt δ m d (center B.A (L N))=W₀ := by
  have p := n₀.grown.scan
  rw [n₀.centre w le_rfl,p.final_center,placeAt,n₀.got.moved _ p.work.central.right];rfl

theorem prior (z : Game T R) (q : Locked T R δ) (ih : ∀ V, V<W₀ → Heating T R δ V) :
    ∃ d, ChainMarks δ m f Y₀ N d ∧ Clear T R d ∧ Aligned δ m d (L N) := by
  have sc := n₀.grown.scan
  have w := n₀.cap.1.scan n₀.lawful n₀.got sc
  apply traverse n₀.got.result z n₀.grown.build (by rw [sc.actual];exact w)
  intro i l d e t h
  exact h.earlier t z q ih (n₀.before e l)

theorem last (z : Game T R) (q : Locked T R δ) (ih : ∀ V, V<W₀ → Heating T R δ V) :
    ∃ d, Warm T R δ W₀ d ∧ ChainMarks δ m f Y₀ (N+1) d := by
  obtain ⟨h,w,a,b⟩ := n₀.prior z q ih
  have g := n₀.grown
  have p := g.scan
  have v : Cap δ m h (L N) := ⟨b,by rw [w.sheet_eq,p.actual];exact g.terminal.1.cont⟩
  obtain ⟨d,u⟩ := v.install a.1
  have e : slot B.A (sheet h) (center B.A (L N))=0 := by
    rw [w.sheet_eq,p.actual];exact g.terminal.2.1
  exact ⟨d,⟨h,_,a,v,u,e,n₀.terminal w⟩,w.next g.build a.1 le_rfl u⟩

#print axioms before
#print axioms last
end Native
namespace Native
variable (n₀ : Native T R δ s r k g f)
local notation "N" => countNew B.A k (sheet s)
local notation "Y₀" => familyTable B.A k (sheet s)
local notation "L" => laterRow B.A (sheet f) Y₀
local notation "V₀" => result B.A k (sheet s) (sheet f)
local notation "W₀" => placeAt δ m s (center B.A r)
include n₀


theorem tag (w : ChainMarks δ m f Y₀ (N+1) l) (q : i≤N) :
    stamp m l (φ B.A k (nxt B.A (sheet s))+i)=
      placeAt δ m f (part B.A k (sheet s) (sheet f) (center B.A r) i) := by
  have e := (w.fresh i (lt_succ.mpr q)).2
  rw [n₀.got.receipt.endLine,n₀.grown.scan.actual,Arith.Moves.member,
    (n₀.grown.scan.steps q).1] at e
  exact e

theorem resumes (w : ChainMarks δ m f Y₀ (N+1) l) :
    Resumes f l (placeAt δ m s (pivot B.A r)) := by
  have b : sheet l=V₀ := w.sheet_eq
  refine ⟨by rw [b];exact n₀.grown.base,w.carry,?_⟩
  have e := (w.fresh 0 (lt_succ.mpr (zero_bound B.A _))).2
  rw [add_zero,n₀.grown.scan.actual] at e
  exact e.trans (Aligned.fixed_pay n₀.got n₀.grown.scan)

theorem fresh (p : Joins δ m s r d) (w : ChainMarks δ m f Y₀ (N+1) l) :
    FreshFill m s d k l := by
  intro _ j a e
  have t := n₀.grown
  have c := t.scan
  have b : sheet l=V₀ := w.sheet_eq
  rw [p.1,b,t.amount] at e
  have g := n₀.got
  have v := c.work.central
  have u := (zero_bound B.A _).trans_lt v.lt
  have u₀ := n₀.lawful.stem.below v.right
  have q := t.old.writes
  have h := g.receipt.change q.tack.early t.base t.live.1.stem v.right u
  have z : part B.A k (sheet d) (sheet l) (rho B.A (sheet d) (nxt B.A (sheet s))) j=
      part B.A k (sheet s) (sheet f) (center B.A r) j := by
    rw [p.1,b,t.before.2,Arith.Moves.part,Arith.Moves.part,h,q.tack.early.q u u₀]
  have l₀ := e.trans_eq c.size
  have j₀ : listed f (part B.A k (sheet s) (sheet f) (center B.A r) j) :=
    ((g.receipt.arc v.right u).step l₀).left
  have d₀ := n₀.cap.1.center_owner n₀.lawful n₀.cap.2
  have r₀ := g.interior n₀.lawful v.right u n₀.cap.2 t.red a l₀
  rw [p.2.placed,z,w.carry _ j₀,n₀.tag w e]
  exact ⟨(lift_owner (r₀.trans d₀)).trans
      (lift_owner (n₀.cap.1.pivot_owner n₀.lawful)).symm,rfl,rfl,rfl⟩

theorem answer (p : Joins δ m s r d) (w : ChainMarks δ m f Y₀ (N+1) l)
    (a : Lawful m l) (q : Offer m d k g) : Use m d k g l := by
  refine n₀.got.answer p.2 (n₀.resumes w) a (n₀.fresh p w) ?_
  have v : sheet l=V₀ := w.sheet_eq
  rw [v,p.1]
  rw [Offer,p.1] at q
  exact n₀.grown.step q.1 q.2.1 n₀.got.low

#print axioms answer
end Native
theorem Warm.lawful (x : Warm T R δ U d) : Lawful m d := by
  obtain ⟨_,_,_,_,p,_,_⟩ := x
  exact p.2.legal

theorem Warm.step (z : Game T R) (x : Locked T R δ)
    (ih : ∀ V, V<U → Heating T R δ V)
    (w : Warm T R δ U d) (c : Call R d k g) :
    ∃ l, Use m d k g l ∧ Warm T R δ U l := by
  obtain ⟨s,r,a,h,p,b,u⟩ := w
  obtain ⟨f,t⟩ := p.2.receive a z c
  have y : Growth B.A (sheet s) r k (sheet f) :=
    (h.1.lift a.1 h.2).receive b (by rw [←p.1];exact c.1.1) t.receipt (t.blue a.1)
  have n₀ : Native T R δ s r k g f := ⟨a.1,h,t,y⟩
  subst U
  obtain ⟨l,e,m₀⟩ := n₀.last z x ih
  exact ⟨l,n₀.answer p m₀ e.lawful c.1,e⟩

theorem Locked.heating (x : Locked T R δ) (z : Game T R) (U : Moment B (m+1)) :
    Heating T R δ U := by
  refine z.earlier (P:=Heating T R δ) (fun _ v h => view_Heating T h δ v) ?_ U
  intro W ih s r d a u l e t
  exact clear_of (Warm.internal z δ W) ⟨_,_,a,u,l,e,t⟩ l.2.legal (fun _ => Warm.good z x)
    (fun _ w _ _ c => Warm.step z x ih w c)

theorem Cap.clear (q : Cap δ m s r) (z : Game T R) (x : Locked T R δ)
    (a : Clear T R s) (p : Joins δ m s r d) : Clear T R d := by
  by_cases u : slot B.A (sheet s) (center B.A r)=0
  · exact x.heating z _ _ _ _ a q p u rfl
  exact q.cold a z x u p

theorem Cap.append (q : Cap δ m s r) (z : Game T R) (x : Locked T R δ)
    (a : Clear T R s) : ∃ d, Joins δ m s r d ∧ Clear T R d := by
  obtain ⟨d,p⟩ := q.install a.1
  exact ⟨d,p,q.clear z x a p⟩

theorem flight_good (z : Game T R) (x : Locked T R δ) (a : Clear T R s)
    (p : Flight B.A (sheet s) i k)
    (v : Aligned δ m s (laterRow B.A (sheet s) i 0))
    (h : Arith.size B.A (raw B.A (sheet s))+(k+1)=Arith.size B.A i) : T.good i := by
  obtain ⟨d,t,g,u⟩ := traverse a z p v (fun _ _ _ _ b c => c.append z x b)
  have h₀ := u.good z x g
  rw [t.sheet_eq,←chain_line a.1.live.2.2.canonical,scene_closed p.scene h] at h₀
  exact h₀

#print axioms Locked.heating
#print axioms Cap.append
#print axioms flight_good
end
end YNext.Inside.Language.Multi
