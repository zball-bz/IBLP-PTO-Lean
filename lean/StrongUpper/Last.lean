import StrongUpper.Relative

/-! The greatest symbol can be used either as a free parameter
or as the history of one more complete ordinal recursion. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}
variable {P Q : Claim B}

theorem Relative.imp (h : Relative P) (k : Relative Q) :
    Relative (fun T x => P T x → Q T x) :=
  (h.and k.neg).neg.congr fun _ _ => by tauto

theorem Relative.iff (h : Relative P) (k : Relative Q) :
    Relative (fun T x => P T x ↔ Q T x) :=
  ((h.imp k).and (k.imp h)).congr fun _ _ => iff_iff_implies_and_implies.symm

theorem Relative.or (h : Relative P) (k : Relative Q) :
    Relative (fun T x => P T x ∨ Q T x) :=
  (h.neg.and k.neg).neg.congr fun _ _ => by tauto

theorem Relative.existsOld {P : Channel B → B.O → B.O → Prop}
    (d : Relative (fun T x => P T (fst x) (snd x))) :
    Relative (fun T x => ∃ y, P T x y) := by
  have r : Relation B (fun x y => box x (snd y)=y) :=
    fun _ _ _ _ a b => equal (code_box a (code_snd b)) b
  refine (d.existsOver r).congr ?_
  intro T x
  constructor
  · rintro ⟨y,e,p⟩
    have h := congrArg fst e
    rw [Language.first] at h
    exact ⟨_,h.symm ▸ p⟩
  rintro ⟨y,p⟩
  exact ⟨box x y,by rw [second],by rw [Language.first,second];exact p⟩

theorem Relative.allOld {P : Channel B → B.O → B.O → Prop}
    (d : Relative (fun T x => P T (fst x) (snd x))) :
    Relative (fun T x => ∀ y, P T x y) :=
  (Relative.existsOld (P:=fun T x y => ¬P T x y) d.neg).neg.congr fun _ _ => by simp

theorem Actual.from_expr {F : Script B m} {p : Expr B m} {U : Channel B}
    (e : ∀ x, p.eval (solved F) x ↔ U x) : Actual U := by
  refine ⟨m,F,p.rename Fin.castSucc,fun T x => (p.renamed ..).trans ?_⟩
  rw [show (fun i => extendBy (solved F) T i.castSucc)=solved F from
    funext (fun _ => Fin.snoc_castSucc ..)]
  exact e _

theorem split_last (R : Table B (m+1)) :
    extendBy (R ∘ Fin.castSucc) (R (Fin.last m))=R := by
  funext i
  cases i using Fin.lastCases with
  | last => rw [extendBy,Fin.snoc_last]
  | cast => rw [extendBy,Fin.snoc_castSucc];rfl

theorem Actual.written {U : Channel B} (e : Actual U) :
    ∃ (m : ℕ) (F : Script B m) (p : Expr B m), ∀ x, p.eval (solved F) x ↔ U x := by
  obtain ⟨m,F,p,h⟩ := e
  let L := attach F p
  have a : solved L ∘ Fin.castSucc=solved F := (included F p).consistent
  have k := split_last (solved L)
  rw [a] at k
  refine ⟨_,L,p,fun x => ?_⟩
  have b := h (solved L (Fin.last m)) x
  rw [k] at b
  exact b

theorem Actual.trace {U : Channel B} (e : Actual U) :
    ∃ d : B.O, Joint.Old.RealName B.H d ∧
      ∀ i : B.N, Mem B.rel (B.number i) d ↔ U (B.number i) := by
  obtain ⟨m,F,p,h⟩ := e.written
  obtain ⟨d,f,k⟩ := old_trace p (solution F)
  exact ⟨d,f,fun _ => (k _).trans (h _)⟩

def earlier (T : Channel B) (t : Stage B) (z : B.O) :=
  (∃ q x, key q x=z ∧ q<t) ∧ T z

theorem final_clip (R : Table B (m+1)) (t : Stage B) :
    clip R (Fin.last _) (stamp t) (Fin.last _)=earlier (R (Fin.last _)) t := by
  funext z
  simp only [clip,lt_self_iff_false,false_or,true_and,earlier]
  rfl

theorem Relative.solve (e : Relative P) :
    ∃ H : Channel B, Actual H ∧ ∀ t x, H (key t x) ↔ P (earlier H t) (key t x) := by
  obtain ⟨m,F,p,r⟩ := e
  let R := solved (attach F p)
  let H := R (Fin.last m)
  refine ⟨H,Actual.from_expr (F:=attach F p) (p:=.ask (Fin.last m)) (fun _ => Iff.rfl),?_⟩
  intro t x
  have h := split_last (clip R (Fin.last m) (stamp t))
  rw [final_clip,show clip R (Fin.last m) (stamp t) ∘ Fin.castSucc=solved F from prior F p _] at h
  refine (newest F p t x).trans ?_
  have y := r (earlier H t) (key t x)
  rw [show extendBy (solved F) (earlier H t)=_ from h] at y
  exact y

#print axioms Actual.trace
#print axioms Relative.solve
end
end GapStudy.GapNext.StrongUpper
