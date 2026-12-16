import PanelGrow.Reply
import PanelStair.Numerical

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The diagram x includes the entire staircase and ends at its
last row. Only its first row will be assigned a visible new slot. -/
open Encodable
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
variable {a : A.N}

theorem trailEnd_pr : Primrec₂ (fun s (n : ℕ) => encode (nums s++[n])) :=
  Primrec₂.mk (Primrec.encode.comp (Primrec.list_append.comp (nums_rec.comp Primrec.fst)
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))

abbrev extendList := lift₂ trailEnd_pr.to_comp
theorem extendList_def : DefBinary extendList := lift₂_def _
@[simp] theorem extendList_std (s n : ℕ) :
    extendList genuine s n=encode (nums s++[n]) := eval_lift₂ _ _ _

theorem nil_def {Γ : Context} : Term Γ (fun A _ => nil A) := Term.numeral _

structure Start (A : World) (s a u r : A.N) : Prop where
  literal : Literal A r
  large : Large A r
  two : count A r=1+1
  left : minPt A r=a
  piv : pivot A r=u
  first : head A r=tip A s
  ink : marks A r=nil A

theorem Start_iff {A : World} {s a u r : A.N} : Start A s a u r ↔
    (Literal A r) ∧
    (Large A r) ∧
    (count A r=1+1) ∧
    (minPt A r=a) ∧
    (pivot A r=u) ∧
    (head A r=tip A s) ∧
    (marks A r=nil A) := by
  constructor
  · intro t;exact ⟨t.literal,t.large,t.two,t.left,t.piv,t.first,t.ink⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6⟩

theorem Start_def {Γ : Context} {s a u r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ a) (h2 : Term Γ u) (h3 : Term Γ r) :
    Def Γ (fun A ctx => Start A (s A ctx) (a A ctx) (u A ctx) (r A ctx)) := by
  simp only [Start_iff]
  route_form

def Neighbor (A : World) (r u n : A.N) :=
  NextRow A r u n ∧ marks A u=extendList A (marks A r) n
theorem Neighbor_def {Γ : Context} {r u n : Value Γ} (h0 : Term Γ r) (h1 : Term Γ u) (h2 : Term Γ n) :
    Def Γ (fun A ctx => Neighbor A (r A ctx) (u A ctx) (n A ctx)) := by
  unfold Neighbor
  route_form

structure Stair (A : World) (s a u m x : A.N) : Prop where
  prefix0 : initial A (raw A s) x
  length : size A x=nxt A s+m
  real : Reach A x
  firstEdge : edge A s a u
  beginAt : Start A s a u (laterRow A s x 0)
  steps : ∀ i, i<m → Neighbor A (laterRow A s x i) (laterRow A s x (i+1)) (nxt A s+i)
  central : ∀ i, i≤m → edge A s (pivot A (laterRow A s x i)) (center A (laterRow A s x i))
  endAt : center A (laterRow A s x m)=tip A s

theorem Stair_iff {A : World} {s a u m x : A.N} : Stair A s a u m x ↔
    (initial A (raw A s) x) ∧
    (size A x=nxt A s+m) ∧
    (Reach A x) ∧
    (edge A s a u) ∧
    (Start A s a u (laterRow A s x 0)) ∧
    (∀ i, i<m → Neighbor A (laterRow A s x i) (laterRow A s x (i+1)) (nxt A s+i)) ∧
    (∀ i, i≤m → edge A s (pivot A (laterRow A s x i)) (center A (laterRow A s x i))) ∧
    (center A (laterRow A s x m)=tip A s) := by
  constructor
  · intro t;exact ⟨t.prefix0,t.length,t.real,t.firstEdge,t.beginAt,t.steps,t.central,t.endAt⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩

theorem Stair_def {Γ : Context} {s a u m x : Value Γ} (h0 : Term Γ s) (h1 : Term Γ a) (h2 : Term Γ u) (h3 : Term Γ m) (h4 : Term Γ x) :
    Def Γ (fun A ctx => Stair A (s A ctx) (a A ctx) (u A ctx) (m A ctx) (x A ctx)) := by
  simp only [Stair_iff]
  route_form

theorem Stair.scene (d : Stair A s a u m x) : Scene A s x (m+1) := by
  refine ⟨d.prefix0,?_,d.real⟩
  rw [d.length,nxt,←add_assoc,add_right_comm]

namespace Ordinary
open IBLP WF030
variable {s a u m x i r b : ℕ}

def readDeck (s x i : ℕ) : Line := line (History.diagram x) (lengthAt s+i)
@[simp] theorem later_std (s x i : ℕ) :
    laterRow genuine s x i=encode (readDeck s x i) := by
  rw [laterRow,row_std,rowCode,add_std,nxt_std];rfl
theorem desc (d : Stair genuine s a u m x) :
    (History.diagram x).length=lengthAt s+m := by
  have h := d.length
  rwa [size_std,add_std,nxt_std] at h

theorem row_large (d : Stair genuine s a u m x) (b : i≤m) :
    Complex (readDeck s x i) (lengthAt s+i) := by
  have f : Large genuine (laterRow genuine s x i) := by
    cases i with
    | zero => exact d.beginAt.large
    | succ i =>
      have p := d.steps i ((lt_std ..).mpr b)
      erw [add_std] at p
      exact p.1.large
  rw [Large,later_std,lt_std,period_std,read_code,le_std,add_std,count_std,read_code] at f
  obtain ⟨t,e,h⟩ := reach_std.mp d.real
  have v : Path D (History.diagram x) := by rw [e,History.diagram_encode];exact h.path
  exact ⟨(sound030.ofPath v).rows _ ((Nat.succ_pos _).trans_le (Nat.le_add_right _ _))
    ((Nat.add_le_add_left b _).trans_eq (desc d).symm),f.1,f.2⟩

#print axioms row_large
end Ordinary

end
end GapStudy.ThreeSort.Local.Arith.Moves
