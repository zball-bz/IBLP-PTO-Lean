import YNext.Failure

/-! Exact prefixing of an arbitrary failure witness. No external
induction on the length of the history or canonical choice of its
unused data is required. -/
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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l : B.O} {i j k r p q : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}


def AddLog (l h : B.O) (j : B.N) (s : B.O) (k : B.N) (g : B.O) :=
  depth l=j ∧ state l j=s ∧ dial l j=k ∧ ask l j=g ∧
    ∀ i, i<j → state l i=state h i ∧ dial l i=dial h i ∧ ask l i=ask h i

theorem add_log (h : B.O) (j : B.N) (s : B.O) (k : B.N) (g : B.O) :
    ∃ l, AddLog l h j s k g := by
  let E : B.N→B.O := fun i => if i<j then book h i else box s (plate k g)
  have t : CanWrite (fun _ => True) E := by
    intro Y Γ x u p q
    have a : Def B.H Γ (fun z => True ∧
        ((x z<j ∧ natAt (snd h) (x z)=u z) ∨ (¬x z<j ∧ box s (plate k g)=u z))) := by
      inside_form
    exact a.congr fun z => by unfold E book;split <;> simp_all only [not_false_eq_true,
      true_and,false_and,or_false,false_or,not_true_eq_false]
  obtain ⟨l,d⟩ := t.partialTable (B.raw.S j)
  have r (i) (e : i≤j) : book (plate j l) i=E i := by
    rw [book,snd_plate]
    exact d.fetch ⟨(lt_next B.A _ _).mpr e,trivial⟩
  have y : book (plate j l) j=box s (plate k g) := (r j le_rfl).trans (if_neg (lt_irrefl _))
  refine ⟨plate j l,sheet_plate ..,?_,?_,?_,?_⟩
  · rw [state,y,first]
  · rw [dial,y,second,sheet_plate]
  · rw [ask,y,second,snd_plate]
  intro i e
  have a : book (plate j l) i=book h i := (r i e.le).trans (if_pos e)
  simp only [state,dial,ask,a,and_self]

theorem Fails.now {s : B.O}
    (bad : ¬Good T s ∨ Call R s k g ∧ ¬∃ w,Use m s k g w) :
    Fails T R s := by
  obtain ⟨h,r,e,f,l,_⟩ := add_log s 0 s k g
  refine ⟨h,r.symm ▸ ?_,?_⟩
  · exact e
  refine ⟨fun i q => ((q.trans_eq r).not_ge (zero_bound B.A i)).elim,?_⟩
  rw [Lost,SoundAt,e,f,l]
  exact bad

theorem Fails.back (b : Fails T R d) (c : Call R s k g) (a : Use m s k g d) :
    Fails T R s := by
  obtain ⟨h,r,t,f⟩ := b
  obtain ⟨l,u,v,w,y,p⟩ := add_log h (depth h+1) s k g
  refine ⟨l,by rw [u,v],?_,?_⟩
  · intro i e
    rw [u] at e
    have z := (p _ e).1
    rcases (lt_succ.mp e).eq_or_lt with q|q
    · rw [z,q,SoundAt,v,w,y,r]
      exact ⟨c,a⟩
    obtain ⟨z₁,z₂,z₃⟩ := p _ (add_lt_add_left q 1)
    rw [SoundAt,z₁,z₂,z₃,z]
    exact t i q
  obtain ⟨z₁,z₂,z₃⟩ := p _ (lt_succ.mpr (zero_bound B.A _))
  rw [Lost,SoundAt,z₁,z₂,z₃]
  exact f

namespace Clear
variable (a : Clear T R s)
include a

theorem good : Good T s := by
  by_contra g
  exact a.2 (Fails.now (k:=0) (g:=s) (.inl g))

theorem push (c : Call R s k g) (u : Use m s k g d) : Clear T R d :=
  ⟨u.legal,fun h => a.2 (h.back c u)⟩

theorem play (c : Call R s k g) : ∃ d, Use m s k g d ∧ Clear T R d := by
  have t : ∃ d,Use m s k g d :=
    Classical.byContradiction fun h => a.2 (Fails.now (.inr ⟨c,h⟩))
  exact ⟨_,t.choose_spec,a.push c t.choose_spec⟩

end Clear

#print axioms Fails.back
#print axioms Clear.play
end
end YNext.Inside.Language
