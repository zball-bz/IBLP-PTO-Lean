/-
Some proof steps adapted from BareGap/Done in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareSlice

/-! Storage in an earlier block is accessible at the first reserved
level in a later block. The book itself need not belong to that level. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


open Endpoint Levels.History
variable {m n : ℕ}

theorem Keeps.saved (a : Keeps H p i j t) : Saved H p i j t := by
  obtain ⟨r,g,l,d,e,f⟩ := a
  exact ⟨r.2.2.2.2,g,l,d,e,f.2.2.2.2⟩

theorem Keeps.read (a : Keeps H p i j t) (i' : Mem V i H.height)
    (j' : Mem V j H.height) : Pos H i j t := a.saved.pos i' j'

def Packed (H : HeadData V) (z : U) (n : ℕ) (x : U) :=
  ∃ c, Clock V H.height H.omega (n+1) x c ∧
    ∃ D : Book H c, PacketTower.Below V D.last z ∧
      ∃ b, Book.Stop H c b ∧ ∃ i t, Check.NatAt V (n+1) i ∧ Keeps H (D.L b) i x t

theorem Book.sub_end (D : Book H c) (m : Mem V b c) :
    PacketTower.Below V (D.L b) D.last := by
  rw [D.end_eq]
  exact D.F.nested H _ _ m (.inr rfl)

theorem Book.overlap (D : Book H c) (E : Book H d) (m : Mem V d c) :
    E.last=D.L d :=
  D.congr_run (.inl m) E.F.run

theorem Packed.transport (s : Packed H z m j)
    (D : Book H c) (mi : Check.NatAt V (m+1) i) (a : Pos H i j t)
    (p' : Mem V p c) (h : ∀ u, Clock V H.height H.omega (m+1) j u → Mem V u p) :
    Saved H (D.L p) i j t := by
  obtain ⟨d,o,E,_,b,k,i',t',num,f⟩ := s
  obtain rfl := Check.unique H _ mi num
  obtain rfl := a.unique (f.read a.left a.right)
  apply f.saved.mono
  intro x hx
  have l := E.sub_end k.cap _ hx
  rw [D.overlap E (D.F.run.1.1 _ p' _ (h _ o))] at l
  exact D.F.nested H _ _ (h _ o) (.inl p') _ l

namespace Sheet
variable (S : Plan H n q c) (D : Book H c)
def Done (d x : U) :=
  ∃ b, Mem V b c ∧ Time S d x b ∧ ∃ t, Mem V t c ∧
    Index.Row V S.full.graph S.R x t ∧ Keeps H (D.L b) S.R x t

theorem done_def (d : U) : Def V {id} (Done S D d) := by
  let A : Set (U → U) := {id}
  let B := up A (id : U → U)
  let C := up B (id : U → U)
  let v := Term.snd A (id : U → U)
  let t := Term.snd B (id : U → U)
  let y := Term.snd C (id : U → U)
  have test := exists_mem (Term.const c) ((time_def S d (ident.fst id) v).and
    (exists_mem (Term.const c) ((PacketTower.row H S.full.graph (Term.const S.R)
      ((ident.fst id).fst id) t).and
        (atLevel H D.g (v.fst id) (keeps_def H y (Term.const S.R)
          (((ident.fst id).fst id).fst id) (t.fst id))))))
  refine test.congr ?_
  intro x
  constructor
  · rintro ⟨b,l,p,t,m,k,u,h,n⟩
    have eq : u=D.L b := (D.F.iff (.inl l)).mp h
    subst u
    exact ⟨b,l,p,t,m,k,n⟩
  rintro ⟨b,l,p,t,m,k,h⟩
  exact ⟨b,l,p,t,m,k,_,(D.F.iff (.inl l)).mpr rfl,h⟩
end Sheet
#print axioms Sheet.done_def
end OmegaY.PTO.Gap.Thin.Bare.Reglue
