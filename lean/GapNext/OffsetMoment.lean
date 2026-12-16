import GapNext.OffsetSeparate

/-! The strict chart at the first omega of extra levels is already present at all sufficiently late internal limit offsets. -/
namespace GapStudy.GapNext.Offset
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Bare Bare.Reglue Formula Function BoundedDef PacketTower Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {a b c d f g h i j k l m n p q r s t u v w x y z : U}

open Ceiling Iterate
variable {d₀ : ℕ} {S : Chain V d₀}


namespace Region
open Endpoint.OpenBand
variable (C : Region V d₀)

def idx : C.Obj := ⟨C.R,C.down C.cap _ (num_old C.head C.num)⟩
theorem index : Check.NatAt C.rel (d₀+1) C.idx :=
  (C.passage.numeral _ _).mpr C.num

theorem omega_cut (i t a g : C.Obj)
    (e : ChartAt V C.M.height C.R C.M.omega i.val t.val) (u : Runs V i.val g.val a.val) :
    OmegaCut C.core d₀ := by
  have f : Pos C.core C.idx C.core.omega i :=
    ⟨num_old C.core C.index,omega_below C.core,
      asPrefix.mpr ⟨t,(Passing.code C.passage _ _ _ _ _).mpr e⟩⟩
  have v : Runs C.rel i g a :=
    (Truth.history_absolute C.core C.head C.baseMap (fun _ _ => Iff.rfl)
      C.passage.down rfl i g a).mpr u
  have h := after f C.index
  obtain ⟨b,s,p⟩ := drop_last C.core v h.2 (fun w => w _ h.1)
  obtain ⟨z,t,j⟩ := head_at C.ground v (.inl h.1)
  exact ⟨⟨i,b,a,s,⟨z,t,(p _ h.1 _ _ _).mp j⟩,h.2⟩,C.idx,C.index,f⟩

end Region

theorem single (d : ℕ) : Fragment.Local d [chartOnce d] := by
  intro X T S _
  obtain ⟨i,b,v,g,rfl⟩ := S.stage (omega_below S.head)
  obtain ⟨t,k⟩ := asPrefix.mp v.cert
  refine ⟨[i,t,g.last,g.g],?_⟩
  intro C e h p r
  subst S
  obtain rfl := List.mem_singleton.mp r
  have w := C.omega_cut ⟨i,h _ (by simp)⟩ ⟨t,h _ (by simp)⟩
    ⟨g.last,h _ (by simp)⟩ ⟨g.g,h _ (by simp)⟩ k g.F.run
  exact fun _ _ _ => (chartOnce_real C.core).mpr w

#print axioms single
end GapStudy.GapNext.Offset
