import ProvableZdr.Llama2c.Main.BuildTransformer.StateEnter
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnBlock

namespace ProvableZdr.Llama2c.Composition.StateEnter
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete CallLegs Spec

set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

def view (s : KernelState) (k : KernelData) : KernelState := {s with external := k}

theorem replay {l ds H k} (source : CutState l .checkpointBack ds H)
    (stores : ReturnStores (atPrefix l ds).external k) :
    let s := view (atPrefix l ds) k
    StepsN Img.image 4 (before s) (after s) :=
  walkWords _ (stores.readable ((popWord source.saved).readable (by decide)))

/-- The decision list and the native instruction count are independent. A
    schedule can extend turns while retaining the same index and VM state. -/
structure Cursor (l : Launch) (ds turns : List Decision) (G : Image.Instrs engineMachine Img.image)
    (x : State Img.image) (j : Nat) (t : Thread KernelData) : Prop where
  exhausted : OutsidePrefix l ds turns
  state : atPrefix l (ds ++ turns) = x.machine
  stores : ReturnStores (atPrefix l ds).external x.machine.external
  agree : Agrees G.lifting x
  run : Running x l.tid t
  only : OnlyTask x.machine l.tid
  count : j ≤ 4
  path : StepsN Img.image j (before (view (atPrefix l ds) x.machine.external)) t

theorem Cursor.atEnd {l ds turns H G x t} (c : Cursor l ds turns G x 4 t)
    (source : CutState l .checkpointBack ds H) (here : At l .checkpointBack (atPrefix l ds)) :
    SiteBoundary l .state (ds ++ turns) := by
  obtain rfl := ReturnBlock.unique c.path (replay source c.stores)
  exact handoff source here c.exhausted G c.state c.agree c.stores c.run

theorem Cursor.fn {l ds turns G x j t} (c : Cursor l ds turns G x j t) (interior : j < 4) :
    t.fn = "build_transformer" ∧ t.label = 1 ∧ t.index = j := by
  have loc := ReturnBlock.interior c.path (F := Img.Fn.build_transformer.ir Img.place_build_transformer)
    Calls.Transformer.lookup (by change 0 + j < (Img.Fn.build_transformer.counts 1).length; rw [show (Img.Fn.build_transformer.counts 1).length = 4 by decide +kernel, Nat.zero_add]; exact interior)
    ReturnBlock.bodies.2
  exact ⟨loc.1,loc.2.1,by simpa only [before, Calls.Transformer.resume, Calls.Transformer.block, Nat.zero_add] using loc.2.2.1⟩

noncomputable def tailPC (j : Nat) := Img.place_build_transformer.pc Img.Fn.build_transformer.code
    (Img.Fn.build_transformer.code.firsts.get 1 + j)

theorem Cursor.rip {l ds turns G x j t} (c : Cursor l ds turns G x j t) (less : j < 4) :
    x.machine.RIP = tailPC j := by
  obtain ⟨fn, label, index⟩ := c.fn less
  obtain ⟨e, found, rip⟩ := (runningAt c.agree c.run).2.rip
  rw [fn] at found
  obtain rfl := Option.some.inj ((show Img.image.entry "build_transformer" =
    some ⟨Img.Fn.build_transformer.fn, Img.place_build_transformer⟩ from rfl).symm.trans found)
  rwa [label, index] at rip

private theorem addresses : ∀ j : Fin 4, 0x4021c8 ≤ (tailPC j).toNat ∧
    (tailPC j).toNat < 0x4021d8 := by decide +kernel

theorem Cursor.range {l ds turns G x j t} (c : Cursor l ds turns G x j t) (less : j < 4) :
    0x4021c8 ≤ x.machine.RIP.toNat ∧ x.machine.RIP.toNat < 0x4021d8 := by
  rw [c.rip less]
  exact addresses ⟨j,less⟩

theorem Cursor.noHeap {l ds turns H G x j t} (c : Cursor l ds turns G x j t)
    (source : CutState l .checkpointBack ds H) (here : At l .checkpointBack (atPrefix l ds)) :
    publicRequest x.machine x.machine.RIP = none := by
  by_cases less : j < 4
  · have bounds := c.range less
    have away (p : BitVec 64) (above : 0x4021d8 ≤ p.toNat) : x.machine.RIP ≠ p := by
      intro eq
      rw [eq] at bounds
      omega
    simp only [publicRequest, if_neg (away 0x40639d (by decide)),
      if_neg (away 0x406040 (by decide)), if_neg (away 0x406127 (by decide))]
  · have eq : j = 4 := Nat.le_antisymm c.count (by omega)
    subst j
    have done_ := (c.atEnd source here).1.1.1.rip
    rw [c.state] at done_
    rw [show x.machine.RIP = Cut.state.pc from done_]
    rfl

theorem Cursor.site {l ds turns G x j t} (c : Cursor l ds turns G x j t)
    (less : j < 4) : SiteFacts l (ds ++ turns) := by
  have b := c.range less
  constructor
  · rintro pc site (rfl|rfl) _
    all_goals have hit := congrArg BitVec.toNat site.rip; rw [c.state] at hit
    · change x.machine.RIP.toNat = 0x40639d at hit
      omega
    · change x.machine.RIP.toNat = 0x406040 at hit
      omega
  · intro site
    have hit := congrArg BitVec.toNat site.rip
    rw [c.state] at hit
    change x.machine.RIP.toNat = 0x401040 at hit
    omega

end ProvableZdr.Llama2c.Composition.StateEnter
