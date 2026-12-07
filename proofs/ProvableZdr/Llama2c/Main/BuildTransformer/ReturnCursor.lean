import ProvableZdr.Llama2c.Main.BuildTransformer.CheckpointReturn
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnBlock

namespace ProvableZdr.Llama2c.Composition.CheckpointReturn
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete CallLegs Spec

set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

/-- Replay the reader epilogue with the source registers and the current store. -/
def view (s : KernelState) (k : KernelData) : KernelState := {s with external := k}

theorem replay {l ds H k} (source : CutState l .weightsBack ds H)
    (stores : ReturnStores (atPrefix l ds).external k) :
    let s := atPrefix l ds
    ∃ o, Returned (view s k) o ∧ StepsN Img.image 8 (before (view s k)) (Calls.Transformer.resume o []) := by
  obtain ⟨reads, ret⟩ := stack source.saved
  apply countedWords
  exact ⟨fun off h => stores.readable (reads off h), (stores.load _ 64).trans ret⟩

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
  count : j ≤ 8
  path : StepsN Img.image j (before (view (atPrefix l ds) x.machine.external)) t

theorem Cursor.atEnd {l ds turns H G x t} (c : Cursor l ds turns G x 8 t)
    (source : CutState l .weightsBack ds H) (here : At l .weightsBack (atPrefix l ds)) :
    SiteBoundary l .checkpointBack (ds ++ turns) := by
  obtain ⟨o, restored, walked⟩ := replay source c.stores
  obtain rfl := ReturnBlock.unique c.path walked
  have history : ReturnStores (atPrefix l ds).external o.store := restored.store.symm ▸ c.stores
  have raw : RegistersAt (atPrefix l ds).external (reg (atPrefix l ds) .rsp)
      (argsOf (ThreadContext.capture (atPrefix l ds))) {o with store := (atPrefix l ds).external} :=
    ⟨rfl, restored.rsp, restored.rbx.trans (c.stores.load _ _), restored.steps.trans (c.stores.load _ _),
      restored.seed.trans (c.stores.load _ _), restored.options.trans (c.stores.load _ _), restored.fs, restored.mxcsr, restored.df⟩
  exact handoff source here c.exhausted raw history G c.state c.agree c.run

theorem Cursor.fn {l ds turns G x j t} (c : Cursor l ds turns G x j t) (interior : j < 8) :
    t.fn = "read_checkpoint" ∧ t.label = 22 ∧ t.index = j := by
  have loc := ReturnBlock.interior c.path (F := Img.Fn.read_checkpoint.ir Img.place_read_checkpoint)
    Llama2c.ReadCheckpoint.lookup (by change 0 + j < (Img.Fn.read_checkpoint.counts 22).length; rw [show (Img.Fn.read_checkpoint.counts 22).length = 8 by decide +kernel, Nat.zero_add]; exact interior)
    ReturnBlock.bodies.1
  exact ⟨loc.1,loc.2.1,by simpa only [before, Llama2c.ReadCheckpoint.block, Nat.zero_add] using loc.2.2.1⟩

noncomputable def epiloguePC (j : Nat) := Img.place_read_checkpoint.pc Img.Fn.read_checkpoint.code
    (Img.Fn.read_checkpoint.code.firsts.get 22 + j)

theorem Cursor.rip {l ds turns G x j t} (c : Cursor l ds turns G x j t) (less : j < 8) :
    x.machine.RIP = epiloguePC j := by
  obtain ⟨fn, label, index⟩ := c.fn less
  obtain ⟨e, found, rip⟩ := (runningAt c.agree c.run).2.rip
  rw [fn] at found
  obtain rfl := Option.some.inj ((show Img.image.entry "read_checkpoint" =
    some ⟨Img.Fn.read_checkpoint.fn, Img.place_read_checkpoint⟩ from rfl).symm.trans found)
  rwa [label, index] at rip

private theorem addresses : ∀ j : Fin 8, 0x4020d8 ≤ (epiloguePC j).toNat ∧
    (epiloguePC j).toNat < 0x4020e7 := by decide +kernel

theorem Cursor.range {l ds turns G x j t} (c : Cursor l ds turns G x j t) (less : j < 8) :
    0x4020d8 ≤ x.machine.RIP.toNat ∧ x.machine.RIP.toNat < 0x4020e7 := by
  rw [c.rip less]
  exact addresses ⟨j,less⟩

theorem Cursor.noHeap {l ds turns H G x j t} (c : Cursor l ds turns G x j t)
    (source : CutState l .weightsBack ds H) (here : At l .weightsBack (atPrefix l ds)) :
    publicRequest x.machine x.machine.RIP = none := by
  by_cases less : j < 8
  · have bounds := c.range less
    have away (p : BitVec 64) (above : 0x4020e7 ≤ p.toNat) : x.machine.RIP ≠ p := by
      intro eq
      rw [eq] at bounds
      omega
    simp only [publicRequest, if_neg (away 0x40639d (by decide)),
      if_neg (away 0x406040 (by decide)), if_neg (away 0x406127 (by decide))]
  · have eq : j = 8 := Nat.le_antisymm c.count (by omega)
    subst j
    have done_ := (c.atEnd source here).1.1.1.rip
    rw [c.state] at done_
    rw [show x.machine.RIP = Cut.checkpointBack.pc from done_]
    rfl

theorem Cursor.site {l ds turns G x j t} (c : Cursor l ds turns G x j t)
    (less : j < 8) : SiteFacts l (ds ++ turns) := by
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

end ProvableZdr.Llama2c.Composition.CheckpointReturn
