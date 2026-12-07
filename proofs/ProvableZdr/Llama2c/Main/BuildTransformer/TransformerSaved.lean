import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerSlot
import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerPushes
import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerReplay

namespace ProvableZdr.Llama2c.Composition.TransformerEnter

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete Llama2c.Main CallLegs

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

/-- The main caller's six saved registers and its return address sit above all three pushes. -/
private theorem savedWord {l ds H} {s z : KernelState} (slot : ParsedSlot l ds H s)
    (kept : KeptBytes s.external z.external (writes (reg s .rsp)))
    (off : Nat) (inside : off ≤ 968) {v : Nat} (fits : v < 256^8)
    (was : Word s (reg s .rsp + BitVec.ofNat 64 off) 8 v) :
    Word z (reg s .rsp + BitVec.ofNat 64 off) 8 v := by
  let base := reg s .rsp
  let a := base + BitVec.ofNat 64 off
  have identity := slot.heap.window.at_ (k := 968) (by decide)
  change (base + 968 - BitVec.ofNat 64 968).toNat = (base + 968).toNat - 968 at identity
  rw [show base + 968 - BitVec.ofNat 64 968 = base by bv_normalize] at identity
  have upper : base.toNat + 969 ≤ Memory.userLimit := by
    have low := slot.heap.window.low
    have hi := slot.heap.window.high
    change 32712 ≤ (base+968).toNat at low
    change (base+968).toNat+56 ≤ Memory.userLimit at hi
    omega
  have above : base.toNat ≤ a.toNat := by
    change base.toNat ≤ (base + BitVec.ofNat 64 off).toNat
    rw [toNat_add_ofNat upper (by omega : off < 969)]
    omega
  have old := CallLegs.wordOfLoad (s := s) (n := 8) was.choose_spec.1 (was.readable (by decide)) (was.bound (by decide))
  have value := old.unique was (BitVec.isLt _) fits
  obtain ⟨_,eq⟩ := kept.eq
  have selected : z.external.currentSpace? = some was.choose := by rw [eq]; exact was.choose_spec.1
  have it := CallLegs.wordOfLoad (s := z) (n := 8) selected (kept.readable (was.readable (by decide))) (was.bound (by decide))
  have load := loadAbove slot.heap.window kept above (bits := 64) (was.readable (by decide)).1
  change Word z a 8 (memLoad z.external a 64).toNat at it
  rwa [load,value] at it

/-- The reader receives all six SysV arguments, the return words from the two CALLs,
    and main's original stack saves on the exact prefix that reached the parser. -/
theorem savedAtReader {l ds turns H c m} {G : Image.Instrs engineMachine Img.image} {x : State Img.image}
    (start : Saved l .parsed ds) (history : ReturnStores (atPrefix l ds).external m)
    (slot : ParsedSlot l ds H {atPrefix l ds with external := m})
    (args : LegPlans.Arguments .transformer (argsOf (ThreadContext.capture (atPrefix l ds))) m c)
    (entry : ReaderEntry {atPrefix l ds with external := m} c)
    (agree : Agrees G.lifting x) (run : Running x l.tid (after c))
    (state : atPrefix l (ds ++ turns) = x.machine) :
    Saved l .checkpoint (ds ++ turns) ∧ Cut.checkpoint.layout l (atPrefix l (ds ++ turns)) := by
  let s := {atPrefix l ds with external := m}
  let base := reg s .rsp
  let v := Calls.Transformer.readArgs c.args
  have store : Calls.Transformer.pushed c = x.machine.external := (runningAt agree run).1
  have kept : KeptBytes s.external x.machine.external (writes base) := store ▸ entry.stores
  have win := slot.heap.window
  have regAt := readerGpr (G:=G) agree run
  have sp : reg x.machine .rsp = base - 24 := (regAt 4 (by decide) (by decide)).trans entry.stack
  have obj : word c.args 7 = base + 80 := entry.object
  have mainSp : reg x.machine .rsp + 24 = base := by rw [sp]; bv_normalize
  obtain ⟨entered,tail,prefix_,main,_,depth,outer,cells⟩ := start
  have original : base = reg (atPrefix l entered) .rsp - 968 := by
    change reg (atPrefix l ds) .rsp + 0 = _ at depth
    change reg (atPrefix l ds) .rsp = _
    exact (show reg (atPrefix l ds) .rsp = reg (atPrefix l ds) .rsp + (0 : BitVec 64) by bv_normalize).trans depth
  rw [← original] at outer cells
  have currentOuter := history.words (t := s) outer
  have selected : x.machine.external.currentSpace? = some currentOuter.choose := by
    obtain ⟨_,eq⟩ := kept.eq
    rw [eq]
    exact currentOuter.choose_spec.1
  have stackWord (offset : Nat) (within : offset ≤ 32712) (num : BitVec 64)
      (loaded : memLoad x.machine.external (base+968-BitVec.ofNat 64 offset) 64=num) :
      Word x.machine (base+968-BitVec.ofNat 64 offset) 8 num.toNat := by
    have read := kept.readable (win.readAt (k:=offset) (n:=8) within (by omega))
    have bound := win.at_ within
    have top := slot.top
    have word := CallLegs.wordOfLoad (s := x.machine) (n := 8) selected read (by
      change (base+968-BitVec.ofNat 64 offset).toNat+8 ≤ AddressSpace.userAddressLimit
      rw [bound]
      omega)
    change Word _ _ 8 (memLoad _ _ 64).toNat at word
    rwa [loaded] at word
  obtain ⟨first,second,last⟩ := stackLoads slot args
  rw [store] at first second last
  have a : base+968-BitVec.ofNat 64 976 = base-8 := by bv_normalize
  have b : base+968-BitVec.ofNat 64 984 = base-16 := by bv_normalize
  have d : base+968-BitVec.ofNat 64 992 = base-24 := by bv_normalize
  have one := stackWord 976 (by decide) _ (a.symm ▸ first)
  have two := stackWord 984 (by decide) _ (b.symm ▸ second)
  have three := stackWord 992 (by decide) _ (d.symm ▸ last)
  rw [a] at one
  rw [b] at two
  rw [d] at three
  have ptr := win.readAt (k:=928) (n:=8) (by decide) (by decide)
  change Readable m (base+968-928) 8 at ptr
  rw [show base+968-928=base+40 by bv_normalize] at ptr
  have bounds := win.at_ (k:=968) (by decide)
  change (base+968-BitVec.ofNat 64 968).toNat = (base+968).toNat-968 at bounds
  rw [show base+968-BitVec.ofNat 64 968=base by bv_normalize] at bounds
  have limit : base.toNat+968 ≤ Memory.userLimit := by
    have low := win.low
    have high := win.high
    change 32712 ≤ (base+968).toNat at low
    change (base+968).toNat+56 ≤ Memory.userLimit at high
    omega
  have above : base.toNat ≤ (base+40).toNat := by
    have addr : (base + 40).toNat = base.toNat + 40 :=
      toNat_add_ofNat (n := 968) limit (by decide : 40 < 968)
    omega
  have ptrEq := loadAbove win kept above (bits:=64) ptr.1
  constructor
  · refine ⟨entered,tail++turns,by rw [prefix_,List.append_assoc],main,?_,?_,?_,?_⟩
    · change (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      rw [← original,state]
      refine ⟨⟨one,two⟩,(regAt 7 (by decide) (by decide)).trans (entry.pathname.trans ptrEq.symm),
        (regAt 6 (by decide) (by decide)).trans obj,?_,?_,?_,?_⟩
      · exact (regAt 2 (by decide) (by decide)).trans (congrArg (·+32) obj)
      · exact (regAt 1 (by decide) (by decide)).trans (congrArg (·+264) obj)
      · exact (regAt 8 (by decide) (by decide)).trans (congrArg (·+272) obj)
      · exact (regAt 9 (by decide) (by decide)).trans (congrArg (·+280) obj)
    · rw [← original,state]; exact mainSp
    · rw [← original,state]
      exact savedWord slot kept 968 (by decide) (by decide) (history.words (t:=s) outer)
    · intro pair member
      rw [← original,state]
      have fit : pair.2 ≤ 968 := by
        simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact savedWord slot kept pair.2 fit (BitVec.isLt _) (history.words (t:=s) (cells pair member))
  · change Word _ _ 8 0x4021c8
    rw [state,sp]
    exact three

end ProvableZdr.Llama2c.Composition.TransformerEnter
