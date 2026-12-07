import ProvableZdr.Llama2c.ReadCheckpoint.CloseSite
import ProvableZdr.Llama2c.ReadCheckpoint.Plan
import ProvableZdr.Llama2c.Calls.Outer
import ProvableZdr.Llama2c.ReadCheckpoint.Lift

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- The two writes at 0x402077, following ftell's return. -/
abbrev sizeSaved (v : Regs) (m : KernelData) := memStore m (word v 13) (word v 0)
abbrev closeStore (v : Regs) (m : KernelData) := memStore (sizeSaved v m) (slot v) (0x402083 : Ptr)
abbrev closeWrites (v : Regs) : List Range := [(word v 13,8), (slot v,8)]

theorem closeFrame (v : Regs) (m : KernelData) : KeptBytes m (closeStore v m) (closeWrites v) :=
  (KeptBytes.store m (word v 13) (word v 0)).trans (KeptBytes.store (sizeSaved v m) (slot v) (0x402083 : Ptr))

/-- The caller state just after ftell. Its stack contains the destination
for the file size and the next call's return slot. -/
structure Told (s : Session) (E : HeapEnv) (H : HeapState) (tp : Ptr) (above : Nat)
    (phase : InputPhase) (tid : Tid) (v : Regs) (m : KernelData) : Prop where
  layout : StdioLayout E tp (slot v) 2208 above
  heap : HeapHere E H tp (closeKeep (slot v) above) m (slot v) 2208 above
  stdio : StdioInv s (FileHeap.owns H) [⟨word v 3,.checkpoint⟩] phase m
  top : 8 ≤ above
  sizeIn : Within (word v 13,8) (windowRange (slot v) 2208 above)
  sizeWrite : Writable code m (word v 13) 8
  returnWrite : Writable code m (slot v) 8
  consumed : Fflush.consumed m (word v 3)
  align : (slot v).toNat % 16 = 8
  fs : word v 53 = tp
  df : v[22].get 1 = 0
  current : m.current = some tid
  timer : NoArmedTimer m

/-- Any writes within the checkpoint stack window miss the stdio globals,
static FILEs and the entire live checkpoint FILE header. -/
theorem checkpointStackApart {s E H tp rsp above phase ptr m ws}
    (layout : StdioLayout E tp rsp 2208 above) (inv : HeapInv E m H)
    (win : Window m rsp 2208 above)
    (stdio : StdioInv s (FileHeap.owns H) [⟨ptr,.checkpoint⟩] phase m)
    (pieces : ∀ x∈ws, Within x (windowRange rsp 2208 above)) : StackApart m [⟨ptr,.checkpoint⟩] ws := by
  obtain ⟨_,owner,file,_⟩ := stdio.heapFiles ⟨ptr,.checkpoint⟩ (List.mem_singleton_self _)
  have safe (x : Range) (hx : x∈ws) : x.1.toNat+x.2≤Memory.userLimit ∧ 0x418008≤x.1.toNat := by
    obtain ⟨lo,hi⟩ := pieces x hx
    change (rsp-BitVec.ofNat 64 2208).toNat≤x.1.toNat at lo
    rw [win.base] at lo
    exact ⟨Nat.le_trans hi win.read.1,Nat.le_trans (by decide : 0x418008≤0x419000) (Nat.le_trans layout.stackBase lo)⟩
  have stat := stackApartData win.injective (fun x hx => ⟨(safe x hx).1,.inl (safe x hx).2⟩)
  have alloc := StdioLayout.fileApart inv owner layout.stackForeign
  refine ⟨stat.cells,?_⟩
  intro p where_ x hx
  rcases where_ with rfl|rfl|rfl|⟨f,member,rfl⟩
  · exact stat.streams _ (.inl rfl) x hx
  · exact stat.streams _ (.inr (.inl rfl)) x hx
  · exact stat.streams _ (.inr (.inr (.inl rfl))) x hx
  · obtain rfl := List.mem_singleton.mp member
    exact win.injective.apart file.readable.1 (safe x hx).1 (NumDisjoint.within
      (show Within (ptr,Musl.Stdio.fileBytes) _ from ⟨Nat.le_refl _,Nat.le_refl _⟩)
      (pieces x hx) alloc.symm)

namespace Told
variable {s E H tp above phase tid v m} (h : Told s E H tp above phase tid v m)
include h

private theorem writesWithin {x : Range} (hx : x ∈ closeWrites v) :
    Within x (windowRange (slot v) 2208 above) := by
  simp only [closeWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact h.sizeIn
  · have w := h.heap.window
    unfold Within
    dsimp only
    rw [w.base]
    have := w.low; have := h.top
    omega

private theorem apartWrites : StackApart m [⟨word v 3,.checkpoint⟩] (closeWrites v) :=
  checkpointStackApart h.layout h.heap.inv h.heap.window h.stdio (fun _ hx => h.writesWithin hx)

private theorem heapAfter : HeapHere E H tp (closeKeep (slot v) above) (closeStore v m) (slot v) 2208 above := by
  have w := h.heap.window
  obtain ⟨_,own,_,_⟩ := h.stdio.heapFiles ⟨word v 3,.checkpoint⟩ (by simp)
  apply h.heap.keptSafe (initOfAlloc h.heap.inv own) (closeFrame v m)
  intro x hx
  have sub := h.writesWithin hx
  have self (r : Range) : Within r r := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have tpAway : NumDisjoint (tp,8) (windowRange (slot v) 2208 above) := by
    unfold NumDisjoint; dsimp only; rw [w.base]
    have := w.low
    rcases h.heap.tpOut.2 with hi | lo <;> omega
  refine ⟨?_, fun f hf => NumDisjoint.within (self _) sub (fieldApart h.heap.inv.1.layout h.heap.stackOff hf),
    NumDisjoint.within (self _) sub tpAway⟩
  have low := h.heap.stackOff.low
  exact Nat.le_trans sub.2 low

/-- The concrete caller after the size store and return-word push. -/
theorem callerState {w : Regs} (args : FileArgs v w) :
    let c : Call := ⟨w,closeStore v m⟩
    let a := closeContext c s E H tp above phase
    FcloseCaller a.toContext 2208 above ∧ c.mem.current=some tid ∧
      StdioInv s (FileHeap.owns H) [⟨Fclose.fp c,.checkpoint⟩] phase c.mem ∧ c.ret=0x402083 := by
  let c : Call := ⟨w,closeStore v m⟩
  let a := closeContext c s E H tp above phase
  obtain ⟨fp,sp,regs⟩ := args
  change Fclose.fp c = word v 3 at fp
  change c.rsp = slot v at sp
  have kept := closeFrame v m
  have away := h.apartWrites
  have geo : StdioLayout E tp c.rsp 2208 above := sp ▸ h.layout
  have heap : HeapHere E H tp (closeKeep c.rsp above) c.mem c.rsp 2208 above := sp ▸ h.heapAfter
  have stdio : StdioInv s (FileHeap.owns H) [⟨Fclose.fp c,.checkpoint⟩] phase c.mem := fp ▸ h.stdio.afterStack kept away
  have ret : c.ret = 0x402083 := by
    unfold Call.ret; rw [sp]
    exact memLoad_memStore_kernel code (sizeSaved v m) (slot v) (by decide) (by decide) _
      ((KeptBytes.store m (word v 13) (word v 0)).writable h.returnWrite)
  have read : Fflush.consumed c.mem (Fclose.fp c) := by
    rw [fp]
    obtain ⟨_,_,rep,_⟩ := h.stdio.heapFiles ⟨word v 3,.checkpoint⟩ (by simp)
    have eq (off : Nat) (fits : off + 8 ≤ Musl.Stdio.fileBytes) :
        field c.mem (word v 3) off 64 = field m (word v 3) off 64 := by
      have addr := toNat_add_ofNat rep.readable.1 (show off < Musl.Stdio.fileBytes by omega)
      have low := rep.readable.1
      apply kept.load (by rw [addr]; omega)
      intro x hx
      exact ((away.streams _ (.inr (.inr (.inr ⟨_,by simp,rfl⟩))) _ hx).symm.sub low
        (by rw [addr]; omega) (by rw [addr]; omega)).symm
    exact (eq 8 (by decide)).trans (h.consumed.trans (eq 16 (by decide)).symm)
  have room : c.Returnable := ⟨by simpa using heap.window.readAt (k:=0) (n:=8) (by decide) (by have := h.top; omega),
    ret ▸ (by decide)⟩
  obtain ⟨b, memory⟩ := kept.eq
  have timer : NoArmedTimer c.mem := by change NoArmedTimer (closeStore v m); rw [memory]; exact h.timer
  have current : a.caller.mem.current = some tid := by change (closeStore v m).current = _; rw [memory]; exact h.current
  have caller := checkpointCloseCaller geo heap stdio h.top room read (sp ▸ h.align)
    ((congrArg (Value.get 64) (regs.get 53 (by decide) (by decide))).trans h.fs)
    ((congrArg (Value.get 1) (regs.get 22 (by decide) (by decide))).trans h.df) timer
  exact ⟨caller,current,stdio,ret⟩

/-- Block 16 installs the return word, preserves the drained singleton and
establishes the invariant fclose contract at the actual lifted entry. -/
theorem fclose {w : Regs} (args : FileArgs v w) :
    let c : Call := ⟨w,closeStore v m⟩
    let a := closeContext c s E H tp above phase
    (Fclose.invariantSpec tid).pre a w (closeStore v m) ∧ c.ret = 0x402083 := by
  obtain ⟨caller,current,stdio,ret⟩ := h.callerState args
  exact ⟨fcloseSite caller rfl ⟨rfl,rfl⟩ current stdio,ret⟩

end Told
end ProvableZdr.Llama2c.ReadCheckpoint
