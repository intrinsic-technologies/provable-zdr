import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticStatus
import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticKernel
import ProvableZdr.Llama2c.CallLegs.Contract
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Spec Composition Composition.CallLegs Llama2c.Calls Llama2c.Main.Exit

private theorem stdoutDrained {s : KernelState} (rep : FileRep s.external stdout .stdout)
    (zero : stdoutPending s=0) : ExitFile.drained s.external stdout := by
  have h := rep.writeBounds
  change WriteBounds _ (field s.external stdout 56 64) (field s.external stdout 40 64) _ _ at h
  change (field s.external stdout 40 64).toNat-(field s.external stdout 56 64).toNat=0 at zero
  rcases h with ⟨lo,hi,_⟩|⟨_,ordered,_,_⟩
  · exact hi.trans lo.symm
  · apply BitVec.eq_of_toNat_eq
    have le := BitVec.le_def.mp ordered
    omega

/-- Build the physical handoff from the frame restored by the diagnostic RET.
The tokenizer's open FILE gets its separation from its live heap allocation.
The diagnostic has already written stderr, so only stdout needs a zero budget. -/
theorem DiagnosticReturn.ofRow {l d fp v s base below above depth H keep}
    (heap : HeapHere (Concrete.heapEnv l) H 0x418078 keep s.external base below above)
    (layout : ReadCheckpoint.StdioLayout (Concrete.heapEnv l) 0x418078 base below above)
    (sp : word v 4=base-BitVec.ofNat 64 depth) (room : depth+2216≤below)
    (fs : word v 53=0x418078)
    (stdio : PipeStdioInv l (FileHeap.owns H) (diagnosticFiles d fp) s)
    (stdinEmpty : ExitFile.consumed s.external stdin) (stdoutEmpty : stdoutPending s=0)
    (fileEmpty : d=.short → ExitFile.consumed s.external fp)
    (shutdown : ExitReads s.external) (tid : memLoad s.external 0x4180a8 32=BitVec.ofNat 32 l.tid.val) :
    DiagnosticReturn l d fp v s.external 0 := by
  have off : depth≤below := by omega
  have win : Window s.external (word v 4) 2216 0 := by
    rw [sp]
    exact (heap.window.lower off).shrink (by omega) (Nat.zero_le _)
  have coords : (word v 4).toNat=base.toNat-depth := sp ▸ heap.window.at_ off
  have bottom := layout.stackBase
  have fileList : diagnosticFiles d fp=[] ∨ ∃ f, diagnosticFiles d fp=[f] := by
    cases d with
    | short => exact .inr ⟨_,rfl⟩
    | openFile => exact .inl rfl
  have allRead : ∀ f∈diagnosticFiles d fp, ExitFile.consumed s.external f.ptr := by
    intro f member
    cases d with
    | short => exact List.mem_singleton.mp member ▸ fileEmpty rfl
    | openFile => exact nomatch member
  refine ⟨win,by omega,fs,⟨heap.errno.1,heap.errno.2.1⟩,
    ExitFileTable.ofStdio stdio fileList stdinEmpty (stdoutDrained stdio.staticOut stdoutEmpty)
      allRead heap.window.injective,?_,shutdown,tid⟩
  rintro rfl z hz
  have owned := (stdio.heapFiles ⟨fp,.tokenizer⟩ (List.mem_singleton_self _)).2.1
  apply ReadCheckpoint.StdioLayout.fileApart heap.inv owned
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨_,layout.dataSeg,by decide,by decide⟩
  · exact ⟨_,layout.dataSeg,by decide,by decide⟩
  · obtain ⟨range,member,lo,hi⟩ := layout.stackForeign
    have old : (base-BitVec.ofNat 64 below).toNat=base.toNat-below := heap.window.base
    have new_ : (word v 4-2216).toNat=(word v 4).toNat-2216 := win.base
    have low := heap.window.low
    refine ⟨range,member,?_,?_⟩
    · change range.1.toNat≤(word v 4-2216).toNat
      omega
    · change (word v 4-2216).toNat+2216≤range.1.toNat+range.2
      change (base-BitVec.ofNat 64 below).toNat+(below+above)≤range.1.toNat+range.2 at hi
      omega

/-- The failed-open and short-read exits have no normal return at tokenizerBack.
The physical prefix and the terminal suffix are indexed by the same launch. -/
theorem diagnosticRowFinish {l : Launch} {d fp v x above ds entry}
    (outer : Build.Frames) (post : DiagnosticReturn l d fp v x.machine.external above)
    (at_ : Concrete.atPrefix l ds=x.machine)
    (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (Build.block d.label d.body v x.machine.external outer))
    (kernel : DiagnosticKernel l x.machine.external) (timers : ReachableTimersQuiet x.machine l.tid)
    (safe : Llama2c.Safe l.initial x.machine l.tid l.ports)
    (only : OnlyTask x.machine l.tid) :
    ToCut l (Back Concrete.carry l .tokenizer entry) x.machine (165+armedCount x.machine.external) ∧
    (∀ tail, (Ladder.trace P l.initial (ds++tail)).ending=.exhausted → SiteFacts l (ds++tail)) ∧
    ∀ tail, let tr := Ladder.trace P x.machine tail
      Llama2c.Safe l.initial tr.state l.tid l.ports ∧
        (tr.events=[] ∨ Llama2c.ExitPrefixAmong l.initial l.tid tr.events) := by
  have travel : TravelReady l x.machine :=
    ⟨safe,kernel.ready,only,kernel.owner,kernel.sockets,kernel.files⟩
  exact diagnosticFinish (diagnosticStatusOne outer post ag run travel timers kernel.space)
    at_ (Back Concrete.carry l .tokenizer entry)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
