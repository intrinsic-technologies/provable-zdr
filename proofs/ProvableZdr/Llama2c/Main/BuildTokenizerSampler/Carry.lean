import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Musl.Stdio.InvMemory
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Pipes

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Musl.Stdio

theorem kernelOnMain {l : Launch} {s z : KernelState} (before : KernelFacts l s)
    (store : z.external = {s.external with backing:=z.external.backing})
    (frontier : z.external.backing.nextPage = s.external.backing.nextPage) : KernelFacts l z := by
  let written := {s with external:={s.external with backing:=z.external.backing}}
  apply KernelFacts.of_store (s:=written) _ store
  refine {
    toKernelStore := ⟨⟨before.noKvm.files,before.noKvm.vms⟩,before.noHandler,before.space,
      before.process,?_,?_,before.filesApart⟩
    armedBound := before.armedBound
    timers := before.timers
    taskProcess := before.taskProcess
    dataLimit := before.dataLimit.of_currentProcess rfl
    nofileLimit := before.nofileLimit
    fsContext := before.fsContext
    fileSystem := before.fileSystem
    idsMapped := before.idsMapped
    socketAbsent := before.socketAbsent
    staged := ?_
    low := before.low
    quiet := before.quiet }
  · intro p present
    change p < z.external.backing.nextPage
    rw [frontier]
    exact before.allocatedFiles p present
  · intro a p off found
    change p < z.external.backing.nextPage
    rw [frontier]
    exact before.allocatedMappings a p off found
  · obtain ⟨task,proc,one,exit,signal⟩ := before.staged
    exact ⟨task,proc,⟨one.found,one.group,one.alone,one.robust,one.outsideInit,one.children,one.modeled,
      one.external,one.notifying,one.zombies.of_processes rfl⟩,exit,signal⟩

/-- After the builders close their FILEs, only the three static FILEs appear
in the stdio invariant. The raw checkpoint descriptor can still be present. -/
theorem streamsOnMain {l : Launch} {H s z} (before : Concrete.StdioInv l s H)
    (empty : memLoad s.external 0x4177c0 64 = 0)
    (store : z.external = {s.external with backing:=z.external.backing})
    (words : ∀ (a : BitVec 64) (bits : Nat), a.toNat+bits/8 ≤ 0x419000 →
      memLoad z.external a bits = memLoad s.external a bits) : Concrete.StdioInv l z H := by
  have view : LinuxUserProofs.Memory.space z.external = LinuxUserProofs.Memory.space s.external := by rw [store]; rfl
  have read {a n} (h : Readable s.external a n) : Readable z.external a n := by rw [store]; exact h
  have write {a n} (h : Writable Img.code s.external a n) : Writable Img.code z.external a n := by rw [store]; exact h
  have file {a : BitVec 64} {kind} (rep : FileRep s.external a kind) (low : a.toNat+Musl.Stdio.fileBytes≤0x419000) :
      FileRep z.external a kind := by
    apply rep.ofFields view
    intro off bits within
    apply words
    have small : off < 2^64 := by omega
    have addr : a.toNat+off < 2^64 := by omega
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt addr]
    omega
  have src : Llama2c.pipeBytes z l.ports.source = Llama2c.pipeBytes s l.ports.source := by
    unfold Llama2c.pipeBytes; rw [store]; rfl
  have head := (words 0x4177c0 64 (by decide)).trans empty
  refine ⟨file before.staticIn (by decide),file before.staticOut (by decide),file before.staticErr (by decide),
    ?_,⟨read before.threads.1,(words _ _ (by decide)).trans before.threads.2⟩,
    ⟨read before.locks.1,(words _ _ (by decide)).trans before.locks.2⟩,
    ⟨read before.listLock.1,(words _ _ (by decide)).trans before.listLock.2⟩,
    ⟨read before.listHead.1,write before.listHead.2⟩,?_,?_,?_,pipeFrameBacking before.endpoints store,
    cutChargeBacking before.budget store ?_,head,(before.imageOfStaticWords view words).1,
    (before.imageOfStaticWords view words).2⟩
  · intro pair member
    obtain ⟨rd,value⟩ := before.references pair member
    exact ⟨read rd,(words _ _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans value⟩
  · refine ⟨[],head,?_⟩
    simp
  · rw [src]; exact before.input
  · intro eof
    have seen := words (stdin+0) 32 (by decide)
    have eof' : field s.external stdin 0 32 &&& 16 ≠ 0 := by
      change memLoad z.external (stdin+0) 32 &&& 16 ≠ 0 at eof
      rwa [seen] at eof
    obtain ⟨closed,cursor⟩ := before.eof eof'
    exact ⟨src.trans closed,(words (stdin+8) 64 (by decide)).trans
      (cursor.trans (words (stdin+16) 64 (by decide)).symm)⟩
  · intro f hf off ho
    apply words
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ho
    rcases hf with rfl|rfl <;> rcases ho with rfl|rfl <;> decide

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
