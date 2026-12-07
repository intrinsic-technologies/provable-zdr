import ProvableZdr.Llama2c.Musl.Stdio.FopenSpec
import ProvableZdr.Mallocng.AllocMeta.Frame

/-!
# Heap facts across a kernel step that keeps memory

`SameMem k k'`: the current address space, the backing store and the file system are `k`'s.
Every memory fact the heap's precondition reads (`HeapInv`, `ErrnoOk`, `AuxvIn`, `AllInjective`,
readability, loads) then holds at `k'` as at `k`; `HeapSys` also needs `CallsReady` and the current
process (`SameMem.heapSys`).

`fopen`'s `open` reply (`Fopen.Reply`: a phase change, `OpenEntry.Returned`, a phase change) is
such a step, and keeps `CallsReady` and the current process (`reply`).
-/

namespace ProvableZdr.Llama2c.Calls
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

structure SameMem (k k' : KernelData) : Prop where
  space : k'.currentSpace? = k.currentSpace?
  backing : k'.backing = k.backing
  files : k'.fileSystem = k.fileSystem

namespace SameMem
variable {k k' : KernelData}

theorem refl (k : KernelData) : SameMem k k := ⟨rfl, rfl, rfl⟩

theorem trans {k'' : KernelData} (h : SameMem k k') (h' : SameMem k' k'') : SameMem k k'' :=
  ⟨h'.space.trans h.space, h'.backing.trans h.backing, h'.files.trans h.files⟩

theorem mspace (h : SameMem k k') : Memory.space k' = Memory.space k := congrArg (·.getD {}) h.space

theorem load (h : SameMem k k') (a : BitVec 64) (n : Nat) : memLoad k' a n = memLoad k a n :=
  Musl.memLoad_of_memory h.space h.backing a n

theorem readable (h : SameMem k k') {a : BitVec 64} {n : Nat} (r : Readable k a n) : Readable k' a n :=
  ⟨r.1, Accessible.of_space' h.mspace r.2⟩

theorem writable (h : SameMem k k') {cm : X86.UserProcess.CodeMap} {a : BitVec 64} {n : Nat} (w : Writable cm k a n) :
    Writable cm k' a n :=
  ⟨w.1, Accessible.of_space' h.mspace w.2.1, fun x hx => Apart.of_space' h.mspace (w.2.2 x hx)⟩

theorem apart (h : SameMem k k') {a b : BitVec 64} {n l : Nat} (p : Apart k a n b l) : Apart k' a n b l :=
  Apart.of_space' h.mspace p

theorem injective (h : SameMem k k') (i : AllInjective k) : AllInjective k' := i.of_space h.mspace

theorem heapMem (h : SameMem k k') {E H} (hm : Mallocng.HeapMem E k H) : Mallocng.HeapMem E k' H :=
  ⟨fun f hf => ⟨h.readable (hm.fields f hf).1, (h.load _ _).trans (hm.fields f hf).2⟩,
    fun r hr rw => ⟨h.readable (hm.rw r hr rw).1, h.writable (hm.rw r hr rw).2⟩,
    ⟨h.readable hm.ctxRW.1, h.writable hm.ctxRW.2⟩⟩

theorem heapData (h : SameMem k k') {E H} (hd : Mallocng.HeapData E k H) : Mallocng.HeapData E k' H := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h.mspace]; exact hd.budget
  · intro r hr x lo hi p off loc; rw [h.files]; rw [h.mspace] at loc; exact hd.noFile r hr x lo hi p off loc
  · intro r hr x lo hi; rw [h.mspace]; exact hd.regionsAnon r hr x lo hi
  · intro x hx; rw [h.mspace]; exact hd.foreignMapped x hx
  · intro sp hs; rw [h.space] at hs; exact hd.brk sp hs

theorem heapInv (h : SameMem k k') {E H} (hi : Mallocng.HeapInv E k H) : Mallocng.HeapInv E k' H :=
  ⟨hi.1, h.heapMem hi.2.1, h.heapData hi.2.2⟩

theorem errnoOk (h : SameMem k k') {E tp} (e : Mallocng.ErrnoOk E k tp) : Mallocng.ErrnoOk E k' tp :=
  ⟨h.readable e.1, (h.load _ _).trans e.2.1, h.readable e.2.2.1, h.writable e.2.2.2⟩

theorem auxvIn (h : SameMem k k') {w} (a : Mallocng.AuxvIn w k) : Mallocng.AuxvIn w k' := by
  obtain ⟨rd, d, aux, len, at_, d2, rnd⟩ := a
  have e := h.load Mallocng.libcAuxvAddr 64
  refine ⟨h.readable rd, d, aux, len, ?_, by rw [e]; exact d2, fun x hx h25 => ⟨h.readable (rnd x hx h25).1, (rnd x hx h25).2⟩⟩
  rw [e]
  obtain ⟨r1, r2, r3⟩ := at_
  exact ⟨h.readable r1, fun i hi => ⟨(r2 i hi).1, (r2 i hi).2.1, (r2 i hi).2.2.1, (h.load _ _).trans (r2 i hi).2.2.2.1,
    (h.load _ _).trans (r2 i hi).2.2.2.2⟩, (h.load _ _).trans r3⟩

theorem heapSys (h : SameMem k k') (hs : Mallocng.HeapSys k) (ready : Musl.CallsReady k')
    (proc : k'.currentProcess? = k.currentProcess?) : Mallocng.HeapSys k' := by
  refine ⟨ready, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [h.space]; exact hs.space
  · intro p hp; rw [h.backing]; rw [h.files] at hp; exact hs.allocated.files p hp
  · intro x p off loc; rw [h.backing]; rw [h.mspace] at loc; exact hs.allocated.mapped x p off loc
  · intro x mp p at_ wr b; rw [h.files]; rw [h.mspace] at at_; exact hs.files x mp p at_ wr b
  · rw [proc]; exact hs.process

end SameMem

/-- A phase change keeps memory, readiness and the current process. -/
theorem phaseSame {k k' : KernelData} {t : Tid} (p : PhaseChanged k k' t) (cur : k.current = some t) :
    SameMem k k' ∧ (Musl.CallsReady k → Musl.CallsReady k') ∧ k'.currentProcess? = k.currentProcess? := by
  have mem := p.memory cur
  refine ⟨⟨mem.1, mem.2, ?_⟩, Musl.CallsReady.phase p, ?_⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := p; rfl
  · obtain ⟨task, phase, found, _, _, rfl⟩ := p
    have old : k.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
    have updated : (k.setTask t {task with phase}).currentTask? = some {task with phase} := by
      simp [KernelData.currentTask?, cur, task?_setTask]
    rw [KernelData.currentProcess?, updated, KernelData.currentProcess?, old]; rfl

/-- `open`'s kernel result keeps memory, readiness and the current process. -/
theorem returnedSame {k dst : KernelData} {token ckpt tok v} (r : OpenEntry.Returned k token ckpt tok v dst) :
    SameMem k dst ∧ (Musl.CallsReady k → Musl.CallsReady dst) ∧ dst.currentProcess? = k.currentProcess? := by
  rcases r with ⟨_, _, rfl⟩ | ⟨_, _, _, task, _, rfl⟩
  · exact ⟨SameMem.refl _, id, rfl⟩
  · refine ⟨⟨rfl, rfl, rfl⟩, fun ready => ⟨ready.quiet, ⟨?_, ready.kvm.vms⟩, ready.noHandler⟩, rfl⟩
    intro id description found o
    change (k.openFiles.openFiles.insert k.freshOpenFile (OpenLookup.releaseFile _)).get? id = some description at found
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; intro e; cases e
    · exact ready.kvm.files id description found o

/-- **`fopen`'s `open` reply** keeps memory, readiness and the current process. -/
theorem reply {a : Fopen.Context} {tid e raw m} (r : Fopen.Reply a tid e raw m)
    (cur : (Fopen.input a.caller).current = some tid) :
    SameMem (Fopen.input a.caller) m ∧ (Musl.CallsReady (Fopen.input a.caller) → Musl.CallsReady m) ∧
      m.currentProcess? = (Fopen.input a.caller).currentProcess? := by
  obtain ⟨k, ret, last⟩ := r.result
  have s1 := phaseSame r.before cur
  have s2 := returnedSame ret
  have curK : k.current = some tid := (Fopen.memory ret).1.trans r.current
  have s3 := phaseSame last curK
  exact ⟨(s1.1.trans s2.1).trans s3.1, fun h => s3.2.1 (s2.2.1 (s1.2.1 h)),
    s3.2.2.trans (s2.2.2.trans s1.2.2)⟩

end ProvableZdr.Llama2c.Calls
