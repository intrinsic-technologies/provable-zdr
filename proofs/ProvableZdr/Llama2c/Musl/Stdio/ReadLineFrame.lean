import ProvableZdr.Llama2c.Musl.Stdio.ReadLineCall

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadLine
open X86 X86Proofs X86Proofs.CFG LinuxUser LinuxUserProofs LinuxUserProofs.VM

def userWrites (c : Call) : List Range :=
  [(c.rsp-64,8),(word c.args 7+8,16),(word c.args 7+8,8),(ReadReply.lastByte c,1)]

def writes (a : Activation) : List Range :=
  StackWords.ranges a.caller (ReadRequest.spills a.caller buffer) ++
    (buffer,a.bytes.length) :: userWrites a.caller

theorem filledFrame (c : Call) (v : Regs) (m : KernelData) (ending : Ptr)
    (sp : word v 4 = c.rsp-56) :
    KeptBytes m (ReadReply.filled c (ReadReply.spilled true v m) buffer ending) (userWrites c) := by
  let stage := ReadReply.spilled true v m
  let pair := memStore stage (word c.args 7+8) (ending ++ buffer)
  let taken := memStore pair (word c.args 7+8) (buffer+1)
  have link : KeptBytes m stage [(word v 4-8,8)] := KeptBytes.store m _ _
  have first := KeptBytes.store stage (word c.args 7+8) (ending ++ buffer)
  have second := KeptBytes.store pair (word c.args 7+8) (buffer+1)
  have last := KeptBytes.store taken (ReadReply.lastByte c) (memLoad stage buffer 8)
  have frame := ((link.trans first).trans second).trans last
  have addr : word v 4-8 = c.rsp-64 := by rw [sp]; bv_omega
  rw [addr] at frame
  exact frame

structure Frame (a : Activation) (m : KernelData) : Prop where
  space : Memory.space m = Memory.space a.caller.mem
  table : m.currentFileTable? = a.caller.mem.currentFileTable?
  opened : m.openFiles = a.caller.mem.openFiles
  load : ∀ p bits, p.toNat+bits/8 ≤ Memory.userLimit →
    (∀ r ∈ writes a, Apart a.caller.mem p (bits/8) r.1 r.2) → memLoad m p bits = memLoad a.caller.mem p bits

theorem Post.frame {a o rs} (h : Post a o rs) (ready : Ready a) : Frame a o.store := by
  obtain ⟨_,_,_,_,_,_,_,_,before,tid,m,b,v,_,_,t,sp,store⟩ := h
  have fits : a.bytes.length ≤ 1024 := by simpa [Activation.bytes] using ready.fits
  let c := a.caller
  have scratch := ReadRequest.frame c buffer
  have past := t.entered.current.symm.trans t.current
  have incoming := t.entered.memory past
  have outgoing := t.returned.memory t.current
  have top : buffer.toNat + 1024 ≤ Memory.userLimit := by decide
  have lowCopy := Nat.le_trans (Nat.add_le_add_left fits buffer.toNat) top
  have copied := copyFrame (k := before.external) (p := buffer) t.window.selected
    lowCopy (Nat.le_refl _) t.copied
  have users := filledFrame c v m (buffer+BitVec.ofNat 64 a.bytes.length) sp
  have endSpace : Memory.space m = Memory.space c.mem := (congrArg (·.getD {}) outgoing.1).trans
    ((congrArg (·.getD {}) incoming.1).trans scratch.space)
  rw [store]
  refine ⟨users.space.trans endSpace,?_,?_,?_⟩
  · obtain ⟨b₁,e⟩ := scratch.eq
    obtain ⟨b₂,f⟩ := users.eq
    rw [f]
    change m.currentFileTable? = _
    have after := Close.phase_table t.returned t.current
    have before := Close.phase_table t.entered past
    apply after.trans (before.trans ?_)
    change (ReadRequest.prepared c buffer).currentFileTable? = _
    rw [e]; rfl
  · obtain ⟨_,e⟩ := scratch.eq
    obtain ⟨_,f⟩ := users.eq
    rw [f]
    have after := congrArg KernelData.openFiles t.returned.eq_tasks
    have before := congrArg KernelData.openFiles t.entered.eq_tasks
    change m.openFiles = _
    apply after.trans (before.trans ?_)
    change (ReadRequest.prepared c buffer).openFiles = _
    rw [e]
  · intro p bits low away
    have final := users.load low (fun r hr => Apart.of_space' endSpace (away r
      (List.mem_append_right _ (List.mem_cons_of_mem _ hr))))
    have inside := away (buffer,a.bytes.length) (List.mem_append_right _ List.mem_cons_self)
    have view := (congrArg (·.getD {}) incoming.1).trans scratch.space
    have copiedLoad := copied.load low (fun r hr => by
      obtain rfl := List.mem_singleton.mp hr; exact Apart.of_space' view inside)
    exact final.trans ((Musl.memLoad_of_memory outgoing.1 outgoing.2 p bits).trans
      (copiedLoad.trans ((Musl.memLoad_of_memory incoming.1 incoming.2 p bits).trans
        (scratch.load low (fun r hr => away r (List.mem_append_left _ hr))))))

set_option maxRecDepth 8192 in
/-- The public refill caller keeps its result byte outside stdin's backing
buffer. Every remaining byte in the new FILE window then reads back as the
corresponding byte of the original prompt, including its terminating LF. -/
theorem Post.buffered {a o rs} (h : Post a o rs) (ready : Ready a)
    (apart : Apart a.caller.mem buffer 1024 (ReadReply.lastByte a.caller) 1) :
    ∀ i (hi : i < a.bytes.length), memLoad o.store (buffer+BitVec.ofNat 64 i) 8 = a.bytes[i].toBitVec := by
  obtain ⟨_,_,_,_,_,_,_,_,before,tid,m,b,v,_,_,t,sp,store⟩ := h
  have fits : a.bytes.length ≤ 1024 := by simpa [Activation.bytes] using ready.fits
  have original := ReadRequest.frame a.caller buffer
  have entered := t.entered.memory (t.entered.current.symm.trans t.current)
  have left := t.returned.memory t.current
  have view : Memory.space m = Memory.space a.caller.mem :=
    (congrArg (·.getD {}) left.1).trans ((congrArg (·.getD {}) entered.1).trans original.space)
  have stores := filledFrame a.caller v m (buffer+BitVec.ofNat 64 a.bytes.length) sp
  intro i hi
  let p := buffer+BitVec.ofNat 64 i
  have atByte : p.toNat = buffer.toNat+i := toNat_add_ofNat (n := 1024) (by decide) (by omega)
  have low : buffer.toNat + 1024 ≤ Memory.userLimit := by decide
  have sub {q n} (h : Apart a.caller.mem buffer 1024 q n) : Apart a.caller.mem p 1 q n :=
    (h.symm.sub low (by rw [atByte]; omega) (by rw [atByte]; omega)).symm
  have file := ready.input.file
  have retained : ∀ r ∈ userWrites a.caller, Apart a.caller.mem p 1 r.1 r.2 := by
    intro r hr
    simp only [userWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact sub (ready.layout.bufferStack 8).symm
    · exact file.apartFrame (sub ready.layout.bufferFile) 8 16 (by decide) (by decide)
    · exact file.apartFrame (sub ready.layout.bufferFile) 8 8 (by decide) (by decide)
    · exact sub apart
  change memLoad o.store p 8 = _
  rw [store,stores.load (by rw [atByte]; omega : p.toNat+8/8 ≤ Memory.userLimit)
    (fun r hr => Apart.of_space' view (retained r hr)),Musl.memLoad_of_memory left.1 left.2]
  rw [show memLoad (({before.external with backing := b} : KernelData).modifyTty a.id (fun _ => a.next)) p 8 =
      (memByte (({before.external with backing := b} : KernelData).modifyTty a.id (fun _ => a.next)) p).toBitVec by simp [memLoad],
    memByte_kernel _ _ (by rw [atByte]; omega)]
  change (Memory.byte (Memory.space before.external) b p.toNat).toBitVec = _
  rw [show Memory.space before.external = a.space from congrArg (·.getD {}) t.window.selected,atByte]
  exact congrArg UInt8.toBitVec (t.window.contents fits t.copied i hi)

end ProvableZdr.Llama2c.Musl.Stdio.ReadLine
