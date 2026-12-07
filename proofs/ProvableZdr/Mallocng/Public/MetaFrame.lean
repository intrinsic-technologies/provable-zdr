import ProvableZdr.Mallocng.Public.MetaCallerReturn

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Range NumDisjoint)
open ProvableZdr.Llama2c.StackWords (slot)

/-- Surviving part of the malloc frame above the meta callee's stack.
Offsets count downward from the original public entry RSP. -/
structure MetaReturnView (c : HeapCall) (before after : KernelData) (J : HeapState) (sc : Nat) (offset : Nat := 176) : Prop where
  memory : MemoryState c after J
  caller : SlotCaller c after J sc
  load : ∀ {k n : Nat}, k≤offset → n/8≤k+8 →
    memLoad after (c.call.rsp-BitVec.ofNat 64 k) n=memLoad before (c.call.rsp-BitVec.ofNat 64 k) n

theorem meta_return_view_at {c d o J sc offset} (hp : HeapPre c c.call.args c.call.mem)
    (env : d.E=c.E) (tp : d.tp=c.tp) (keep : d.keep=metaKeep c)
    (sp : d.call.rsp=c.call.rsp-BitVec.ofNat 64 offset) (lower : 60≤offset) (fits : offset+amDepth≤stackScratch)
    (mem : MemoryState c d.call.mem d.H) (caller : SlotCaller c d.call.mem d.H sc)
    (am : AmPost d o J) (postFrame : MetaCallerFrame d o J) :
    MetaReturnView c d.call.mem o.store J sc offset := by
  have base : CallerMemory c d.call.mem d.H :=
    ⟨mem,caller.read,caller.write,caller.stackRegions,caller.tlsRegions,caller.errnoRegions⟩
  obtain ⟨now,load⟩ := caller_meta_return offset (by omega) fits hp env tp keep sp base am postFrame
  exact ⟨now.toMemoryState,⟨(load (k:=60) (n:=32) lower (by decide)).trans caller.savedClass,
    now.read,now.write,now.stackRegions,now.tlsRegions,now.errnoRegions⟩,load⟩

theorem meta_return_view {c d o J sc} (hp : HeapPre c c.call.args c.call.mem)
    (env : d.E=c.E) (tp : d.tp=c.tp) (keep : d.keep=metaKeep c)
    (sp : d.call.rsp=c.call.rsp-176) (regions : d.H.regions=c.H.regions)
    (mem : MemoryState c d.call.mem d.H) (caller : SlotCaller c d.call.mem d.H sc)
    (am : AmPost d o J) (postFrame : MetaCallerFrame d o J) :
    MetaReturnView c d.call.mem o.store J sc :=
  meta_return_view_at hp env tp keep sp (by decide) (by decide) mem caller am postFrame

end ProvableZdr.Mallocng.Malloc.Public
