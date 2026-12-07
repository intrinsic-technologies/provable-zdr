import ProvableZdr.Mallocng.Reply
import ProvableZdr.Llama2c.Musl.Mman.Mmap

/-! Recover the heap trace from the actual arguments and kernel frame in a wrapper post. -/

namespace ProvableZdr.Mallocng

open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Syscalls.Memory ProvableZdr.Llama2c ProvableZdr.Llama2c.Musl.Mman

/-- The register arguments to musl's mmap wrapper at a heap call site. -/
structure HeapMmapSite (u : Regs) : Prop where
  prot : (mmapArgs u).protection = 0 ∨ (mmapArgs u).protection = 3
  flags : Basic.Space.AnonFlags (mmapArgs u).flags
  fd : (mmapArgs u).descriptor = -1
  offset : (mmapArgs u).offset = 0

/-- Group and large allocations issue private, anonymous, read-write mappings. -/
theorem HeapMmapSite.rwPrivate {u length} (args : mmapArgs u = ⟨0, length, 3, 0x22, -1, 0⟩) :
    HeapMmapSite u := by
  constructor <;> rw [args]
  · exact .inr rfl
  · exact .inl rfl

theorem HeapMmapSite.args {u a} (h : HeapMmapSite u) (raw : MmapRaw u a) : HeapMmapArgs a := by
  have prot : a.arg3 = (mmapArgs u).protection := congrArg Mmap.Arguments.protection raw
  have flags : a.arg4 = (mmapArgs u).flags := congrArg Mmap.Arguments.flags raw
  have fd : a.arg5 = (mmapArgs u).descriptor := congrArg Mmap.Arguments.descriptor raw
  have off : a.arg6 = (mmapArgs u).offset := congrArg Mmap.Arguments.offset raw
  exact ⟨prot ▸ h.prot, flags ▸ h.flags, fd.trans h.fd, off.trans h.offset⟩

/-- Both wrapper exits are covered, including rejection before the raw syscall. -/
theorem HeapMmapSite.replies {c : Call} {o rs} (site : HeapMmapSite c.args)
    (post : mmapSpec.post c o rs) : ∀ r ∈ rs, HeapReply c.mem.current r := by
  rcases post with ⟨t, s, d, value, k, _, rfl, kept, ⟨a, raw, made, out⟩, _⟩ | ⟨rfl, _⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨kept.current, value, k, .inr (.inl ⟨a, site.args raw, made, out⟩)⟩
  · simp

/-- Use the selected-task frame and raw call supplied by musl's munmap wrapper. -/
theorem HeapReply.of_munmap {m : KernelData} {s : KernelState} {d tid writes args value k}
    (kept : Musl.CallsKeptApart m s.external tid id writes)
    (call : Musl.CallReplied s d Munmap.number args value k) : HeapReply m.current (s, d) := by
  obtain ⟨a, _, made, out⟩ := call
  exact ⟨kept.current, value, k, .inr (.inr (.inr ⟨a, trivial, made, out⟩))⟩

end ProvableZdr.Mallocng
