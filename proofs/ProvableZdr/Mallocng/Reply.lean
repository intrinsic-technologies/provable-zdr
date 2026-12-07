import ProvableZdr.Llama2c.Basic.Space.Success
import LinuxUserProofs.Musl.SyscallCp

/-! The allocator's four syscall replies, including the task and raw register
arguments checked by the frozen claim. -/

namespace ProvableZdr.Mallocng

open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Syscalls.Memory

/-- The syscall families used by mallocng, including its anonymous mappings. -/
def HeapCallShape (r : KernelState × Decision) : Prop :=
  ∃ value k, Musl.CallReplied r.1 r.2 Brk.number (fun _ => True) value k ∨
    Musl.CallReplied r.1 r.2 Mmap.number (fun a => ProvableZdr.Llama2c.Basic.Space.AnonFlags a.arg4) value k ∨
    Musl.CallReplied r.1 r.2 Mprotect.number (fun _ => True) value k ∨
    Musl.CallReplied r.1 r.2 Munmap.number (fun _ => True) value k

def HeapMmapArgs (a : Syscalls.RawArguments) : Prop :=
  (a.arg3 = 0 ∨ a.arg3 = 3) ∧ ProvableZdr.Llama2c.Basic.Space.AnonFlags a.arg4 ∧ a.arg5 = -1 ∧ a.arg6 = 0

/-- The raw mprotect target is one aligned, privately backed anonymous page
    in the selected task's address space at the pending syscall. -/
structure HeapProtectPage (k : KernelData) (a : Syscalls.RawArguments) : Prop where
  protection : a.arg3 = 3
  length : a.arg2 = 4096
  aligned : a.arg1.toNat % 4096 = 0
  low : a.arg1.toNat + 4096 ≤ Memory.userLimit
  mapped : ∀ i < 4096, ∃ mp, (Memory.space k).mappingAt? (a.arg1.toNat + i) = some mp ∧
    (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous
  /-- The backing of every byte in the requested interval is separate from inode pages,
      including while its mapping is still read-only. -/
  noFile : ∀ x, a.arg1.toNat ≤ x → x < a.arg1.toNat + a.arg2.toNat →
    ∀ mp q, (Memory.space k).mappingAt? x = some mp → mp.backing = some q → q ∉ k.fileSystem.pages

/-- The task selected at entry remains selected for this reply. The completed
system call and its raw arguments are those of a frozen allocator site. -/
structure HeapReply (entry : Option Tid) (r : KernelState × Decision) : Prop where
  current : r.1.external.current = entry
  returnedAtSite : ∃ value k, Musl.CallReplied r.1 r.2 Brk.number (fun _ => True) value k ∨
    Musl.CallReplied r.1 r.2 Mmap.number HeapMmapArgs value k ∨
    Musl.CallReplied r.1 r.2 Mprotect.number (HeapProtectPage r.1.external) value k ∨
    Musl.CallReplied r.1 r.2 Munmap.number (fun _ => True) value k

/-- The original reply view, erasing the anonymous reserve-page evidence. -/
theorem HeapReply.returned {entry r} (self : HeapReply entry r) :
    ∃ value k, Musl.CallReplied r.1 r.2 Brk.number (fun _ => True) value k ∨
    Musl.CallReplied r.1 r.2 Mmap.number HeapMmapArgs value k ∨
    Musl.CallReplied r.1 r.2 Mprotect.number (fun a => a.arg3 = 3) value k ∨
    Musl.CallReplied r.1 r.2 Munmap.number (fun _ => True) value k := by
  obtain ⟨v,k,b | m | p | u⟩ := self.returnedAtSite
  · exact ⟨v,k,.inl b⟩
  · exact ⟨v,k,.inr (.inl m)⟩
  · obtain ⟨a,page,made,out⟩ := p
    exact ⟨v,k,.inr (.inr (.inl ⟨a,page.protection,made,out⟩))⟩
  · exact ⟨v,k,.inr (.inr (.inr u))⟩

theorem HeapReply.shape {entry r} (h : HeapReply entry r) : HeapCallShape r := by
  obtain ⟨v, k, brk | mmap | protect | unmap⟩ := h.returned
  · exact ⟨v, k, .inl brk⟩
  · obtain ⟨a, args, made, out⟩ := mmap
    exact ⟨v, k, .inr (.inl ⟨a, args.2.1, made, out⟩)⟩
  · obtain ⟨a, _, made, out⟩ := protect
    exact ⟨v, k, .inr (.inr (.inl ⟨a, trivial, made, out⟩))⟩
  · exact ⟨v, k, .inr (.inr (.inr unmap))⟩

/-- Coverage of the concrete replies of this invocation by a consumer's rule. -/
def HeapRuleAt (entry : Option Tid) (Rule : KernelState × Decision → Prop) : Prop :=
  ∀ r, HeapReply entry r → Rule r

theorem HeapRuleAt.of_shape {entry Rule} (cover : ∀ r, HeapCallShape r → Rule r) :
    HeapRuleAt entry Rule := fun r h => cover r h.shape

/-- The public trace records the concrete reply guarantee independently of the
rule that this particular caller consumes. -/
structure HeapTrace (entry : Option Tid) (Rule : KernelState × Decision → Prop)
    (rs : List (KernelState × Decision)) : Prop where
  replies : ∀ r ∈ rs, HeapReply entry r
  allowed : ∀ r ∈ rs, Rule r

theorem HeapTrace.of_replies {entry Rule rs} (cover : HeapRuleAt entry Rule)
    (replies : ∀ r ∈ rs, HeapReply entry r) : HeapTrace entry Rule rs :=
  ⟨replies, fun r hr => cover r (replies r hr)⟩

theorem HeapTrace.of_shapeRule {entry Rule rs} (cover : ∀ r, HeapCallShape r → Rule r)
    (replies : ∀ r ∈ rs, HeapReply entry r) : HeapTrace entry Rule rs :=
  .of_replies (.of_shape cover) replies

end ProvableZdr.Mallocng
