import ProvableZdr.Llama2c.Main.Cleanup.UnmapNative
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteForms.Shared
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.FreeSymbols
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureWalk
import ProvableZdr.Linux.Decode

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer.Unmap
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Img

private def count : Sym → Nat
  | "__munmap" => 5 | "__vm_wait" => 1 | "__syscall_ret" => 4 | "__errno_location" => 1 | _ => 0

def NoSite (pc : BitVec 64) := pc≠0x40639d ∧ pc≠0x406040 ∧ pc≠0x406127 ∧ pc≠0x401040 ∧ pc≠0x4012ad
private instance (pc : BitVec 64) : Decidable (NoSite pc) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

private structure Checked (f : Sym) (e : Entry KernelData) : Prop where
  blocks : ∀ b body, e.func.blocks b=some body → ClosureCertificate.targets count f body=true
  pcs : ∀ i, NoSite (e.place.pc e.fn.code i)

private def addresses (e : Entry KernelData) :=
  (0::Linux.Decode.tableVals e.fn.code.offsets).all fun off => decide (NoSite (e.place.base+BitVec.ofNat 64 off))

private theorem atIndex {e} (h : addresses e=true) (i : Nat) : NoSite (e.place.pc e.fn.code i) :=
  of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets i)))

local macro "certify_wrapper" sym:str fn:ident place:ident count_:num past:ident found:ident : tactic => `(tactic|
  (have lookup : image.entry $sym=some ⟨$fn,$place⟩ := rfl
   cases Option.some.inj (lookup.symm.trans $found)
   refine ⟨?_,atIndex (by decide +kernel)⟩
   intro b body hit
   have small : b<$count_ := by
     apply Nat.lt_of_not_ge
     intro big
     have absurd_ := (show _ = none from $past $place b big).symm.trans hit
     cases absurd_
   have table_ : ∀ j : Fin $count_, ((Entry.func (⟨$fn,$place⟩ : Entry KernelData)).blocks j.val).all
       (ClosureCertificate.targets count $sym) = true := by decide +kernel
   simpa only [hit,Option.all_some] using table_ ⟨b,small⟩))

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private theorem checked {f : Sym} {e} (mem : 0<count f) (found : image.entry f=some e) : Checked f e := by
  unfold count at mem
  split at mem
  · certify_wrapper "__munmap" Fn.__munmap.fn place___munmap 5 Fn.__munmap.blocks_past found
  · certify_wrapper "__vm_wait" Fn.__vm_wait.fn place___vm_wait 1 Fn.__vm_wait.blocks_past found
  · certify_wrapper "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret 4 Fn.__syscall_ret.blocks_past found
  · certify_wrapper "__errno_location" Fn.__errno_location.fn place___errno_location 1 Fn.__errno_location.blocks_past found
  · contradiction

def graph : ClosureCertificate where
  count := count
  userPC _ := NoSite
  blocks mem found := (checked mem found).blocks
  addresses mem found := (checked mem found).pcs

theorem writes : BuildTokenizerSampler.ClosureWrites graph := by
  intro f e mem found
  apply BuildTokenizerSampler.WriteForms.sharedWrites _ found
  change 0<count f at mem
  unfold count at mem
  split at mem <;> first | decide | contradiction

theorem symbols {f} (mem : graph.Member f) : Observe.Symbol f := by
  change 0<count f at mem
  unfold count at mem
  split at mem
  · exact Observe.symbolMunmap
  · exact Observe.symbolVmWait
  · exact Observe.symbolSyscallRet
  · exact Observe.symbolErrnoLocation
  · contradiction

theorem NoSite.facts {l now x} (state : atPrefix l now=x) (h : NoSite x.RIP) :
    publicRequest x x.RIP=none ∧ SiteFacts l now := by
  obtain ⟨mal,cal,free,exit_,_⟩ := h
  refine ⟨by unfold publicRequest; rw [ite_eq_right mal,ite_eq_right cal,ite_eq_right free],?_,?_⟩
  · rintro _ pc (rfl|rfl)
    · exact (mal (state ▸ pc.rip)).elim
    · exact (cal (state ▸ pc.rip)).elim
  · intro pc; exact (exit_ (state ▸ pc.rip)).elim

theorem interiorPC {l entry x stack t a args x'}
    (e : Thread.enterFn image "__munmap" args x.machine.external stack=some t)
    (run : Running x l.tid t) (walk : Walked l entry x stack)
    (inside : AllocatorInterior l instrs entry x stack a x') :
    graph.Location l.tid stack x' ∧ NoSite x'.machine.RIP := by
  have root : graph.InFunction stack t := by
    obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some e
    exact ⟨show graph.Member "__munmap" from by decide,.root⟩
  obtain ⟨loc,addr⟩ := ClosureCertificate.ofWalk walk run root inside
  refine ⟨loc,?_⟩
  cases loc with
  | user active _ => exact inside.physical.2 ▸ addr active
  | pending _ _ _ atKernel => rw [atKernel]; decide

end ProvableZdr.Llama2c.Main.Cleanup.Transformer.Unmap
