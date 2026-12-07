import ProvableZdr.Llama2c.Main.Cleanup.UnmapGraph
import ProvableZdr.Llama2c.Main.Cleanup.TransformerBlocks
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Decode

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Img
open Unmap (NoSite)
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def count : Sym → Nat
  | "close" => 4
  | "__aio_close" => 1
  | "__syscall_cp" => 1
  | "__syscall_cp_c" => 3
  | "__syscall_ret" => 4
  | "__errno_location" => 1
  | _ => 0

private instance (pc : BitVec 64) : Decidable (NoSite pc) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))
private structure Checked (f : Sym) (e : Entry KernelData) : Prop where
  blocks : ∀ b body, e.func.blocks b=some body → ClosureCertificate.targets count f body=true
  decodes : Observe.table e=true
  ordinary : ∀ i, Observe.requirement (e.place.pc e.fn.code i)=.ordinary
  pcs : ∀ i, NoSite (e.place.pc e.fn.code i)

private def addresses (e : Entry KernelData) :=
  (0::Linux.Decode.tableVals e.fn.code.offsets).all fun off => decide (NoSite (e.place.base+BitVec.ofNat 64 off))

private theorem atIndex {e} (h : addresses e=true) (i : Nat) : NoSite (e.place.pc e.fn.code i) :=
  of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets i)))


private def ordinary (e : Entry KernelData) :=
  (0::Linux.Decode.tableVals e.fn.code.offsets).all fun off => decide (Observe.requirement (e.place.base+BitVec.ofNat 64 off)=.ordinary)
private theorem ordinaryAt {e} (h : ordinary e=true) (i : Nat) : Observe.requirement (e.place.pc e.fn.code i)=.ordinary :=
  of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets i)))

private theorem d0 : Observe.table ⟨Fn.close.fn,place_close⟩=true := by check_decodes
private theorem d1 : Observe.table ⟨Fn.__aio_close.fn,place___aio_close⟩=true := by check_decodes
private theorem d2 : Observe.table ⟨Fn.__syscall_cp.fn,place___syscall_cp⟩=true := by check_decodes
private theorem d3 : Observe.table ⟨Fn.__syscall_cp_c.fn,place___syscall_cp_c⟩=true := by check_decodes
private theorem d4 : Observe.table ⟨Fn.__syscall_ret.fn,place___syscall_ret⟩=true := Observe.decodeSyscallRet
private theorem d5 : Observe.table ⟨Fn.__errno_location.fn,place___errno_location⟩=true := Observe.decodeErrnoLocation

local macro "certify_wrapper" sym:str fn:ident place:ident count_:num past:ident decode:ident found:ident : tactic => `(tactic|
  (have lookup : image.entry $sym=some ⟨$fn,$place⟩ := rfl
   cases Option.some.inj (lookup.symm.trans $found)
   refine ⟨?_,$decode,ordinaryAt (by decide +kernel),atIndex (by decide +kernel)⟩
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
  · certify_wrapper "close" Fn.close.fn place_close 4 Fn.close.blocks_past d0 found
  · certify_wrapper "__aio_close" Fn.__aio_close.fn place___aio_close 1 Fn.__aio_close.blocks_past d1 found
  · certify_wrapper "__syscall_cp" Fn.__syscall_cp.fn place___syscall_cp 1 Fn.__syscall_cp.blocks_past d2 found
  · certify_wrapper "__syscall_cp_c" Fn.__syscall_cp_c.fn place___syscall_cp_c 3 Fn.__syscall_cp_c.blocks_past d3 found
  · certify_wrapper "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret 4 Fn.__syscall_ret.blocks_past d4 found
  · certify_wrapper "__errno_location" Fn.__errno_location.fn place___errno_location 1 Fn.__errno_location.blocks_past d5 found
  · contradiction

def graph : ClosureCertificate where
  count := count
  userPC _ := NoSite
  blocks mem found := (checked mem found).blocks
  addresses mem found := (checked mem found).pcs


open BuildTokenizerSampler BuildTokenizerSampler.WriteForms BuildTokenizerSampler.WriteCheck

certify_file_blocks close 4 as writes0
private theorem aioWrites (π : Placement) : BodyKeeps (Fn.__aio_close.b0 π) := by
  unfold Fn.__aio_close.b0
  check_file_body LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.b0
theorem writes1 : ∀ b body, (Fn.__aio_close.ir place___aio_close).blocks b=some body → BodyKeeps body :=
  tableNode _ _ _ (aioWrites _) tableNil tableNil
certify_file_blocks __syscall_cp 1 as writes2
certify_file_blocks __syscall_cp_c 3 as writes3

theorem writes : ClosureWrites graph := by
  intro f e member found
  change 0<count f at member
  unfold count at member
  split at member
  · registered_write found "close" Fn.close.fn place_close writes0
  · registered_write found "__aio_close" Fn.__aio_close.fn place___aio_close writes1
  · registered_write found "__syscall_cp" Fn.__syscall_cp.fn place___syscall_cp writes2
  · registered_write found "__syscall_cp_c" Fn.__syscall_cp_c.fn place___syscall_cp_c writes3
  · exact sharedWrites (by decide) found
  · exact sharedWrites (by decide) found
  · contradiction

namespace Local0
private theorem b0 (π : Placement) : ExpiryLocal code (Fn.close.b0 π) := by
  local_instructions Fn.close.b0
private theorem b1 (π : Placement) : ExpiryLocal code (Fn.close.b1 π) := by
  local_instructions Fn.close.b1
private theorem b2 (π : Placement) : ExpiryLocal code (Fn.close.b2 π) := by
  local_instructions Fn.close.b2
private theorem b3 (π : Placement) : ExpiryLocal code (Fn.close.b3 π) := by
  local_instructions Fn.close.b3
theorem blocks : ∀ b body, (Fn.close.ir place_close).blocks b=some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _) (expiryLocal_table_node _ _ _ _ (b1 _) (expiryLocal_table_node _ _ _ _ (b3 _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b2 _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
end Local0

namespace Local1
private theorem b0 (π : Placement) : ExpiryLocal code (Fn.__aio_close.b0 π) := by
  unfold Fn.__aio_close.b0
  local_instructions LinuxUserProofs.Musl.Close.Generated.Fn.__aio_close.b0
theorem blocks : ∀ b body, (Fn.__aio_close.ir place___aio_close).blocks b=some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
end Local1

namespace Local2
private theorem b0 (π : Placement) : ExpiryLocal code (Fn.__syscall_cp.b0 π) := by
  local_instructions Fn.__syscall_cp.b0
theorem blocks : ∀ b body, (Fn.__syscall_cp.ir place___syscall_cp).blocks b=some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _) (expiryLocal_table_nil _) (expiryLocal_table_nil _))
end Local2

namespace Local3
private theorem b0 (π : Placement) : ExpiryLocal code (Fn.__syscall_cp_c.b0 π) := by
  local_instructions Fn.__syscall_cp_c.b0
private theorem b1 (π : Placement) : ExpiryLocal code (Fn.__syscall_cp_c.b1 π) := by
  local_instructions Fn.__syscall_cp_c.b1
private theorem b2 (π : Placement) : ExpiryLocal code (Fn.__syscall_cp_c.b2 π) := by
  local_instructions Fn.__syscall_cp_c.b2
theorem blocks : ∀ b body, (Fn.__syscall_cp_c.ir place___syscall_cp_c).blocks b=some body → ExpiryLocal code body :=
  (expiryLocal_table_node _ _ _ _ (b0 _) (expiryLocal_table_node _ _ _ _ (b1 _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)) (expiryLocal_table_node _ _ _ _ (b2 _) (expiryLocal_table_nil _) (expiryLocal_table_nil _)))
end Local3

theorem localAt {root t s} (pos : ThreadAt instrs root t s) (member : graph.Member t.fn) :
    ExpiryLocal code t.cursor.body := by
  obtain ⟨e,found,⟨body,block⟩,is,_,place,bodyEq,_⟩ := pos
  have all_ {f : Sym} (mem : 0<count f) {e} (found : image.entry f=some e) :
      ∀ b body, e.func.blocks b=some body → ExpiryLocal code body := by
    unfold count at mem
    split at mem
    · cases Option.some.inj ((show image.entry "close"=some ⟨Fn.close.fn,place_close⟩ from rfl).symm.trans found)
      exact Local0.blocks
    · cases Option.some.inj ((show image.entry "__aio_close"=some ⟨Fn.__aio_close.fn,place___aio_close⟩ from rfl).symm.trans found)
      exact Local1.blocks
    · cases Option.some.inj ((show image.entry "__syscall_cp"=some ⟨Fn.__syscall_cp.fn,place___syscall_cp⟩ from rfl).symm.trans found)
      exact Local2.blocks
    · cases Option.some.inj ((show image.entry "__syscall_cp_c"=some ⟨Fn.__syscall_cp_c.fn,place___syscall_cp_c⟩ from rfl).symm.trans found)
      exact Local3.blocks
    · cases Option.some.inj ((show image.entry "__syscall_ret"=some ⟨Fn.__syscall_ret.fn,place___syscall_ret⟩ from rfl).symm.trans found)
      exact Locality.SyscallRet.blocks
    · cases Option.some.inj ((show image.entry "__errno_location"=some ⟨Fn.__errno_location.fn,place___errno_location⟩ from rfl).symm.trans found)
      exact Locality.ErrnoLocation.blocks
    · contradiction
  have whole := all_ member found t.label body block
  rw [←((instrs.fn _ _ found).block _ _ block).block] at whole
  have rest := residual_local whole t.index
  rw [place] at rest
  exact bodyEq.symm ▸ rest

theorem cursor {l x t} (member : graph.Member t.fn) (ag : Agrees instrs.lifting x) (run : Running x l.tid t) :
    NoSite x.machine.RIP ∧ ∀ input, Observed l x.machine (.run input) := by
  obtain ⟨e,found,rip⟩ := (running_relation ag run).boundary.rip
  let j := e.fn.code.firsts.get t.label+t.index
  change x.machine.RIP=e.place.pc e.fn.code j at rip
  have c := checked member found
  have valid : Observe.checkedPC x.machine.RIP=true :=
    rip ▸ List.all_eq_true.mp c.decodes _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets j))
  obtain ⟨lo,hi⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1
  refine ⟨rip ▸ c.pcs j,fun _ => ⟨by simp [Composition.callAt],?_⟩⟩
  intro a h
  simp only [Composition.decodeAt,List.mem_singleton] at h
  subst a
  exact Observe.decoded rfl (Observe.fetch ag run lo hi) valid (by rw [rip,c.ordinary]; trivial)

end ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor
