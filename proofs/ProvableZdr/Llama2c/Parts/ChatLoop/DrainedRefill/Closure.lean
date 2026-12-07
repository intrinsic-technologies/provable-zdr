import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapWrites
import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Guides
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreadClosure

namespace ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete Llama2c.ChatLoop Mallocng ScratchDepth.Interior Img
open Llama2c.Main.BuildTokenizerSampler WriteForms WriteCheck Llama2c.BuildTokenizer.Machine Parts.Chat Parts.Chat.NativePrompt

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private def names := ["fgets", "__uflow", "__errno_location", "__lockfile", "__stdio_read", "__stdio_write", "__stdout_write", "__syscall_ret", "__toread", "__unlockfile", "memchr", "memcpy", "sn_write", "string_read"]
private def count (f : Sym) := if f = "fgets" then 37 else if f = "__uflow" then 7 else if f = "fread" then 0 else freadCount f
private theorem member (f : Sym) : 0 < count f ↔ f ∈ names := by
  by_cases a : f = "fgets" <;> by_cases b : f = "__uflow" <;> by_cases c : f = "fread" <;>
    simp_all [count,names,freadCount_pos_iff,freadMember,freadClosureNames]

private def offsetsOK (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
    (fun k => MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 k))

private theorem offsetsChecked :
    entries.all (fun e => count e.fn.name == 0 || offsetsOK e) = true := by
  decide +kernel

private theorem blocksOfChecked {f : Sym} {e₀ : Entry KernelData}
    (lookup : image.entry f = some e₀)
    (past : ∀ b, count f ≤ b → e₀.func.blocks b = none)
    (checked : ∀ i : Fin (count f),
      (e₀.func.blocks i.val).any (ClosureCertificate.targets count f) = true) :
    ∀ {e}, image.entry f = some e →
      ∀ b body, e.func.blocks b = some body → ClosureCertificate.targets count f body = true := by
  intro e found b body hb
  cases Option.some.inj (found.symm.trans lookup)
  have hlt : b < count f := by
    apply Nat.lt_of_not_ge
    intro hge
    rw [past b hge] at hb
    contradiction
  simpa only [hb, Option.any_some] using checked ⟨b, hlt⟩

local macro "check_named" sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  exact blocksOfChecked
    (e₀ := ⟨$fn, $place⟩)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
    ($past $place)
    (by decide +kernel))

private theorem blocks_closed :
    ∀ {f e}, 0 < count f → image.entry f = some e →
      ∀ b body, e.func.blocks b = some body → ClosureCertificate.targets count f body = true := by
  intro f e hpos
  have hmem := (member f).mp hpos
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · check_named "fgets" Fn.fgets.fn place_fgets Fn.fgets.blocks_past
  · check_named "__uflow" Fn.__uflow.fn place___uflow Fn.__uflow.blocks_past
  · check_named "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past
  · check_named "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.blocks_past
  · check_named "__stdio_read" Fn.__stdio_read.fn place___stdio_read Fn.__stdio_read.blocks_past
  · check_named "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past
  · check_named "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past
  · check_named "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past
  · check_named "__toread" Fn.__toread.fn place___toread Fn.__toread.blocks_past
  · check_named "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.blocks_past
  · check_named "memchr" Fn.memchr.fn place_memchr Fn.memchr.blocks_past
  · check_named "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past
  · check_named "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past
  · check_named "string_read" Fn.string_read.fn place_string_read Fn.string_read.blocks_past

def cert : ClosureCertificate where
  count := count
  userPC _ pc := MallocReach.ordinaryPC pc = true
  blocks := blocks_closed
  addresses := by
    intro f e member found i
    obtain ⟨registered, name⟩ := Image.ofList_entry_eq_some found
    have ok := List.all_eq_true.mp offsetsChecked _ registered
    simp only [Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok with zero | yes
    · exfalso; rw [name] at zero; omega
    · have hok := List.all_eq_true.mp yes _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))
      exact hok

certify_file_blocks_cm fgets 37 as writesFgets
certify_file_blocks_cm __uflow 7 as writesUflow

theorem writes : ClosureWrites cert := by
  intro f e mem lookup
  by_cases a : f = "fgets"
  · subst f; registered_write lookup "fgets" Fn.fgets.fn place_fgets writesFgets
  by_cases b : f = "__uflow"
  · subst f; registered_write lookup "__uflow" Fn.__uflow.fn place___uflow writesUflow
  by_cases c : f = "fread"
  · subst f; exact False.elim ((by decide : ¬ cert.Member "fread") mem)
  exact freadWrites (by simpa [ClosureCertificate.Member,cert,count,a,b,c,freadCert] using mem) lookup

theorem labels {f b} (h : cert.Member f) :
    Certificates.ChatCode.RegisteredExt.chatAllocMember f ∧ Certificates.ChatCode.ReachExt.chatReach f b ∧ f ≠ "main" := by
  have hf := (member f).mp h
  simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨.inl (by decide),trivial,by decide⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.DrainedRefill
