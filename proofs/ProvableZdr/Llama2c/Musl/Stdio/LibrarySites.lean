import ProvableZdr.Llama2c.Img.Image
import ProvableZdr.Linux.Decode
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureWalk
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser Img Mallocng.ScratchDepth.Interior

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-- The linked callees of fread, fseek, ftell, fclose, open and mmap,
    including all alternatives at indirect FILE callback sites. -/
def count : Sym → Nat
  | "__aio_close" => 1
  | "__errno_location" => 1
  | "__fseeko_unlocked" => 14
  | "__ftello_unlocked" => 10
  | "__libc_free" => 39
  | "__lock" => 20
  | "__lockfile" => 15
  | "__lseek" => 3
  | "__mmap" => 16
  | "__munmap" => 5
  | "__ofl_lock" => 2
  | "__ofl_unlock" => 1
  | "__stdio_close" => 5
  | "__stdio_read" => 15
  | "__stdio_seek" => 1
  | "__stdio_write" => 17
  | "__stdout_write" => 7
  | "__syscall_cp" => 1
  | "__syscall_cp_c" => 3
  | "__syscall_ret" => 4
  | "__toread" => 6
  | "__unlist_locked_file" => 1
  | "__unlock" => 9
  | "__unlockfile" => 8
  | "__vm_wait" => 1
  | "fclose" => 24
  | "fflush" => 40
  | "fread" => 22
  | "free" => 1
  | "fseek" => 7
  | "ftell" => 7
  | "get_meta" => 28
  | "memchr" => 24
  | "memcpy" => 8
  | "nontrivial_free" => 68
  | "open" => 10
  | "sn_write" => 8
  | "string_read" => 6
  | _ => 0

private def pcOK (pc : BitVec 64) := pc != 0x40639d && (pc != 0x406040 && pc != 0x401040)

private structure Checked (f : Sym) (e : Entry KernelData) : Prop where
  edges : ∀ b body, e.func.blocks b=some body → ClosureCertificate.targets count f body=true
  pc : ∀ i, pcOK (e.place.pc e.fn.code i)=true

private theorem checked {f : Sym} {e : Entry KernelData}
    (past : ∀ b, count f≤b → e.func.blocks b=none)
    (blocks : ∀ i : Fin (count f), (e.func.blocks i.val).any (ClosureCertificate.targets count f)=true)
    (offsets : (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
      (fun k => pcOK (e.place.base+BitVec.ofNat 64 k))=true) : Checked f e := by
  constructor
  · intro b body found
    have lt : b<count f := by
      apply Nat.lt_of_not_ge
      intro high
      rw [past b high] at found
      contradiction
    simpa only [found,Option.any_some] using blocks ⟨b,lt⟩
  · intro i
    exact List.all_eq_true.mp offsets _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))

private theorem checked___aio_close : Checked "__aio_close" ⟨Fn.__aio_close.fn,place___aio_close⟩ :=
  checked (Fn.__aio_close.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___errno_location : Checked "__errno_location" ⟨Fn.__errno_location.fn,place___errno_location⟩ :=
  checked (Fn.__errno_location.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___fseeko_unlocked : Checked "__fseeko_unlocked" ⟨Fn.__fseeko_unlocked.fn,place___fseeko_unlocked⟩ :=
  checked (Fn.__fseeko_unlocked.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___ftello_unlocked : Checked "__ftello_unlocked" ⟨Fn.__ftello_unlocked.fn,place___ftello_unlocked⟩ :=
  checked (Fn.__ftello_unlocked.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___libc_free : Checked "__libc_free" ⟨Fn.__libc_free.fn,place___libc_free⟩ :=
  checked (Fn.__libc_free.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___lock : Checked "__lock" ⟨Fn.__lock.fn,place___lock⟩ :=
  checked (Fn.__lock.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___lockfile : Checked "__lockfile" ⟨Fn.__lockfile.fn,place___lockfile⟩ :=
  checked (Fn.__lockfile.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___lseek : Checked "__lseek" ⟨Fn.__lseek.fn,place___lseek⟩ :=
  checked (Fn.__lseek.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___mmap : Checked "__mmap" ⟨Fn.__mmap.fn,place___mmap⟩ :=
  checked (Fn.__mmap.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___munmap : Checked "__munmap" ⟨Fn.__munmap.fn,place___munmap⟩ :=
  checked (Fn.__munmap.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___ofl_lock : Checked "__ofl_lock" ⟨Fn.__ofl_lock.fn,place___ofl_lock⟩ :=
  checked (Fn.__ofl_lock.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___ofl_unlock : Checked "__ofl_unlock" ⟨Fn.__ofl_unlock.fn,place___ofl_unlock⟩ :=
  checked (Fn.__ofl_unlock.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___stdio_close : Checked "__stdio_close" ⟨Fn.__stdio_close.fn,place___stdio_close⟩ :=
  checked (Fn.__stdio_close.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___stdio_read : Checked "__stdio_read" ⟨Fn.__stdio_read.fn,place___stdio_read⟩ :=
  checked (Fn.__stdio_read.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___stdio_seek : Checked "__stdio_seek" ⟨Fn.__stdio_seek.fn,place___stdio_seek⟩ :=
  checked (Fn.__stdio_seek.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___stdio_write : Checked "__stdio_write" ⟨Fn.__stdio_write.fn,place___stdio_write⟩ :=
  checked (Fn.__stdio_write.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___stdout_write : Checked "__stdout_write" ⟨Fn.__stdout_write.fn,place___stdout_write⟩ :=
  checked (Fn.__stdout_write.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___syscall_cp : Checked "__syscall_cp" ⟨Fn.__syscall_cp.fn,place___syscall_cp⟩ :=
  checked (Fn.__syscall_cp.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___syscall_cp_c : Checked "__syscall_cp_c" ⟨Fn.__syscall_cp_c.fn,place___syscall_cp_c⟩ :=
  checked (Fn.__syscall_cp_c.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___syscall_ret : Checked "__syscall_ret" ⟨Fn.__syscall_ret.fn,place___syscall_ret⟩ :=
  checked (Fn.__syscall_ret.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___toread : Checked "__toread" ⟨Fn.__toread.fn,place___toread⟩ :=
  checked (Fn.__toread.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___unlist_locked_file : Checked "__unlist_locked_file" ⟨Fn.__unlist_locked_file.fn,place___unlist_locked_file⟩ :=
  checked (Fn.__unlist_locked_file.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___unlock : Checked "__unlock" ⟨Fn.__unlock.fn,place___unlock⟩ :=
  checked (Fn.__unlock.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___unlockfile : Checked "__unlockfile" ⟨Fn.__unlockfile.fn,place___unlockfile⟩ :=
  checked (Fn.__unlockfile.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked___vm_wait : Checked "__vm_wait" ⟨Fn.__vm_wait.fn,place___vm_wait⟩ :=
  checked (Fn.__vm_wait.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_fclose : Checked "fclose" ⟨Fn.fclose.fn,place_fclose⟩ :=
  checked (Fn.fclose.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_fflush : Checked "fflush" ⟨Fn.fflush.fn,place_fflush⟩ :=
  checked (Fn.fflush.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_fread : Checked "fread" ⟨Fn.fread.fn,place_fread⟩ :=
  checked (Fn.fread.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_free : Checked "free" ⟨Fn.free.fn,place_free⟩ :=
  checked (Fn.free.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_fseek : Checked "fseek" ⟨Fn.fseek.fn,place_fseek⟩ :=
  checked (Fn.fseek.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_ftell : Checked "ftell" ⟨Fn.ftell.fn,place_ftell⟩ :=
  checked (Fn.ftell.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_get_meta : Checked "get_meta" ⟨Fn.get_meta.fn,place_get_meta⟩ :=
  checked (Fn.get_meta.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_memchr : Checked "memchr" ⟨Fn.memchr.fn,place_memchr⟩ :=
  checked (Fn.memchr.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_memcpy : Checked "memcpy" ⟨Fn.memcpy.fn,place_memcpy⟩ :=
  checked (Fn.memcpy.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_nontrivial_free : Checked "nontrivial_free" ⟨Fn.nontrivial_free.fn,place_nontrivial_free⟩ :=
  checked (Fn.nontrivial_free.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_open_ : Checked "open" ⟨Fn.open_.fn,place_open_⟩ :=
  checked (Fn.open_.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_sn_write : Checked "sn_write" ⟨Fn.sn_write.fn,place_sn_write⟩ :=
  checked (Fn.sn_write.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem checked_string_read : Checked "string_read" ⟨Fn.string_read.fn,place_string_read⟩ :=
  checked (Fn.string_read.blocks_past _) (by decide +kernel) (by decide +kernel)

private theorem registered {f : Sym} (mem : 0<count f) :
    ∃ e, image.entry f=some e ∧ Checked f e := by
  by_cases name : f="__aio_close"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__aio_close")) rfl,checked___aio_close⟩
  by_cases name : f="__errno_location"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__errno_location")) rfl,checked___errno_location⟩
  by_cases name : f="__fseeko_unlocked"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__fseeko_unlocked")) rfl,checked___fseeko_unlocked⟩
  by_cases name : f="__ftello_unlocked"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__ftello_unlocked")) rfl,checked___ftello_unlocked⟩
  by_cases name : f="__libc_free"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__libc_free")) rfl,checked___libc_free⟩
  by_cases name : f="__lock"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__lock")) rfl,checked___lock⟩
  by_cases name : f="__lockfile"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__lockfile")) rfl,checked___lockfile⟩
  by_cases name : f="__lseek"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__lseek")) rfl,checked___lseek⟩
  by_cases name : f="__mmap"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__mmap")) rfl,checked___mmap⟩
  by_cases name : f="__munmap"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__munmap")) rfl,checked___munmap⟩
  by_cases name : f="__ofl_lock"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__ofl_lock")) rfl,checked___ofl_lock⟩
  by_cases name : f="__ofl_unlock"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__ofl_unlock")) rfl,checked___ofl_unlock⟩
  by_cases name : f="__stdio_close"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__stdio_close")) rfl,checked___stdio_close⟩
  by_cases name : f="__stdio_read"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__stdio_read")) rfl,checked___stdio_read⟩
  by_cases name : f="__stdio_seek"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__stdio_seek")) rfl,checked___stdio_seek⟩
  by_cases name : f="__stdio_write"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__stdio_write")) rfl,checked___stdio_write⟩
  by_cases name : f="__stdout_write"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__stdout_write")) rfl,checked___stdout_write⟩
  by_cases name : f="__syscall_cp"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__syscall_cp")) rfl,checked___syscall_cp⟩
  by_cases name : f="__syscall_cp_c"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__syscall_cp_c")) rfl,checked___syscall_cp_c⟩
  by_cases name : f="__syscall_ret"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__syscall_ret")) rfl,checked___syscall_ret⟩
  by_cases name : f="__toread"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__toread")) rfl,checked___toread⟩
  by_cases name : f="__unlist_locked_file"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__unlist_locked_file")) rfl,checked___unlist_locked_file⟩
  by_cases name : f="__unlock"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__unlock")) rfl,checked___unlock⟩
  by_cases name : f="__unlockfile"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__unlockfile")) rfl,checked___unlockfile⟩
  by_cases name : f="__vm_wait"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="__vm_wait")) rfl,checked___vm_wait⟩
  by_cases name : f="fclose"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="fclose")) rfl,checked_fclose⟩
  by_cases name : f="fflush"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="fflush")) rfl,checked_fflush⟩
  by_cases name : f="fread"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="fread")) rfl,checked_fread⟩
  by_cases name : f="free"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="free")) rfl,checked_free⟩
  by_cases name : f="fseek"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="fseek")) rfl,checked_fseek⟩
  by_cases name : f="ftell"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="ftell")) rfl,checked_ftell⟩
  by_cases name : f="get_meta"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="get_meta")) rfl,checked_get_meta⟩
  by_cases name : f="memchr"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="memchr")) rfl,checked_memchr⟩
  by_cases name : f="memcpy"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="memcpy")) rfl,checked_memcpy⟩
  by_cases name : f="nontrivial_free"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="nontrivial_free")) rfl,checked_nontrivial_free⟩
  by_cases name : f="open"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="open")) rfl,checked_open_⟩
  by_cases name : f="sn_write"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="sn_write")) rfl,checked_sn_write⟩
  by_cases name : f="string_read"
  · subst f; exact ⟨_,Image.ofList_entry (code:=code) namesNodup
      (i:=entries.findIdx (fun (e : Entry KernelData) => e.fn.name=="string_read")) rfl,checked_string_read⟩
  simp_all [count]

def certificate : ClosureCertificate where
  count := count
  userPC _ pc := pc ≠ 0x40639d ∧ pc ≠ 0x406040 ∧ pc ≠ 0x401040
  blocks mem found b body hb := by
    obtain ⟨e,eq,check⟩ := registered mem
    cases Option.some.inj (eq.symm.trans found)
    exact check.edges b body hb
  addresses mem found i := by
    obtain ⟨e,eq,check⟩ := registered mem
    cases Option.some.inj (eq.symm.trans found)
    simpa only [pcOK,Bool.and_eq_true,bne_iff_ne] using check.pc i

open LinuxUserProofs.VM Composition Composition.CallLegs Composition.Concrete

/-- The current invocation may be running a library instruction or parked
    at its syscall. In both cases the exact prefix has ordinary site facts. -/
theorem ordinary {l ds stack x} (where_ : certificate.Location l.tid stack x)
    (same : atPrefix l ds=x.machine) (ag : Agrees instrs.lifting x) : SiteFacts l ds := by
  apply Llama2c.Main.BuildTokenizerSampler.siteFactsOfOrdinary
  intro pc member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  have absent : (atPrefix l ds).RIP≠0x40639d ∧ (atPrefix l ds).RIP≠0x406040 ∧
      (atPrefix l ds).RIP≠0x401040 := by
    rw [same]
    cases where_ with
    | user run inside => exact certificate.runningPC ag run inside.fn
    | pending _ _ _ rip => rw [rip]; decide
  rcases member with rfl|rfl|rfl
  · exact absent.1
  · exact absent.2.1
  · exact absent.2.2

/-- The checked callee graph remains valid at the actual run successor,
    including a nested return, up to the invoking frame's first RET. -/
theorem runNext {tid outer x y t u input}
    (loc : certificate.Location tid outer x) (ag : Agrees instrs.lifting x)
    (run : Running x tid t) (before : ∀ o, ¬ ReturnThread image outer o t)
    (next : t.step image = .next u)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    certificate.Location tid outer y := by
  have inside := ClosureCertificate.nextFunction (loc.running run)
    (running_relation ag run).boundary before next
  obtain ⟨z,step,run',_⟩ := instrs.run_step next ag run input
  rw [go] at step
  cases step
  exact .user run' inside

/-- The executing syscall parks at the kernel entry PC and saves the
    checked callee and its caller frames. -/
theorem runSyscall {tid outer x y t args k f F site cont stack input}
    (loc : certificate.Location tid outer x) (ag : Agrees instrs.lifting x)
    (run : Running x tid t) (inst : t.step image = .kernel args k (.block f site cont stack))
    (siteOk : SysCall image f F site cont)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    certificate.Location tid outer y := by
  have here := loc.running run
  obtain ⟨task,found,user⟩ := run.user
  obtain ⟨z,step,_,_,regs,pending,_,_⟩ := ag.run_call instrs run inst siteOk input
  rw [go] at step
  cases step
  obtain ⟨_,eqn⟩ | ⟨_,eqn,_⟩ := Thread.step_kernel inst <;> cases eqn
  obtain ⟨body,block,calls⟩ := siteOk.block.callsSys
  have hat := (running_relation ag run).boundary
  have codeAt := hat.kernel_sys_code inst (hat.callsSys_body siteOk.func block calls)
  have store := (running_relation ag run).store
  have actual := (ag.run_syscall run.current run.position found user
    (by simpa only [Thread.withStore_eq_self store] using inst) codeAt input).1
  change step image instrs.knows x (.run input) = .next y [] at go
  rw [go] at actual
  cases actual
  exact .pending pending.position here.fn here.callers (ag.machine ⟨_,_,run.position⟩).2.2.lstar

/-- On a successful native reply the actual continuation runs in the saved
    function, with the same caller frames as at the syscall. -/
theorem replyEnter {tid outer x y f site cont stack args mem u}
    (loc : certificate.Location tid outer x)
    (parked : x.positions tid = some (.kernel (.block f site cont stack)))
    (run : Running y tid u) (entered : Thread.enter image f cont args mem stack = some u) :
    certificate.Location tid outer y := by
  obtain ⟨member,frames⟩ := loc.suspended parked
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some entered
  exact .user run ⟨member,frames⟩

/-- The entry thread starts with the closure member and exactly the
    invoking frames. -/
theorem enter {tid x outer f args m t}
    (member : certificate.Member f) (en : Thread.enterFn image f args m outer = some t)
    (run : Running x tid t) : certificate.Location tid outer x := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some en
  exact .user run ⟨member,.root⟩

/-- The same reply witness used by the stdio native contract locates the
    physical successor inside the saved invocation. -/
theorem replyReturns {tid outer x y z f site cont stack body k scope answers u}
    (loc : certificate.Location tid outer x)
    (parked : x.positions tid = some (.kernel (.block f site cont stack)))
    (resume : CallReturns instrs.lifting x answers tid f cont stack body k scope z)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y [])
    (running : Running y tid u) : certificate.Location tid outer y := by
  obtain ⟨member,frames⟩ := loc.suspended parked
  cases resume.step.symm.trans go
  have same := running.thread_eq resume.running
  subst u
  exact .user running ⟨member,frames⟩

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC
