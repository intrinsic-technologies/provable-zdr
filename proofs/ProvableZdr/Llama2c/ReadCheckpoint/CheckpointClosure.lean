import ProvableZdr.Llama2c.Musl.Stdio.FreadInterior
import ProvableZdr.Llama2c.Certificates.FileReader.Registered
import ProvableZdr.Llama2c.Certificates.FileReader.Restrict
import ProvableZdr.Llama2c.Musl.Stdio.FreadTimer
import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Timer
import ProvableZdr.Llama2c.Musl.Stdio.FtellTimer
import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MmapFile
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointRawOpen
import ProvableZdr.Llama2c.Registry.IO
import ProvableZdr.Llama2c.Musl.Stdio.RegistryBounds
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SiteFacts

/-! Complete instantiation of the proved generic closure walk (`Stdio.Interior`)
    over the 25-function non-allocating reader sub-closure
    of the 52-function `fileClosure` (`ProvableZdr.Llama2c.Certificates.FileReader.Registered.fileClosure`).

    Exports (all proved with zero named inputs):
    1. `checkpointNoHeapClosure : Interior.Closure` (25 functions covering `fread`,
       `fseek`, `ftell`, `open`, `__mmap`, `__munmap`, and all transitive callees),
       with `checkpointNoHeapClosure_excludesHeap : ExcludesHeapEntries checkpointNoHeapClosure`.
    2. `noFaultSpec` lifting `CallsSpec true` / `CallsSpec false` into an expiry-stable,
       trace-reindexable `CallsSpec false` compatible with `Walked.rankedReturn` and
       `ScopedFileCallHandoff`.
    3. Unconditional `Walked` and `GenericRankedReturn` proofs from
       `stdio_admitted_walk_of_trace` for all five non-heap reader calls:
       `fread`, `fseek`, `ftell`, `open` (`O_RDONLY`), and `__mmap`.
    4. Scoped handoff (`ScopedFileCallHandoff`) and CPS (`scopedToCutAndSites`)
       builders discharging `SiteFacts`, `OrdinaryTravel.NoEntry` (`Walked.noEntry`),
       and `CallLegs.WalkReceipts` (`Walked.walkReceipts_of_noEntry`) automatically.
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Musl.Mman
open ProvableZdr.Llama2c.Musl.Stdio
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Certificates.FileReader.Closure (fileClosureNames fileDepth fileMaxDepth fileMaxDepth_image)
open ProvableZdr.Llama2c.Certificates.FileReader.Registered (fileRegistered_all)
open ProvableZdr.Llama2c.Certificates.FileReader.Restrict
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.ReadCheckpoint

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-! ## 1. The 25-function non-allocating checkpoint reader sub-closure -/

/-- Exact 25-function transitive closure of `fread`, `fseek`, `ftell`, `open`,
    `__mmap`, and `__munmap` inside `fileClosureNames`. Excludes `malloc`,
    `calloc`, `free`, and `exit`. -/
def checkpointNoHeapNames : List Sym := [
  "__errno_location",
  "__fseeko_unlocked",
  "__ftello_unlocked",
  "__lockfile",
  "__lseek",
  "__mmap",
  "__munmap",
  "__stdio_read",
  "__stdio_seek",
  "__stdio_write",
  "__stdout_write",
  "__syscall_cp",
  "__syscall_cp_c",
  "__syscall_ret",
  "__toread",
  "__unlockfile",
  "__vm_wait",
  "fread",
  "fseek",
  "ftell",
  "memchr",
  "memcpy",
  "open",
  "sn_write",
  "string_read"
]

def checkpointNoHeapMember (f : Sym) : Prop := f ∈ checkpointNoHeapNames

theorem checkpointNoHeapNames_length : checkpointNoHeapNames.length = 25 := rfl

def checkpointNoHeapCount : Sym → Nat
  | "__errno_location" => 1
  | "__fseeko_unlocked" => 14
  | "__ftello_unlocked" => 10
  | "__lockfile" => 15
  | "__lseek" => 3
  | "__mmap" => 16
  | "__munmap" => 5
  | "__stdio_read" => 15
  | "__stdio_seek" => 1
  | "__stdio_write" => 17
  | "__stdout_write" => 7
  | "__syscall_cp" => 1
  | "__syscall_cp_c" => 3
  | "__syscall_ret" => 4
  | "__toread" => 6
  | "__unlockfile" => 8
  | "__vm_wait" => 1
  | "fread" => 22
  | "fseek" => 7
  | "ftell" => 7
  | "memchr" => 24
  | "memcpy" => 8
  | "open" => 10
  | "sn_write" => 8
  | "string_read" => 6
  | _ => 0

theorem checkpointNoHeapCount_pos_iff (f : Sym) :
    0 < checkpointNoHeapCount f ↔ checkpointNoHeapMember f := by
  unfold checkpointNoHeapCount
  split <;> simp_all [checkpointNoHeapMember, checkpointNoHeapNames]

private def inNoHeap (g : Sym) : Bool := 0 < checkpointNoHeapCount g

private theorem inNoHeap_sound (g : Sym) (h : inNoHeap g = true) :
    checkpointNoHeapMember g :=
  (checkpointNoHeapCount_pos_iff g).mp (of_decide_eq_true h)

local macro "restrict_noheap_sym" sym:str fn:ident place:ident past:ident nb:num : tactic => `(tactic|
  (refine registeredFor_restrict (Nat.le_refl _) (fun _ => rfl)
     (callsClosed_entry_of_check
       (e₀ := ⟨$fn, $place⟩)
       (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
         (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
       inNoHeap_sound
       ($past $place)
       (by kernel_rfl : callsClosedCheck (Entry.func (⟨$fn, $place⟩ : Entry KernelData)) inNoHeap $nb = true))
     (fileRegistered_all $sym (by decide +kernel))))

/-- Every function in `checkpointNoHeapNames` has framework `RegisteredFor`
    evidence restricted from the 52-function `fileRegistered_all`. -/
theorem checkpointNoHeapRegistered :
    ∀ f, checkpointNoHeapMember f →
      RegisteredFor fileDepth fileMaxDepth checkpointNoHeapMember f := by
  intro f hf
  simp only [checkpointNoHeapMember, checkpointNoHeapNames, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · restrict_noheap_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past 1
  · restrict_noheap_sym "__fseeko_unlocked" Fn.__fseeko_unlocked.fn place___fseeko_unlocked Fn.__fseeko_unlocked.blocks_past 14
  · restrict_noheap_sym "__ftello_unlocked" Fn.__ftello_unlocked.fn place___ftello_unlocked Fn.__ftello_unlocked.blocks_past 10
  · restrict_noheap_sym "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.blocks_past 15
  · restrict_noheap_sym "__lseek" Fn.__lseek.fn place___lseek Fn.__lseek.blocks_past 3
  · restrict_noheap_sym "__mmap" Fn.__mmap.fn place___mmap Fn.__mmap.blocks_past 16
  · restrict_noheap_sym "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.blocks_past 5
  · restrict_noheap_sym "__stdio_read" Fn.__stdio_read.fn place___stdio_read Fn.__stdio_read.blocks_past 15
  · restrict_noheap_sym "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek Fn.__stdio_seek.blocks_past 1
  · restrict_noheap_sym "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past 17
  · restrict_noheap_sym "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past 7
  · restrict_noheap_sym "__syscall_cp" Fn.__syscall_cp.fn place___syscall_cp Fn.__syscall_cp.blocks_past 1
  · restrict_noheap_sym "__syscall_cp_c" Fn.__syscall_cp_c.fn place___syscall_cp_c Fn.__syscall_cp_c.blocks_past 3
  · restrict_noheap_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past 4
  · restrict_noheap_sym "__toread" Fn.__toread.fn place___toread Fn.__toread.blocks_past 6
  · restrict_noheap_sym "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.blocks_past 8
  · restrict_noheap_sym "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past 1
  · restrict_noheap_sym "fread" Fn.fread.fn place_fread Fn.fread.blocks_past 22
  · restrict_noheap_sym "fseek" Fn.fseek.fn place_fseek Fn.fseek.blocks_past 7
  · restrict_noheap_sym "ftell" Fn.ftell.fn place_ftell Fn.ftell.blocks_past 7
  · restrict_noheap_sym "memchr" Fn.memchr.fn place_memchr Fn.memchr.blocks_past 24
  · restrict_noheap_sym "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past 8
  · restrict_noheap_sym "open" Fn.open_.fn place_open_ Fn.open_.blocks_past 10
  · restrict_noheap_sym "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past 8
  · restrict_noheap_sym "string_read" Fn.string_read.fn place_string_read Fn.string_read.blocks_past 6

/-- Every instruction PC inside `checkpointNoHeapNames` avoids all public heap
    entries (`malloc`, `calloc`, `free`), `exit`, and the `.weights` cut entry. -/
def noHeapUserPC (_f : Sym) (pc : BitVec 64) : Prop :=
  pc ≠ 0x40639d ∧ pc ≠ 0x406040 ∧ pc ≠ 0x406127 ∧ pc ≠ 0x401040 ∧ pc ≠ Cut.weights.pc

private def noHeapPcOK (pc : BitVec 64) : Bool :=
  pc != 0x40639d && pc != 0x406040 && pc != 0x406127 && pc != 0x401040 && pc != Cut.weights.pc

private theorem noHeapUserPC_of_ok {f : Sym} {pc : BitVec 64} (h : noHeapPcOK pc = true) :
    noHeapUserPC f pc := by
  simp only [noHeapPcOK, Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private def noHeapOffsetsOK (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
    (fun k => noHeapPcOK (e.place.base + BitVec.ofNat 64 k))

private theorem noHeapOffsetsChecked :
    entries.all (fun e => checkpointNoHeapCount e.fn.name == 0 || noHeapOffsetsOK e) = true := by
  decide +kernel

private theorem blocksOfChecked {f : Sym} {e₀ : Entry KernelData}
    (lookup : image.entry f = some e₀)
    (past : ∀ b, checkpointNoHeapCount f ≤ b → e₀.func.blocks b = none)
    (checked : ∀ i : Fin (checkpointNoHeapCount f),
      (e₀.func.blocks i.val).any (ClosureCertificate.targets checkpointNoHeapCount f) = true) :
    ∀ {e}, image.entry f = some e →
      ∀ b body, e.func.blocks b = some body →
        ClosureCertificate.targets checkpointNoHeapCount f body = true := by
  intro e found b body hb
  cases Option.some.inj (found.symm.trans lookup)
  have hlt : b < checkpointNoHeapCount f := by
    apply Nat.lt_of_not_ge
    intro hge
    rw [past b hge] at hb
    contradiction
  simpa only [hb, Option.any_some] using checked ⟨b, hlt⟩

local macro "check_noheap_sym" sym:str fn:ident place:ident past:ident : tactic => `(tactic|
  exact blocksOfChecked
    (e₀ := ⟨$fn, $place⟩)
    (Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
      (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl)
    ($past $place)
    (by decide +kernel))

private theorem noHeapBlocks_closed :
    ∀ {f e}, 0 < checkpointNoHeapCount f → image.entry f = some e →
      ∀ b body, e.func.blocks b = some body →
        ClosureCertificate.targets checkpointNoHeapCount f body = true := by
  intro f e hpos
  have hmem : f ∈ checkpointNoHeapNames := (checkpointNoHeapCount_pos_iff f).mp hpos
  simp only [checkpointNoHeapNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · check_noheap_sym "__errno_location" Fn.__errno_location.fn place___errno_location Fn.__errno_location.blocks_past
  · check_noheap_sym "__fseeko_unlocked" Fn.__fseeko_unlocked.fn place___fseeko_unlocked Fn.__fseeko_unlocked.blocks_past
  · check_noheap_sym "__ftello_unlocked" Fn.__ftello_unlocked.fn place___ftello_unlocked Fn.__ftello_unlocked.blocks_past
  · check_noheap_sym "__lockfile" Fn.__lockfile.fn place___lockfile Fn.__lockfile.blocks_past
  · check_noheap_sym "__lseek" Fn.__lseek.fn place___lseek Fn.__lseek.blocks_past
  · check_noheap_sym "__mmap" Fn.__mmap.fn place___mmap Fn.__mmap.blocks_past
  · check_noheap_sym "__munmap" Fn.__munmap.fn place___munmap Fn.__munmap.blocks_past
  · check_noheap_sym "__stdio_read" Fn.__stdio_read.fn place___stdio_read Fn.__stdio_read.blocks_past
  · check_noheap_sym "__stdio_seek" Fn.__stdio_seek.fn place___stdio_seek Fn.__stdio_seek.blocks_past
  · check_noheap_sym "__stdio_write" Fn.__stdio_write.fn place___stdio_write Fn.__stdio_write.blocks_past
  · check_noheap_sym "__stdout_write" Fn.__stdout_write.fn place___stdout_write Fn.__stdout_write.blocks_past
  · check_noheap_sym "__syscall_cp" Fn.__syscall_cp.fn place___syscall_cp Fn.__syscall_cp.blocks_past
  · check_noheap_sym "__syscall_cp_c" Fn.__syscall_cp_c.fn place___syscall_cp_c Fn.__syscall_cp_c.blocks_past
  · check_noheap_sym "__syscall_ret" Fn.__syscall_ret.fn place___syscall_ret Fn.__syscall_ret.blocks_past
  · check_noheap_sym "__toread" Fn.__toread.fn place___toread Fn.__toread.blocks_past
  · check_noheap_sym "__unlockfile" Fn.__unlockfile.fn place___unlockfile Fn.__unlockfile.blocks_past
  · check_noheap_sym "__vm_wait" Fn.__vm_wait.fn place___vm_wait Fn.__vm_wait.blocks_past
  · check_noheap_sym "fread" Fn.fread.fn place_fread Fn.fread.blocks_past
  · check_noheap_sym "fseek" Fn.fseek.fn place_fseek Fn.fseek.blocks_past
  · check_noheap_sym "ftell" Fn.ftell.fn place_ftell Fn.ftell.blocks_past
  · check_noheap_sym "memchr" Fn.memchr.fn place_memchr Fn.memchr.blocks_past
  · check_noheap_sym "memcpy" Fn.memcpy.fn place_memcpy Fn.memcpy.blocks_past
  · check_noheap_sym "open" Fn.open_.fn place_open_ Fn.open_.blocks_past
  · check_noheap_sym "sn_write" Fn.sn_write.fn place_sn_write Fn.sn_write.blocks_past
  · check_noheap_sym "string_read" Fn.string_read.fn place_string_read Fn.string_read.blocks_past

def checkpointNoHeapCertificate : ClosureCertificate where
  count := checkpointNoHeapCount
  userPC := noHeapUserPC
  blocks := noHeapBlocks_closed
  addresses := by
    intro f e member found i
    obtain ⟨registered, name⟩ := Image.ofList_entry_eq_some found
    have ok := List.all_eq_true.mp noHeapOffsetsChecked _ registered
    simp only [Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok with zero | yes
    · exfalso; rw [name] at zero; omega
    · have hok := List.all_eq_true.mp yes _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))
      exact noHeapUserPC_of_ok hok

/-- Complete checked `Interior.Closure` for the 25-function non-allocating
    checkpoint reader library surface (`fread`, `fseek`, `ftell`, `open`,
    `__mmap`, `__munmap`, and all transitive callees). -/
noncomputable def checkpointNoHeapClosure : Interior.Closure where
  names :=
    { names := checkpointNoHeapNames
      member := checkpointNoHeapMember
      names_mem := fun _ => Iff.rfl
      depthAt := fileDepth
      maxDepth := fileMaxDepth
      maxDepthImage := fileMaxDepth_image
      registered := checkpointNoHeapRegistered }
  certificate := checkpointNoHeapCertificate
  certificateMember := fun f hf => (checkpointNoHeapCount_pos_iff f).mpr hf

theorem checkpointNoHeapClosure_excludesHeap :
    ExcludesHeapEntries checkpointNoHeapClosure :=
  fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem checkpointNoHeapClosure_noEp :
    ∀ f b fpOff fpDelta, ¬ checkpointNoHeapClosure.names.isEpilogue f b fpOff fpDelta :=
  fun _ _ _ _ h => h

theorem fread_mem_noHeap : "fread" ∈ checkpointNoHeapClosure.names.names := by decide +kernel
theorem fseek_mem_noHeap : "fseek" ∈ checkpointNoHeapClosure.names.names := by decide +kernel
theorem ftell_mem_noHeap : "ftell" ∈ checkpointNoHeapClosure.names.names := by decide +kernel
theorem open_mem_noHeap : "open" ∈ checkpointNoHeapClosure.names.names := by decide +kernel
theorem mmap_mem_noHeap : "__mmap" ∈ checkpointNoHeapClosure.names.names := by decide +kernel

/-- Every interior state of a `Interior.Walked checkpointNoHeapClosure` invocation
    satisfies `SiteFacts l now` and cannot lie at `Cut.weights`. -/
theorem checkpointNoHeap_siteFacts {l entry start stack now x}
    (w : Walked checkpointNoHeapClosure l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x) :
    SiteFacts l now ∧ ¬ Here Concrete.carry l .weights x.machine := by
  have hpc : (atPrefix l now).RIP ≠ 0x40639d ∧ (atPrefix l now).RIP ≠ 0x406040 ∧
      (atPrefix l now).RIP ≠ 0x401040 ∧ x.machine.RIP ≠ Cut.weights.pc := by
    have atEq := inside.physical.2
    cases loc : w.location inside with
    | user run _ =>
      have h := (w.interiorPC inside).2 run
      refine ⟨h.1, h.2.1, h.2.2.2.1, ?_⟩
      rw [← atEq]; exact h.2.2.2.2
    | pending _ _ _ kpc =>
      have hk : (atPrefix l now).RIP = Machine.syscallEntry :=
        (congrArg (fun s : KernelState => s.RIP) atEq).trans kpc
      rw [hk, kpc]
      exact ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨Llama2c.Main.BuildTokenizerSampler.siteFactsOfOrdinary (fun p hp => ?_), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hpc.1
    · exact hpc.2.1
    · exact hpc.2.2.1
  · intro atW
    exact hpc.2.2.2 atW.1.1.rip

/-! ## 2. Expiry-stable, trace-reindexable non-faulting `CallsSpec false` wrapper -/

/-- Wrap any non-faulting `CallsSpec b` into an expiry-stable, trace-reindexable
    `CallsSpec false` whose postcondition retains the nominal output, exact
    contract postcondition for the observed reply list, and any trailing timer expiries. -/
def noFaultSpec {b : Bool} (S : CallsSpec b) : CallsSpec false where
  Ctx := S.Ctx
  size := S.size
  pre := S.pre
  post c o rs := ∃ nominal, S.post c nominal rs ∧ TimersExpired nominal.store o.store ∧
    o = { nominal with store := o.store }
  exit := S.exit

theorem noFaultSpec_satisfies {b : Bool} {f : Sym} {S : CallsSpec b}
    (contract : SatisfiesCalls image f S)
    (noFault : b = true → ∀ K c tid u rs, ¬ S.fault K c tid u rs) :
    SatisfiesCalls image f (noFaultSpec S) := by
  intro limit
  obtain ⟨cost, hbud⟩ := contract limit
  refine ⟨cost, fun c v m small pre stack => ?_⟩
  obtain ⟨t, enter, seg⟩ := hbud c v m small pre stack
  refine ⟨t, enter, fun K L tid cur only α obs base => ?_⟩
  have orig := seg K L tid cur only α obs base
  refine Calls.mapEnd orig (fun observed u end_ => ?_)
  cases b with
  | false =>
    rcases end_ with ⟨F, o, rs, hf, last, stk, out, post, hlog⟩ | ⟨halt, rs, hexit, hlog⟩
    · exact CallsEnd.of_returnThread ⟨F, hf, last, stk, out⟩
        ⟨o, post, .refl _, by cases o; rfl⟩ hlog
    · exact .inr ⟨halt, rs, hexit, hlog⟩
  | true =>
    rcases end_ with (⟨F, o, rs, hf, last, stk, out, post, hlog⟩ | ⟨halt, rs, hexit, hlog⟩) | ⟨flt, rs, hfault, _⟩
    · exact CallsEnd.of_returnThread ⟨F, hf, last, stk, out⟩
        ⟨o, post, .refl _, by cases o; rfl⟩ hlog
    · exact .inr ⟨halt, rs, hexit, hlog⟩
    · exact (noFault rfl K c tid u rs hfault).elim

private theorem timersExpired_trans {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih h2)

theorem noFaultSpec_expiryKeeps {b : Bool} (S : CallsSpec b) (c : S.Ctx)
    (o : Output Value KernelData Reg.count) (rs : List (KernelState × Decision)) :
    ExpiryKeeps (fun k => (noFaultSpec S).post c { o with store := k } rs) := by
  intro k file opened state deadline time found target armed ⟨nom, hpost, hexp, heq⟩
  refine ⟨nom, hpost, timersExpired_trans hexp (.expire time found target armed (.refl _)), ?_⟩
  cases o; cases heq; rfl

theorem noFaultSpec_rankedReturn {C : Closure} {b : Bool} {f : Sym} {S : CallsSpec b}
    {l entry start stack} {c : S.Ctx} {args t}
    (w : Walked C l entry start stack)
    (contract : SatisfiesCalls image f S)
    (noFault : b = true → ∀ K c tid u rs, ¬ S.fault K c tid u rs)
    (pre : S.pre c args start.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs) :
    GenericRankedReturnLogged l entry start stack (noFaultSpec S) c :=
  w.rankedReturnLogged (noFaultSpec_satisfies contract noFault) pre enter run only
    noExit (noFaultSpec_expiryKeeps S c)

/-- Linked `SatisfiesCalls` for the five non-heap checkpoint reader calls
    under `noFaultSpec`. -/
abbrev freadSpec : CallsSpec false := noFaultSpec Fread.Timer.regularSpec
abbrev fseekSpec : CallsSpec false := noFaultSpec Fseek.Public.Timer.spec
abbrev ftellSpec : CallsSpec false := noFaultSpec Ftell.Public.Timer.spec
noncomputable abbrev openSpec : CallsSpec false := noFaultSpec (Musl.openSpec code)
abbrev mmapSpec : CallsSpec false := noFaultSpec Mmap.MmapFile.timerFileSpec

theorem freadSpec_satisfies : SatisfiesCalls image "fread" freadSpec :=
  noFaultSpec_satisfies Fread.Timer.regular_contract (fun _ _ _ _ _ _ h => h)

theorem fseekSpec_satisfies : SatisfiesCalls image "fseek" fseekSpec :=
  noFaultSpec_satisfies Fseek.Public.Timer.contract (fun _ _ _ _ _ _ h => h)

theorem ftellSpec_satisfies : SatisfiesCalls image "ftell" ftellSpec :=
  noFaultSpec_satisfies Ftell.Public.Timer.contract (fun _ _ _ _ _ _ h => h)

private theorem openRawContract : SatisfiesCalls image "open" (Musl.openSpec code) := by
  apply Registry.open__satisfies
  exact ⟨14, RegistryProof.syscallRetBound image place___syscall_ret place___errno_location
    (Image.ofList_entry namesNodup (i := 37) rfl) (Image.ofList_entry namesNodup (i := 111) rfl)⟩

theorem openSpec_satisfies : SatisfiesCalls image "open" openSpec :=
  noFaultSpec_satisfies openRawContract (fun h => by cases h)

theorem mmapSpec_satisfies : SatisfiesCalls image "__mmap" mmapSpec :=
  noFaultSpec_satisfies Mmap.MmapFile.mmapFileTimer_satisfies (fun h => by cases h)

/-! ## 3. Shared syscall-reply preservation helpers for `stdio_admitted_walk_mayFault` -/

private theorem madeCall_at_pending {tid f site cont stack regs number P task e} {x : LinuxUserProofs.VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall e)
    (hmade : MadeCall x.machine number P) :
    (e.context.get .rax &&& 0xffffffff) = number ∧ P (Engine.syscallArguments e.context) := by
  obtain ⟨t', ref, href, hnr, harg⟩ := hmade
  unfold KernelData.pendingSyscall? at href
  cases hta : x.machine.external.taskAt? t' with
  | none => simp [hta] at href
  | some ta =>
    simp only [hta] at href
    split at href
    · rename_i hsel
      simp only [Option.bind_eq_bind, Option.bind_some] at href
      split at href
      · rename_i hpend
        simp only [Option.pure_def, Option.some.injEq] at href
        obtain rfl := href
        obtain rfl := Option.some.inj (hsel.symm.trans pend.current)
        have htaskEq : ta.task = task := by
          simp only [KernelData.TaskAt.task, found, Option.get_some]
        have hentry : (KernelData.PendingSyscall.mk ta hsel hpend).entry = e := by
          unfold KernelData.PendingSyscall.entry KernelData.PendingSyscall.task
          dsimp only
          have hp : ta.task.phase.syscallEntry? = some e := by rw [htaskEq, phase]; rfl
          exact Option.some.inj ((Option.some_get hpend).trans hp)
        rw [hentry] at hnr harg
        exact ⟨(syscallNumber_eq e.context).symm.trans hnr, harg⟩
      · simp at href
    · simp at href

private theorem mmap_preserves {a : Mmap.MmapFile.Activation} {tid f site cont stack regs answers}
    {x z : LinuxUserProofs.VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (hrep : ∃ value k',
      Musl.CallReplied x.machine (.reply answers) Mmap.number (MmapRaw a.caller.args) value k' ∧
      Mmap.MmapFile.FileOutcome x.machine.external a.src.file.file value k') :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨value, k', ⟨rawArgs, _, hmade, ans', heqAns, hexec⟩, hout⟩ := hrep
  cases heqAns
  obtain ⟨task0, sp0, ht0, hs0, d, choice, _, rfl, rfl⟩ := hout
  have hkeep := ReadCheckpoint.Mmap.chosen_keep d task0.space choice
  have hfields := ReadCheckpoint.Mmap.chosen_fields d task0.space choice
  have hsocks : (ReadCheckpoint.Mmap.chosenEffect x.machine.external task0.space d.file.file choice).kernel.sockets =
      x.machine.external.sockets := by
    simpa only [] using congrArg KernelData.sockets hkeep
  have hkvm := ReadCheckpoint.Mmap.chosen_noKvm d task0.space choice facts.kvm
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hnr, hargEq⟩ := madeCall_at_pending pend found phase hmade
  rw [hnr, hargEq]
  exact ⟨_, _, hexec, hfields.2.2.2.1, hfields.2.2.1, hfields.2.2.2.2.1, hkvm,
    fun id => by simp only [KernelData.socket?, hsocks]; exact facts.socketAbsent id⟩

private theorem seek_preserves {tid f site cont stack regs answers}
    {x z : LinuxUserProofs.VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (hrep : ∃ (_d : Seek.Description x.machine.external) (args : RawArguments),
      answers = [] ∧ MadeCall x.machine 8 (· = args) ∧
      args.arg1 = 3 ∧ args.arg2 = 0 ∧ (args.arg3 = 1 ∨ args.arg3 = 2)) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨d, args, rfl, hmade, harg1, harg2, hmode⟩ := hrep
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hnr, hargEq⟩ := madeCall_at_pending pend found phase hmade
  have hexec : Syscalls.execute x.machine.external 8 args [] profileCpu =
      .ok ⟨.returns (BitVec.ofNat 64 (Seek.position d args.arg3)), Seek.resulting d args.arg3, []⟩ :=
    (Seek.dispatch d args harg1 harg2 hmode facts.kvm [] profileCpu).trans (ite_eq_left rfl)
  have hmem := Seek.resultingMemory d args.arg3
  have hkvm : NoKvm (Seek.resulting d args.arg3) := by
    unfold Seek.resulting
    split
    · exact facts.kvm
    · exact noKvm_setOpenFileOffset facts.kvm _ _ _ (fun obj => by rw [d.file.targetIsFile]; intro h; cases h)
  have hsocks : (Seek.resulting d args.arg3).sockets = x.machine.external.sockets := by
    unfold Seek.resulting; split <;> rfl
  rw [hnr, hargEq]
  exact ⟨_, _, hexec, hmem.1, hmem.2.1, hmem.2.2.2.2.1, hkvm,
    fun id => by simp only [KernelData.socket?, hsocks]; exact facts.socketAbsent id⟩

private theorem readFile_preserves {tid f site cont stack regs answers}
    {x z : LinuxUserProofs.VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (hrep : ∃ (a : ReadFile.Activation) (start : KernelData),
      ReadFile.TimerReady a ∧ TimersExpired (ReadRequest.prepared a.caller a.buf) start ∧
      PhaseChanged start x.machine.external tid ∧
      MadeCall x.machine (if word a.caller.args 2 = 1 then 0 else 19) (fun args =>
        args.arg1 = a.fd.signExtend 64 ∧
        args.arg2 = (if word a.caller.args 2 = 1 then a.buf else ReadRequest.vector a.caller) ∧
        args.arg3 = (if word a.caller.args 2 = 1 then 1024 else 2) ∧
        Spec.Llama2c.ttyArgsOk (if word a.caller.args 2 = 1 then 0 else 19) args = true)) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨a, start, hready, hexp, hph, hmade⟩ := hrep
  obtain ⟨env, _, _, _⟩ := a.source.pendingAfter hready.input hexp hph pend.current
  apply reply_rsp_and_facts_of_keptTasks pend facts go
  intro task e found phase
  obtain ⟨hnr, harg1, harg2, harg3, _⟩ := madeCall_at_pending pend found phase hmade
  have hfd : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = env.file.file.descriptor := by
    rw [harg1, env.descriptor, BitVec.toNat_setWidth, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
    have limit := a.fd.isLt
    split <;> omega
  have hstep : ∃ val out, ReadFile.Outcome env.file a.buf a.size a.pages val out ∧
      Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val, out, []⟩ := by
    have hfilt := (facts.quiet.task pend.current found).filters
    rw [hnr]
    by_cases one : word a.caller.args 2 = 1
    · rw [ite_eq_left one] at harg2 harg3 ⊢
      rcases ReadFileScalar.everyReply env.file env.right env.contents env.scalar env.bufRange
          (Engine.syscallArguments e.context) hfd.symm harg2 harg3 env.noKvm answers with
        ⟨_, bad⟩ | ⟨val, out, eff, ran⟩
      · have hrej := Agrees.reply_input (img := image) (K := instrs.knows) pend.current found phase hfilt (by
          rw [hnr, ite_eq_left one]; exact bad)
        change (linuxUserVM image instrs.knows).step x (.reply answers) = .reject at hrej
        rw [hrej] at go; contradiction
      · obtain ⟨mem, proc⟩ := ReadFileScalar.memory env.file env.right
          (env.codeApart _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) eff
        exact ⟨val, out, ⟨ReadFile.Data.of_scalar _ (ReadFileScalar.exactBytes _ env.right env.contents eff) one,
          mem, proc⟩, ran⟩
    · rw [ite_eq_right one] at harg2 harg3 ⊢
      obtain ⟨r, known, _, _⟩ := ReadFileVector.resolve env.file a.buf a.space env.contents
      have two : (Engine.syscallArguments e.context).arg3.setWidth 32 = 2 := by rw [harg3]; rfl
      rcases ReadFileVector.everyReply env.file (env.vector one) (Engine.syscallArguments e.context)
          hfd harg2 two r known (env.independent _) env.left.writable env.right.writable env.nofile
          env.noKvm answers profileCpu with
        ⟨_, bad⟩ | ⟨val, out, eff, ran⟩
      · have hrej := Agrees.reply_input (img := image) (K := instrs.knows) pend.current found phase hfilt (by
          rw [hnr, ite_eq_right one]; exact bad)
        change (linuxUserVM image instrs.knows).step x (.reply answers) = .reject at hrej
        rw [hrej] at go; contradiction
      · obtain ⟨cur, tasks, spaces, code_, proc⟩ :=
          ReadFileVector.memory _ eff env.right.selected env.nofile env.codeApart
        exact ⟨val, out, ⟨ReadFile.Data.of_vector _ (ReadFileVector.exactBytes _ env.contents eff)
          env.left env.right env.separate, ⟨cur, tasks, spaces, code_⟩, proc⟩, ran⟩
  obtain ⟨val, out, hout, hexec⟩ := hstep
  have hkvm : NoKvm out := by
    cases hout.data with
    | error _ => exact facts.kvm
    | copied _ mid _ _ _ fr _ _ =>
      obtain ⟨_, eq⟩ := fr.eq
      have hmid : NoKvm mid := by rw [eq]; exact ⟨facts.kvm.files, facts.kvm.vms⟩
      exact noKvm_setOpenFileOffset hmid _ _ _ (fun obj => by rw [env.file.file.targetIsFile]; intro h; cases h)
  have hsocks : out.sockets = x.machine.external.sockets := by
    cases hout.data with
    | error _ => rfl
    | copied _ _ _ _ _ fr _ _ =>
      obtain ⟨_, eq⟩ := fr.eq
      change (KernelData.setOpenFileOffset _ _ _ _).sockets = _
      rw [eq]; rfl
  exact ⟨val, out, hexec, hout.memory.1, hout.memory.2.1, hout.processes, hkvm,
    fun id => by simp only [KernelData.socket?, hsocks]; exact facts.socketAbsent id⟩

private theorem withBacking_timers {k m} (hist : TimersExpired k m) (b : BackingStore) :
    TimersExpired { k with backing := b } { m with backing := b } := by
  induction hist with
  | refl => exact .refl _
  | expire time found target armed _ ih => exact .expire time found target armed ih

private theorem open_preserves {l : Launch} {c : Regs × KernelData}
    {tid f site cont stack regs answers} {x z : LinuxUserProofs.VM.State image}
    (hready0 : Musl.ReadyKeptApart (fun k => Musl.OpenReady k (Musl.openArguments c.1))
      c.2 [Musl.wrapperFrame c.1 Musl.openDepth])
    (room : OpenEntry.KernelRoom c.2 (word c.1 7) false)
    (fs : c.2.fileSystem = l.initial.external.fileSystem)
    (flags : word c.1 6 = 0)
    (apart : Apart c.2 (word c.1 7) 8 (Musl.wrapperFrame c.1 Musl.openDepth).1
      (Musl.wrapperFrame c.1 Musl.openDepth).2)
    (curC : c.2.current = some tid)
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (hrep : ∃ value k',
      Musl.CallsKeptApart c.2 x.machine.external tid id [Musl.wrapperFrame c.1 Musl.openDepth] ∧
      Musl.CallReplied x.machine (.reply answers) Open.number (· = Musl.openArguments c.1) value k') :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨value, k', before, ⟨rawArgs, rfl, hmade, ans', heqAns, hexec⟩⟩ := hrep
  cases heqAns
  obtain ⟨task0, phase0, kMid, found0, hist, hs⟩ := before.1
  have loads := before.2
  let b := x.machine.external.backing
  let k₀ : KernelData := { c.2 with backing := b }
  have sp₀ : (c.2.setTask tid { task0 with phase := phase0 }).currentSpace? = c.2.currentSpace? :=
    currentSpace_setTask_of_found _ tid task0 _ found0 rfl
  have spS : x.machine.external.currentSpace? = c.2.currentSpace? := by
    rw [hs]; exact hist.memory.1.trans sp₀
  have kept : Musl.KeptApart c.2 k₀ [Musl.wrapperFrame c.1 Musl.openDepth] := by
    refine ⟨⟨b, rfl⟩, fun a low ap => ?_⟩
    rw [Musl.memLoad_of_memory (b := k₀) (a := x.machine.external) spS.symm rfl]
    exact loads a low ap
  have ready₀ := hready0 k₀ kept
  have ready : Musl.OpenReady x.machine.external (Musl.openArguments c.1) := by
    have h := openReady_setTask (k := k₀) curC found0 phase0 ready₀
    have H := (Musl.openReadyKept (Musl.openArguments c.1)).along (withBacking_timers hist b) h
    rw [hs]; exact H
  have path := room.path
  have low := path.low
  have load : memLoad x.machine.external (word c.1 7) 64 = memLoad c.2 (word c.1 7) 64 :=
    loads _ (by unfold AddressSpace.userAddressLimit at low; unfold Memory.userLimit; omega)
      (fun w hw => List.mem_singleton.mp hw ▸ apart)
  have spaceS : Memory.space x.machine.external = room.space := by
    simp only [Memory.space, spS, room.selected, Option.getD_some]
  have spaceC : Memory.space c.2 = room.space := by
    simp only [Memory.space, room.selected, Option.getD_some]
  have bytes := (PathBytes.ofWord path).ofLoad spaceC spaceS load
  have flagsRO : (Musl.openArguments c.1).arg2 = Spec.Llama2c.openFlagsRO := by
    change BitVec.signExtend 64 ((c.1[6].get 64).setWidth 32 ||| OpenFlags.O_LARGEFILE) = _
    have fl : c.1[6].get 64 = 0 := flags
    rw [fl]; decide
  have rel := PathBytes.checkpointRelease l x.machine.external
    (by rw [hs]; exact (expiredFileFrame hist).1.trans fs)
    (by rw [hs]; change kMid.hostFacts.fileIdentitiesMapped = _; rw [(expiredFileFrame hist).2.1]; exact room.mapped)
    (Musl.openArguments c.1) flagsRO (fun sp sel => by
      obtain rfl := Option.some.inj (sel.symm.trans (spS.trans room.selected)); exact bytes)
  rcases OpenLookup.every (OpenLookup.Ready.ofRegistry ready) rel facts.kvm answers profileCpu with
    ⟨_, bad⟩ | ⟨val', dst', reply, ran'⟩
  · rw [hexec] at bad; cases bad
  · rw [hexec] at ran'
    obtain ⟨_, _, _, _, _, hres⟩ := reply
    apply reply_rsp_and_facts_of_keptTasks pend facts go
    intro task e found phase
    obtain ⟨hnr, hargEq⟩ := madeCall_at_pending pend found phase hmade
    rw [hnr, hargEq]
    cases ran'
    rcases hres with ⟨_, _, rfl⟩ | ⟨fd', hlow, rfl, rfl⟩
    · exact ⟨value, x.machine.external, hexec, rfl, rfl, rfl, facts.kvm, facts.socketAbsent⟩
    · exact ⟨_, _, hexec, rfl, rfl, rfl,
        OpenLookup.Result.noKvm (.inr ⟨fd', hlow, rfl, rfl⟩) facts.kvm, facts.socketAbsent⟩

/-! ## 4. Unconditional `Interior.Walked` and `GenericRankedReturn` for all five non-heap calls -/

private theorem fread_history_replies {c n m log} (h : Fread.Timer.History c n m log) :
    ∀ r ∈ log, ∃ (a : ReadFile.Activation) (start : KernelData) (tid : Tid),
      ReadFile.TimerReady a ∧ TimersExpired (ReadRequest.prepared a.caller a.buf) start ∧
      PhaseChanged start r.1.external tid ∧
      r.1.external.current = some tid ∧
      (∃ ans, r.2 = .reply ans) ∧
      MadeCall r.1 (if word a.caller.args 2 = 1 then 0 else 19) (fun args =>
        args.arg1 = a.fd.signExtend 64 ∧
        args.arg2 = (if word a.caller.args 2 = 1 then a.buf else ReadRequest.vector a.caller) ∧
        args.arg3 = (if word a.caller.args 2 = 1 then 1024 else 2) ∧
        Spec.Llama2c.ttyArgsOk (if word a.caller.args 2 = 1 then 0 else 19) args = true) := by
  induction h with
  | start _ => intro r hr; cases hr
  | next _ step _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact ih r h1
    · obtain ⟨start, _, hexp, hpostFrom, _, _⟩ := step.result
      obtain ⟨_, _, before, ans, tid, _, _, _, _, _, hlog, hcur, hph, hmade, _, _, _, _, _, _⟩ := hpostFrom
      rw [hlog] at h2
      obtain rfl := List.mem_singleton.mp h2
      exact ⟨_, start, tid, step.ready, hexp, hph, hcur, ⟨ans, rfl⟩, hmade⟩

/-- Unconditional generic closure walk for `fread` on `checkpointNoHeapClosure`,
    discharged directly from `stdio_admitted_walk_mayFault`. -/
theorem freadWalked
    {l : Launch} {entry : List Decision} {start : LinuxUserProofs.VM.State image}
    {stack : List (Frame KernelData)} {c : Call} {args : Regs} {t : Thread KernelData}
    (pre : freadSpec.pre c args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "fread" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked checkpointNoHeapClosure l entry start stack := by
  let R (r : KernelState × Decision) : Prop :=
    ∃ (a : ReadFile.Activation) (st : KernelData) (tid : Tid),
      ReadFile.TimerReady a ∧ TimersExpired (ReadRequest.prepared a.caller a.buf) st ∧
      PhaseChanged st r.1.external tid ∧ r.1.external.current = some tid ∧
      MadeCall r.1 (if word a.caller.args 2 = 1 then 0 else 19) (fun args =>
        args.arg1 = a.fd.signExtend 64 ∧
        args.arg2 = (if word a.caller.args 2 = 1 then a.buf else ReadRequest.vector a.caller) ∧
        args.arg3 = (if word a.caller.args 2 = 1 then 1024 else 2) ∧
        Spec.Llama2c.ttyArgsOk (if word a.caller.args 2 = 1 then 0 else 19) args = true)
  refine stdio_admitted_walk_mayFault checkpointNoHeapClosure fread_mem_noHeap
    Fread.Timer.regular_contract pre quiet kvm
    (fun _ _ h => h.elim) (fun _ _ _ h => h.elim)
    (fun _ _ _ _ => EpilogueFpAt.vacuous checkpointNoHeapClosure_noEp)
    (replyOk_of_trace (S := Fread.Timer.regularSpec) (R := R)
      (fun o rs hpost r hr => by
        obtain ⟨nom, _, hres, _, _, _⟩ := hpost
        cases hres with
        | full hist _ | sticky hist _ _ _ =>
          obtain ⟨a, st, tid, h1, h2, h3, h4, _, h5⟩ := fread_history_replies hist r hr
          exact ⟨a, st, tid, h1, h2, h3, h4, h5⟩
        | stopped hist _ step _ _ _ =>
          rcases List.mem_append.mp hr with h1 | h2
          · obtain ⟨a, st, tid, k1, k2, k3, k4, _, k5⟩ := fread_history_replies hist r h1
            exact ⟨a, st, tid, k1, k2, k3, k4, k5⟩
          · obtain ⟨st, _, hexp, hpostFrom, _, _⟩ := step.result
            obtain ⟨_, _, before, ans, tid, _, _, _, _, _, hlog, hcur, hph, hmade, _, _, _, _, _, _⟩ := hpostFrom
            rw [hlog] at h2
            obtain rfl := List.mem_singleton.mp h2
            exact ⟨_, st, tid, step.ready, hexp, hph, hcur, hmade⟩)
      (fun _ _ h => h.elim) (fun _ _ _ h => h.elim)
      (fun _ pend factsX go _ hr => by
        obtain ⟨a, st, tid, h1, h2, h3, h4, h5⟩ := hr
        obtain rfl := Option.some.inj (h4.symm.trans pend.current)
        exact readFile_preserves pend factsX go ⟨a, st, h1, h2, h3, h5⟩))
    enter ag run only floor sockets zombies

theorem freadRankedReturn
    {l : Launch} {entry : List Decision} {start : LinuxUserProofs.VM.State image}
    {stack : List (Frame KernelData)} {c : Call} {args : Regs} {t : Thread KernelData}
    (pre : freadSpec.pre c args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "fread" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    GenericRankedReturnLogged l entry start stack freadSpec c :=
  noFaultSpec_rankedReturn
    (freadWalked pre quiet kvm enter ag run only floor sockets zombies)
    Fread.Timer.regular_contract (fun _ _ _ _ _ _ h => h) pre enter run only (fun _ _ h => h.elim)

/-- Unconditional generic closure walk for `fseek` on `checkpointNoHeapClosure`. -/
theorem fseekWalked
    {l : Launch} {entry : List Decision} {start : LinuxUserProofs.VM.State image}
    {stack : List (Frame KernelData)} {a : Fseek.Activation} {args : Regs} {t : Thread KernelData}
    (pre : fseekSpec.pre a args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "fseek" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked checkpointNoHeapClosure l entry start stack := by
  let R (r : KernelState × Decision) : Prop :=
    ∃ (d : Seek.Description r.1.external) (sargs : RawArguments),
      r.2 = .reply [] ∧ MadeCall r.1 8 (· = sargs) ∧
      sargs.arg1 = 3 ∧ sargs.arg2 = 0 ∧ (sargs.arg3 = 1 ∨ sargs.arg3 = 2)
  refine stdio_admitted_walk_mayFault checkpointNoHeapClosure fseek_mem_noHeap
    Fseek.Public.Timer.contract pre quiet kvm
    (fun _ _ h => h.elim) (fun _ _ _ h => h.elim)
    (fun _ _ _ _ => EpilogueFpAt.vacuous checkpointNoHeapClosure_noEp)
    (replyOk_of_trace (S := Fseek.Public.Timer.spec) (R := R)
      (fun o rs hpost r hr => by
        obtain ⟨⟨_, _, inner, tail, _, _, _, child, eq, mid, hchild, hseek, _⟩, _⟩ := hpost
        obtain ⟨_, _, _, before, tid, sargs, st, hexp, hph, hcur, hlog, hmade, h1, h2, h3, _, _, _⟩ := hseek
        rw [hlog] at hr
        obtain rfl := List.mem_singleton.mp hr
        have hwh : (word child.args 2).setWidth 32 = 2 :=
          hchild.mode.trans ((congrArg (BitVec.setWidth 32) tail.whence).trans pre.2.whence)
        have hmode : sargs.arg3 = 2 := by
          change sargs.arg3 = BitVec.signExtend 64 ((word child.args 2).setWidth 32) at h3
          rw [h3, hwh]; rfl
        exact ⟨(Seek.Timer.afterExpiry (Fseek.seekAct child eq (Fseek.Public.childActivation a inner).desc).desc hexp).afterPhase hph hcur,
          sargs, rfl, hmade, h1, h2, .inr hmode⟩)
      (fun _ _ h => h.elim) (fun _ _ _ h => h.elim)
      (fun _ pend factsX go _ hr => by
        obtain ⟨d, sargs, hans, hmade, h1, h2, hmode⟩ := hr
        cases hans
        exact seek_preserves pend factsX go ⟨d, sargs, rfl, hmade, h1, h2, hmode⟩))
    enter ag run only floor sockets zombies

theorem fseekRankedReturn
    {l : Launch} {entry : List Decision} {start : LinuxUserProofs.VM.State image}
    {stack : List (Frame KernelData)} {a : Fseek.Activation} {args : Regs} {t : Thread KernelData}
    (pre : fseekSpec.pre a args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "fseek" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    GenericRankedReturnLogged l entry start stack fseekSpec a :=
  noFaultSpec_rankedReturn
    (fseekWalked pre quiet kvm enter ag run only floor sockets zombies)
    Fseek.Public.Timer.contract (fun _ _ _ _ _ _ h => h) pre enter run only (fun _ _ h => h.elim)

/-- Unconditional generic closure walk for `ftell` on `checkpointNoHeapClosure`. -/
theorem ftellWalked
    {l : Launch} {entry : List Decision} {start : LinuxUserProofs.VM.State image}
    {stack : List (Frame KernelData)} {a : Ftell.Activation} {args : Regs} {t : Thread KernelData}
    (pre : ftellSpec.pre a args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "ftell" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked checkpointNoHeapClosure l entry start stack := by
  let R (r : KernelState × Decision) : Prop :=
    ∃ (d : Seek.Description r.1.external) (sargs : RawArguments),
      r.2 = .reply [] ∧ MadeCall r.1 8 (· = sargs) ∧
      sargs.arg1 = 3 ∧ sargs.arg2 = 0 ∧ (sargs.arg3 = 1 ∨ sargs.arg3 = 2)
  refine stdio_admitted_walk_mayFault checkpointNoHeapClosure ftell_mem_noHeap
    Ftell.Public.Timer.contract pre quiet kvm
    (fun _ _ h => h.elim) (fun _ _ _ h => h.elim)
    (fun _ _ _ _ => EpilogueFpAt.vacuous checkpointNoHeapClosure_noEp)
    (replyOk_of_trace (S := Ftell.Public.Timer.spec) (R := R)
      (fun o rs hpost r hr => by
        obtain ⟨⟨_, _, inner, tail, _, _, _, child, eq, mid, hchild, hseek, _⟩, _⟩ := hpost
        obtain ⟨_, _, _, before, tid, sargs, st, hexp, hph, hcur, hlog, hmade, h1, h2, h3, _, _, _⟩ := hseek
        rw [hlog] at hr
        obtain rfl := List.mem_singleton.mp hr
        have hmode : sargs.arg3 = 1 := by
          change sargs.arg3 = BitVec.signExtend 64 ((word child.args 2).setWidth 32) at h3
          rw [h3, hchild.mode]; rfl
        exact ⟨(Seek.Timer.afterExpiry (Ftell.seekActivation child eq (Ftell.Public.childActivation a inner).desc).desc hexp).afterPhase hph hcur,
          sargs, rfl, hmade, h1, h2, .inl hmode⟩)
      (fun _ _ h => h.elim) (fun _ _ _ h => h.elim)
      (fun _ pend factsX go _ hr => by
        obtain ⟨d, sargs, hans, hmade, h1, h2, hmode⟩ := hr
        cases hans
        exact seek_preserves pend factsX go ⟨d, sargs, rfl, hmade, h1, h2, hmode⟩))
    enter ag run only floor sockets zombies

theorem ftellRankedReturn
    {l : Launch} {entry : List Decision} {start : LinuxUserProofs.VM.State image}
    {stack : List (Frame KernelData)} {a : Ftell.Activation} {args : Regs} {t : Thread KernelData}
    (pre : ftellSpec.pre a args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "ftell" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    GenericRankedReturnLogged l entry start stack ftellSpec a :=
  noFaultSpec_rankedReturn
    (ftellWalked pre quiet kvm enter ag run only floor sockets zombies)
    Ftell.Public.Timer.contract (fun _ _ _ _ _ _ h => h) pre enter run only (fun _ _ h => h.elim)

/-- Unconditional generic closure walk for read-only checkpoint `open`
    (`O_RDONLY`, flags = 0) on `checkpointNoHeapClosure`. -/
theorem reopenWalked
    {l : Launch} {entry : List Decision} {start : LinuxUserProofs.VM.State image}
    {stack : List (Frame KernelData)} {c : Regs × KernelData} {args : Regs} {t : Thread KernelData}
    (pre : openSpec.pre c args start.machine.external)
    (room : OpenEntry.KernelRoom c.2 (word c.1 7) false)
    (fs : c.2.fileSystem = l.initial.external.fileSystem)
    (flags : word c.1 6 = 0)
    (apart : Apart c.2 (word c.1 7) 8 (Musl.wrapperFrame c.1 Musl.openDepth).1
      (Musl.wrapperFrame c.1 Musl.openDepth).2)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "open" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked checkpointNoHeapClosure l entry start stack := by
  let R (r : KernelState × Decision) : Prop :=
    ∃ tid value k',
      c.2.current = some tid ∧
      Musl.CallsKeptApart c.2 r.1.external tid id [Musl.wrapperFrame c.1 Musl.openDepth] ∧
      Musl.CallReplied r.1 r.2 Open.number (· = Musl.openArguments c.1) value k'
  refine stdio_admitted_walk_mayFault checkpointNoHeapClosure open_mem_noHeap
    openRawContract pre quiet kvm
    (fun _ _ h => h.elim) (fun h => by cases h)
    (fun _ _ _ _ => EpilogueFpAt.vacuous checkpointNoHeapClosure_noEp)
    (replyOk_of_trace (S := Musl.openSpec code) (R := R)
      (fun o rs hpost r hr => by
        obtain ⟨⟨tid, s, d, value, k', hcurC, hkept, hrep, hbranch⟩, _⟩ := hpost
        rcases hbranch with ⟨hclo, _⟩ | ⟨_, hrs, _⟩
        · have fl : c.1[6].get 64 = 0 := flags
          have h1 := hclo.1
          simp only [Musl.openFlags] at h1
          rw [fl] at h1
          exact absurd h1 (by decide)
        · rw [hrs] at hr
          obtain rfl := List.mem_singleton.mp hr
          exact ⟨tid, value, k', hcurC, hkept, hrep⟩)
      (fun _ _ h => h.elim) (fun h => by cases h)
      (fun _ pend factsX go _ hr => by
        obtain ⟨tid, value, k', hcurC, hkept, hrep⟩ := hr
        obtain ⟨rfl, hmemC, _, _, hready0⟩ := pre
        have hcurStart : start.machine.external.current = some tid := hmemC.symm ▸ hcurC
        obtain rfl := Option.some.inj (hcurStart.symm.trans run.current)
        rw [hmemC] at hready0
        exact open_preserves hready0 room fs flags apart hcurC pend factsX go ⟨value, k', hkept, hrep⟩))
    enter ag run only floor sockets zombies

theorem reopenRankedReturn
    {l : Launch} {entry : List Decision} {start : LinuxUserProofs.VM.State image}
    {stack : List (Frame KernelData)} {c : Regs × KernelData} {args : Regs} {t : Thread KernelData}
    (pre : openSpec.pre c args start.machine.external)
    (room : OpenEntry.KernelRoom c.2 (word c.1 7) false)
    (fs : c.2.fileSystem = l.initial.external.fileSystem)
    (flags : word c.1 6 = 0)
    (apart : Apart c.2 (word c.1 7) 8 (Musl.wrapperFrame c.1 Musl.openDepth).1
      (Musl.wrapperFrame c.1 Musl.openDepth).2)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "open" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    GenericRankedReturnLogged l entry start stack openSpec c :=
  noFaultSpec_rankedReturn
    (reopenWalked pre room fs flags apart quiet kvm enter ag run only floor sockets zombies)
    openRawContract (fun h => by cases h) pre enter run only (fun _ _ h => h.elim)

/-- Unconditional generic closure walk for `__mmap` on `checkpointNoHeapClosure`. -/
theorem mmapWalked
    {l : Launch} {entry : List Decision} {start : LinuxUserProofs.VM.State image}
    {stack : List (Frame KernelData)} {a : Mmap.MmapFile.Activation} {args : Regs} {t : Thread KernelData}
    (pre : mmapSpec.pre a args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "__mmap" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked checkpointNoHeapClosure l entry start stack := by
  let R (r : KernelState × Decision) : Prop :=
    ∃ value k',
      Musl.CallReplied r.1 r.2 Mmap.number (MmapRaw a.caller.args) value k' ∧
      Mmap.MmapFile.FileOutcome r.1.external a.src.file.file value k'
  refine stdio_admitted_walk_mayFault checkpointNoHeapClosure mmap_mem_noHeap
    Mmap.MmapFile.mmapFileTimer_satisfies pre quiet kvm
    (fun _ _ h => h.elim) (fun h => by cases h)
    (fun _ _ _ _ => EpilogueFpAt.vacuous checkpointNoHeapClosure_noEp)
    (replyOk_of_trace (S := Mmap.MmapFile.timerFileSpec) (R := R)
      (fun o rs hpost r hr => by
        obtain ⟨_, s, d, value, k', _, hrs, _, hrep, hout, _⟩ := hpost
        rw [hrs] at hr
        obtain rfl := List.mem_singleton.mp hr
        exact ⟨value, k', hrep, hout⟩)
      (fun _ _ h => h.elim) (fun h => by cases h)
      (fun _ pend factsX go _ hr => mmap_preserves (a := a) pend factsX go hr))
    enter ag run only floor sockets zombies

theorem mmapRankedReturn
    {l : Launch} {entry : List Decision} {start : LinuxUserProofs.VM.State image}
    {stack : List (Frame KernelData)} {a : Mmap.MmapFile.Activation} {args : Regs} {t : Thread KernelData}
    (pre : mmapSpec.pre a args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (enter : Thread.enterFn image "__mmap" args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t)
    (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + checkpointNoHeapClosure.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    GenericRankedReturnLogged l entry start stack mmapSpec a :=
  noFaultSpec_rankedReturn
    (mmapWalked pre quiet kvm enter ag run only floor sockets zombies)
    Mmap.MmapFile.mmapFileTimer_satisfies (fun h => by cases h) pre enter run only (fun _ _ h => h.elim)

/-! ## 5. Scoped handoff and CPS builders (discharging `SiteFacts`, `NoEntry`, and `WalkReceipts`) -/

/-- Build `ScopedFileCallHandoff physical True l .weights (Here carry l .weights) budget`
    for any non-heap call in `checkpointNoHeapClosure`. `SiteFacts`,
    `¬ Here carry l .weights`, `OrdinaryTravel.NoEntry` (`Walked.noEntry`), and
    `CallLegs.WalkReceipts` (`Walked.walkReceipts_of_noEntry`) are all discharged
    automatically from `checkpointNoHeapClosure_excludesHeap`. -/
theorem checkpointNoHeapScopedHandoff
    {physical : KernelState → Prop} {l : Launch} {budget : Nat}
    {S : CallsSpec false} {c : S.Ctx} {ds : List Decision}
    {x : LinuxUserProofs.VM.State image} {outer : List (Frame KernelData)}
    (walk : Walked checkpointNoHeapClosure l ds x outer)
    (ranked : GenericRankedReturnLogged l ds x outer S c)
    (Inv : List Decision → LinuxUserProofs.VM.State image → Prop)
    (initInv : Inv [] x)
    (ex0 : (Ladder.trace P l.initial ds).ending = .exhausted)
    (at0 : atPrefix l ds = x.machine)
    (stepInv : ∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
      Inv p y → ¬ Here Concrete.carry l .weights y.machine →
      (linuxUserVM image instrs.knows).step y d = .next z [] → Inv (p ++ [d]) z)
    (invPhysical : ∀ {p y}, Inv p y → physical y.machine)
    (invKernel : ∀ {p y}, Inv p y → KernelFacts l y.machine)
    (safe : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      Spec.Llama2c.Safe l.initial y.machine l.tid l.ports)
    (pipes : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ Here Concrete.carry l .weights y.machine → PipeRow l y.machine)
    (observeOther : ∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
      Inv p y → ¬ Here Concrete.carry l .weights y.machine → ¬ PipeReplyAt l y.machine d →
      (linuxUserVM image instrs.knows).step y d = .next z [] → Observed l y.machine d)
    (quiet : ∀ {p y d}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      External d → Engine.step P y.machine d = .reject ∨
      ∃ file answers z, d = .trigger file answers ∧
        (linuxUserVM image instrs.knows).step y d = .next z [] ∧
        ExpiryContinuation l (Here Concrete.carry l .weights) z.machine budget)
    (reads : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ Here Concrete.carry l .weights y.machine → PendingReadOpen y.machine l.tid)
    (calls : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ Here Concrete.carry l .weights y.machine → PendingCallAllowed y.machine l.tid) :
    ScopedFileCallHandoff physical True l .weights (Here Concrete.carry l .weights) budget S c ds x outer :=
  scopedFileCallHandoff_of_walk walk ranked Inv initInv ex0 at0 stepInv invPhysical invKernel
    (fun _ => checkpointNoHeapClosure_excludesHeap) safe pipes observeOther
    (fun inside _ _ => (checkpointNoHeap_siteFacts walk inside).1)
    (fun inside _ atW => ((checkpointNoHeap_siteFacts walk inside).2 atW).elim)
    quiet (fun h => (h trivial).elim) reads calls

/-- Play any non-heap reader call in `checkpointNoHeapClosure` via
    `scopedToCutAndSites`, delivering `NoEntry`, `WalkReceipts`, `SiteFacts`,
    and `IndexedToCut` simultaneously. -/
theorem checkpointNoHeapScopedToCut
    {physical : KernelState → Prop} {l : Launch} {budget suffix : Nat}
    {f : Sym} {S : CallsSpec false} {c : S.Ctx} {v : Regs}
    {ds : List Decision} {x : LinuxUserProofs.VM.State image} {t : Thread KernelData}
    {outer : List (Frame KernelData)}
    (handoff : ScopedFileCallHandoff physical True l .weights (Here Concrete.carry l .weights) budget S c ds x outer)
    (contract : SatisfiesCalls image f S)
    (pre : S.pre c v x.machine.external)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (enter : Thread.enterFn image f v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (atX : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (room : budget ≤ suffix)
    (resume : ∀ I : List Decision → LinuxUserProofs.VM.State image → Prop,
      (∀ {p y}, I p y → physical y.machine ∧ KernelFacts l y.machine ∧
        Agrees instrs.lifting y ∧ CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p) ∧
        OrdinaryTravel.NoEntry l ds (ds ++ p)) →
      IndexedResume l instrs .weights (Here Concrete.carry l .weights) ds ds I S c outer suffix) :
    IndexedToCut l .weights (Here Concrete.carry l .weights) ds x.machine
      (suffix + 1 + callsBudget image f S (S.size c)) := by
  obtain ⟨I, h, startInv, hbud, facts⟩ := handoff
  obtain ⟨t', en, game⟩ := contract.budget (S.size c) c v x.machine.external (Nat.le_refl _) pre outer
  cases Option.some.inj (en.symm.trans enter)
  have body := game _ instrs.lifting l.tid run.current only _ ReplyHistory []
  exact scopedToCutAndSites h body ex atX startInv ag run only
    (Nat.le_trans hbud room) noExit
    (resume I (fun hi => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := facts hi
      exact ⟨h1, h2, h3, h4, h5 trivial⟩))

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointClosure
