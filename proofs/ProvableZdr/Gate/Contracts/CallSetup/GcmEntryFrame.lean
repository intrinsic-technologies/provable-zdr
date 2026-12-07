import ProvableZdr.Gate.Contracts.CallSetup.GcmPlacement
import ProvableZdr.Gate.Contracts.CallSetup.GcmArguments
import ProvableZdr.Gate.Contracts.CallSetup.SealFrame
import ProvableZdr.Gate.Contracts.CallSetup.LoadedMap
import ProvableZdr.Gate.Contracts.CallSetup.Processor
import ProvableZdr.Gate.Proof.Crypto.Slices

namespace ProvableZdr.Gate.Proof.CallSetup
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserProofs Crypto X86 Prelude AesGcm.Spec.Program

/-- Values left by the caller's instructions. The shared stack cut and the
hardware-pushed return word are recovered from the CALL edge itself. -/
structure GcmRegisters (site : GcmSite) (s : KernelState) : Prop where
  key : reg s .rdi = site.placement.key
  nonce : reg s .rsi = site.placement.nonce
  aad : reg s .rdx = site.placement.aad
  aadSize : reg s .rcx = site.placement.aadSize
  output : reg s .r8 = site.placement.buf
  length : reg s .r9 ≤ site.placement.maxLength
  direction : s.RFLAGS.DF = 0

theorem GcmRegisters.pushed {site h e ret} (f : GcmRegisters site e.before)
    (m : Control.MachineControl h e.before) (c : CryptoCall .aesGcm e ret) :
    GcmRegisters site e.after := by
  have push := call_push m c
  exact ⟨(push.registers .rdi (by decide)).trans f.key, (push.registers .rsi (by decide)).trans f.nonce,
    (push.registers .rdx (by decide)).trans f.aad, (push.registers .rcx (by decide)).trans f.aadSize,
    (push.registers .r8 (by decide)).trans f.output, (push.registers .r9 (by decide)).symm ▸ f.length,
    push.df.trans f.direction⟩

private theorem mapped {h : List Edge} {e : Edge} (m : Control.MachineControl h e.before)
    (ref : KernelData.UserExecution e.before.external pid1) {a n} (range : GcmInputRange a n) :
    ∀ i : Fin n, readable e.after ref.space (BitVec.ofNat 64 (a+i.val)) := by
  obtain ⟨_,small,empty | ro | bss⟩ := range
  · subst n; intro i; exact i.elim0
  · have pid : e.before.external.task? pid1 = some ref.task := Option.get_mem ref.present
    have vm : e.before.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
    have vm0 := (m.images.taskSpace ref.task pid) ▸ vm
    let seg : LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩
    have member : seg ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    apply readable_range (by omega)
    intro addr lo hi
    have eq : seg.vaddr + (addr-0x407000) = addr := by change 0x407000 + _ = _; omega
    exact eq ▸ segment_present m.images vm0 member (by decide)
      (off := addr-0x407000) (by change _ < 0x318; omega)
  · exact call_bss m ref bss.1 bss.2

theorem gcm_observed {site h e ret} (m : Control.MachineControl h e.before)
    (c : CryptoCall .aesGcm e ret) (regs : GcmRegisters site e.after) :
    ∃ a : GcmInput, openOp.observed e.after a := by
  obtain ⟨_, _, ref, _, _⟩ := c.run
  have pid : e.before.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have vm : e.before.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have tables := (call_push m c).tables
  have rd {a n} (range : GcmInputRange a n) : inputReadable e.after ref.space a n := by
    refine ⟨Nat.le_trans (Nat.le_of_lt range.2.1) (by decide), fun i => ?_⟩
    have b := (mapped (e := e) m ref range i).2
    have low : a+i.val < 2^64 := by have := range.2.1; have := i.isLt; omega
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt low] using b
  apply gcm_arguments (task := ref.task) (space := ref.space) (by rw [tables]; exact pid) (by rw [tables]; exact vm)
  · rw [regs.key]; exact rd site.inputs.1
  · rw [regs.nonce]; exact rd site.inputs.2.1
  · rw [regs.aad,regs.aadSize]; exact rd site.inputs.2.2
  · rw [regs.output]
    have ob := site.output regs.length
    exact rd ⟨by omega, by omega, Or.inr (Or.inr ⟨ob.1,by omega⟩)⟩

/-- The caller's register facts give a common snapshot for the certificate,
the output footprint, and the seal capacity word. -/
theorem gcm_entry_frame {h e ret} (site : GcmSite) (m : Control.MachineControl h e.before)
    (c : CryptoCall .aesGcm e ret) (pc : e.before.RIP.toNat = site.pc)
    (regs : GcmRegisters site e.after) (routine : Routine) (budget : routine.minStackBytes = 2976)
    (tag : (if e.after.RIP.toNat = 0x30001380 then 16 else 0) = site.tagBytes)
    (a : GcmInput) (obs : openOp.observed e.after a) :
    ∃ (r : Machine.RamState) (v : EntryView e.after r), MachineReady r ∧ Footprint v .aesGcm ∧
      GcmLayout v routine a.aad (a.data.size + site.tagBytes) site.returnBytes ∧
      (∀ n, wordAt e.after (reg e.after .rsp+8) n → ValidStackArgument r n) := by
  obtain ⟨_, _, ref, _, _⟩ := c.run
  have tables := (call_push m c).tables
  have pid : e.after.external.task? pid1 = some ref.task := by rw [tables]; exact Option.get_mem ref.present
  have vm : e.after.external.space? ref.task.space = some ref.space := by
    rw [tables]; exact Option.get_mem ref.spacePresent
  let r := entryState e.after (snapshot ref.space e.after.external.backing)
  have df : r.RFLAGS.DF = e.after.RFLAGS.DF := (entry_direction _ _).trans regs.direction.symm
  have pages := reserved_pages m c ref
  let v : EntryView e.after r := entryView (r := r) pid vm rfl rfl rfl df pages
  have val (g : Syntax.Reg) : (r.regValue g).toNat = reg e.after g := congrArg BitVec.toNat (v.registers g)
  have source : e.before.RIP = BitVec.ofNat 64 site.pc := by apply BitVec.toNat_inj.mp; rw [← pc]; simp
  have rsp : reg e.after .rsp = site.sp := by
    rw [(call_stack m c).2,source]; cases site <;> decide
  have sp := (val .rsp).trans rsp
  have key := (val .rdi).trans regs.key
  have nonce := (val .rsi).trans regs.nonce
  have label := (val .rdx).trans regs.aad
  have output := (val .r8).trans regs.output
  obtain ⟨_,_,_,_,_,alen,_,dlen⟩ := obs
  have count := alen.symm.trans regs.aadSize
  have len : a.data.size ≤ site.placement.maxLength := dlen ▸ regs.length
  have ob := site.output len
  have out : CryptoImage.aesGcm.output e.after = (site.placement.buf, a.data.size+site.tagBytes) := by
    change (reg e.after .r8,reg e.after .r9 + _) = _
    rw [regs.output,dlen,tag]
  have enough : reg e.after .rsp + 8 ≤ 2^32 := by rw [rsp]; cases site <;> decide
  have bounds := site.inputs
  have input {p n} (ok : GcmInputRange p n) : ReadRegion v ⟨p,n⟩ :=
    ⟨ok.1, ok.2.1, mapped (e := e) m ref ok⟩
  have bss {p n} (lo : 0x408000 ≤ p) (hi : p+n ≤ 0x554728) : v.Covers ⟨p,n⟩ := call_bss m ref lo hi
  have space : ∀ addr, CryptoBridge.inRange (CryptoImage.aesGcm.output e.after) addr →
      CryptoBridge.inRange (0x408000,0x14c728) addr := by
    rw [out]; intro addr ⟨lo,hi⟩
    exact ⟨Nat.le_trans ob.1 lo, Nat.lt_of_lt_of_le hi ob.2⟩
  have foot : Footprint v .aesGcm := footprint (r := r) c pid vm rfl rfl rfl df pages enough space (by
    rw [out]; exact bss ob.1 ob.2)
  refine ⟨r,v,machineReady _ _ (snapshot_tables rfl (entry_cr3 _ _)),foot,?_,?_⟩
  · refine ⟨⟨entry_direction _ _⟩, aes_loaded (call_images m c ref), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [keyRegion,registerRegion,key] using input bounds.1
    · simpa only [nonceRegion,registerRegion,nonce] using input bounds.2.1
    · simpa only [associatedDataRegion,registerRegion,label,count] using input bounds.2.2
    · simp only [InPlace.outputRegion,registerRegion,output]
      exact input ⟨by omega,by omega,Or.inr (Or.inr ob)⟩
    · rw [budget]
      unfold Stack.Valid Stack.region Stack.returnSlot Stack.NoUnderflow
      rw [sp]
      refine ⟨?_,v.allocated (bss ?_ ?_),?_,?_⟩ <;> cases site <;> simp only [MemoryRegion.Bounded, MemoryRegion.Aligned, GcmSite.sp, Stack.returnAddressBytes, Stack.callAlignment] <;> decide
    · rw [budget]
      exact site.separation sp key nonce label count output len
    · have rb := return_pc c
      have low : (BitVec.ofNat 64 ret).toNat = ret := Nat.mod_eq_of_lt (by omega)
      refine ⟨BitVec.ofNat 64 ret,?_,by rw [low]; change ret < 2^32; omega, aes_outside (by rw [low]; omega)⟩
      simpa only [Stack.returnSlot, Stack.returnAddressBytes, val] using v.word (return_word c)
        (by simpa only [Stack.returnSlot, Stack.returnAddressBytes, val] using foot.returnSlot)
  · intro n word
    simp only [ValidStackArgument, stackArgumentRegion, val]
    refine ⟨?_, v.word word (bss ?_ ?_)⟩ <;> rw [rsp] <;> cases site <;> simp only [MemoryRegion.Bounded, MemoryRegion.Aligned, GcmSite.sp, Stack.returnAddressBytes, Stack.callAlignment] <;> decide

end ProvableZdr.Gate.Proof.CallSetup
