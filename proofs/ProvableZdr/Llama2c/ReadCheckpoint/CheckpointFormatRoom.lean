import ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24.DryHelpers
import ProvableZdr.Llama2c.Calls.FcloseStart
import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfDryEnd
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempPrepare
import ProvableZdr.Llama2c.Musl.Stdio.FwritexSetup

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Calls Mallocng Musl.Fmt Musl.Fmt.Scan Musl.Stdio.Vfprintf

/-- The format is saved 392 bytes below the real vfprintf stack pointer.
    Its slot lies outside the va_list copy and printf_core's 328-byte scratch. -/
theorem checkpointDryFrame {c d : Call} {out above} (w : Window c.mem c.rsp 1984 (above+224))
    (core : CoreChild c d 0) (mem : d.mem=dryMem c)
    (result : Musl.Fmt.Print.DryResult d (Musl.Fmt.Print.coreBase d) out) :
    KeptBytes c.mem out.store [(c.rsp-808,808)] ∧ memLoad out.store (savedFormat c) 64=word c.args 6 := by
  let B := c.rsp-808
  have sp : c.rsp=B+808#64 := by dsimp only [B]; bv_omega
  have fr : Region c.mem B 808 := ⟨w.readAt (k:=808) (by decide) (by omega),w.writeAt (k:=808) (by decide) (by decide),
    fun a b _ _ ne same => w.injective a b trivial trivial ne same⟩
  have atDry := dryFrame c
  have front : KeptBytes c.mem (dryMem c) [(B,808)] := by
    apply (KeptBytes.refl c.mem _).absorb atDry
    intro z hz; obtain ⟨i,addr,lo,hi,nz⟩ := Musl.Fmt.Print.vfDryRange sp hz
    have offset := toNat_add_ofNat fr.low (by omega : i<808)
    refine ⟨(B,808),List.mem_singleton_self _,?_,?_,fr.low⟩
    all_goals dsimp only; rw [addr,offset] <;> omega
  have start : Musl.Fmt.Print.coreBase d=B+64#64 := by unfold Musl.Fmt.Print.coreBase; rw [core.sp]; unfold coreSlot base; rw [sp]; bv_omega
  have scratch := result.2.2.2
  rw [start] at scratch
  have drySaved : memLoad (dryMem c) (B+416#64) 64=word c.args 6 := by
    have room := w.room (n:=52) c rfl rfl (by decide) (by omega)
    have addr : StackWords.slot c (49 : Vfprintf.Slot)=B+416#64 := by unfold StackWords.slot; rw [sp]; change B+808#64-392#64=B+416#64; bv_omega
    have load := StackWords.save_load c room 49 (Vfprintf.spills c) c.mem rfl (by
      intro z hz; simp only [Vfprintf.spills,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [Prod.fst] <;> decide)
    change memLoad (pushed c) (StackWords.slot c (49 : Vfprintf.Slot)) 64=word c.args 6 at load
    rw [addr] at load
    have view : Region (pushed c) B 808 := fr.ofSpace (StackWords.save_kept c (Vfprintf.spills c) c.mem).space
    have cb : base c=B+400#64 := by unfold base; rw [sp]; bv_omega
    unfold dryMem dryE dryD dryC dryB dryA Vfprintf.copy types coreSlot
    scan_simp [cb,view.skipL,load]
  rw [←mem] at front
  have bn := toNat_add_ofNat fr.low (by decide : 64<808)
  refine ⟨front.extend scratch (a:=B) (n:=808) (by simp) ?_ ?_ fr.low,?_⟩
  · change B.toNat≤(B+64#64).toNat; rw [show (B+64#64).toNat=B.toNat+64 from bn]; omega
  · change (B+64#64).toNat+328≤B.toNat+808; rw [show (B+64#64).toNat=B.toNat+64 from bn]; omega
  · have where_ : savedFormat c=B+416#64 := by unfold savedFormat base; rw [sp]; bv_omega
    rw [where_]
    apply Eq.trans _ (mem ▸ drySaved : memLoad d.mem (B+416#64) 64=word c.args 6)
    apply scratch.load (fr.readAt 416 8 (by decide) (by decide)).1
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact Apart.of_space' front.space (fr.apartAt 416 8 64 328 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem checkpointStackApartStderr {c : Call} {m up} (w : Window m c.rsp 1984 (up+224))
    (floor : 0x419000≤c.rsp.toNat-1984) (i n k bytes : Nat)
    (inside : n≤i ∧ i≤1984 ∧ k+bytes≤Musl.Stdio.fileBytes ∧ 0<bytes) :
    Apart m (c.rsp-BitVec.ofNat 64 i) n (stderr+BitVec.ofNat 64 k) bytes := by
  have upper : stderr.toNat+Musl.Stdio.fileBytes≤0x419000 := by decide
  have size : k<232 := by have := inside.2.2; change k+bytes≤232 ∧ _ at this; omega
  have addr := toNat_add_ofNat (a:=stderr) (n:=232) (by decide) size
  have limit : k+bytes≤232 := inside.2.2.1
  change stderr.toNat+232≤0x419000 at upper
  apply w.apartOut inside.2.1 (by omega) _ (.inr _)
  all_goals rw [addr]; have := w.high; omega

set_option maxRecDepth 8192 in
/-- The temporary stderr FILE and the saved formatting words use separate
    mapped bytes. The exit status and output device play no role in admission. -/
theorem checkpointTempSlots {c : Call} {m up} (w : Window m c.rsp 1984 (up+224))
    (floor : 0x419000≤c.rsp.toNat-1984) (fp : stream c=stderr) : TempSlots c m := by
  have err : errSlot c=c.rsp-396 := by unfold errSlot base; bv_omega
  have old : oldBuffer c=c.rsp-384 := by unfold oldBuffer base; bv_omega
  have link : coreSlot c=c.rsp-416 := by unfold coreSlot base; bv_omega
  have bufferLink : Apart m (oldBuffer c) 8 (coreSlot c) 8 := by
    rw [old,link]; exact w.apartAt (k:=384) (k':=416) (by decide) (by decide) (by omega) (by omega) (.inr (by decide))
  have errorLink : Apart m (errSlot c) 4 (coreSlot c) 8 := by
    rw [err,link]; exact w.apartAt (k:=396) (k':=416) (by decide) (by decide) (by omega) (by omega) (.inr (by decide))
  have se (off n : Nat) (fit : off+n≤232) (nz : 0<n) : Apart m (errSlot c) 4 (stderr+BitVec.ofNat 64 off) n :=
    err ▸ checkpointStackApartStderr w floor 396 4 off n ⟨by decide,by decide,fit,nz⟩
  have sb (off n : Nat) (fit : off+n≤232) (nz : 0<n) : Apart m (oldBuffer c) 8 (stderr+BitVec.ofNat 64 off) n :=
    old ▸ checkpointStackApartStderr w floor 384 8 off n ⟨by decide,by decide,fit,nz⟩
  refine ⟨err ▸ w.readAt (k:=396) (by decide) (by omega),old ▸ w.readAt (k:=384) (by decide) (by omega),
    fp ▸ (se 88 8 (by decide) (by decide)).symm,?_,?_⟩
  · intro r hr
    simp only [tempTailWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact bufferLink | (rw [fp]; exact sb _ _ (by decide) (by decide))
  · intro r hr
    simp only [tempTailWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact errorLink | (rw [fp]; exact se _ _ (by decide) (by decide)) |
      (rw [err,old]; exact w.apartAt (k:=396) (k':=384) (by decide) (by decide) (by omega) (by omega) (.inl (by decide)))

attribute [local irreducible] X86Proofs.memStore X86Proofs.memLoad

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- The actual stderr FILE is unlocked, unbuffered and permits output. Musl
    can save it, install the 80-byte stack buffer and reload the format. -/
theorem checkpointOrientation {c : Call} {m up} (w : Window m c.rsp 1984 (up+224))
    (floor : 0x419000≤c.rsp.toNat-1984) (fp : stream c=stderr) (rep : FileRep m (stream c) .stderr)
    (format : memLoad m (savedFormat c) 64=word c.args 6) : FreshRoom .temporary c m := by
  let file := fileAccessOf rep w.injective
  have err : errSlot c=c.rsp-396 := by unfold errSlot base; bv_omega
  have old : oldBuffer c=c.rsp-384 := by unfold oldBuffer base; bv_omega
  have link : coreSlot c=c.rsp-416 := by unfold coreSlot base; bv_omega
  have fmt : savedFormat c=c.rsp-392 := by unfold savedFormat base; bv_omega
  let p := stream c
  let flags := flagsSaved c m
  let head := modeLink .temporary c flags
  have clear := KeptBytes.store m p (memLoad m p 32 &&& 0xffffffdf)
  have flag := KeptBytes.store (cleared c m) (errSlot c) (oldError c m)
  have init := temporaryFrame c flags
  have push := KeptBytes.store (temporary c flags) (coreSlot c) OutputSite.temporary.modePC
  have prefix_ := (flag.trans init).trans push
  have start := clear.trans flag
  have saved := (((start.trans init).trans push).trans (Towrite.frame head p))
  have space : Memory.space (enabled .temporary c m)=Memory.space m := saved.space
  have preSpace : Memory.space flags=Memory.space m := start.space
  have apart (k n off len : Nat) (hi : n≤k ∧ k≤1984 ∧ off+len≤232 ∧ 0<len) :
    Apart m (c.rsp-BitVec.ofNat 64 k) n (p+BitVec.ofNat 64 off) len := by
    change Apart m _ _ (stream c+_) _; rw [fp]; exact checkpointStackApartStderr w floor k n off len hi
  have atFile (i : Nat) (fit : i≤1984) : Apart m (c.rsp-BitVec.ofNat 64 i) 8 p 232 := by
    apply w.apartOut fit (by omega) file.read.1 (.inr _)
    change (stream c).toNat+232≤_; rw [fp]; have limit : stderr.toNat+232≤0x419000 := by decide
    omega
  have flagsAfter : memLoad head p 32=memLoad m p 32 &&& 0xffffffdf := by
    have stored : memLoad (cleared c m) p 32=memLoad m p 32 &&& 0xffffffdf :=
      memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (by simpa using file.writeAt 0 4 (by decide) (by decide))
    apply Eq.trans _ stored
    apply prefix_.load (by have := file.read.1; change p.toNat+4≤_; change p.toNat+232≤_ at this; omega)
    intro r hr
    apply Apart.of_space' clear.space
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [err]; simpa using (apart 396 4 0 4 (by decide)).symm
    · simpa using file.apartAt 0 4 96 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · simpa using file.apartAt 0 4 56 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · rw [old]; simpa using (apart 384 8 0 4 (by decide)).symm
    · simpa using file.apartAt 0 4 88 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · simpa using file.apartAt 0 4 32 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · rw [link]; simpa using (apart 416 8 0 4 (by decide)).symm
  have freshFormat : memLoad (enabled .temporary c m) (savedFormat c) 64=word c.args 6 := by
    apply Eq.trans _ format
    apply saved.load (fmt ▸ (w.readAt (k:=392) (n:=8) (by decide) (by omega)).1)
    intro r hr
    simp only [Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [fmt]
    · simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using apart 392 8 0 4 (by decide)
    · rw [err]; exact w.apartAt (k:=392) (n:=8) (k':=396) (n':=4) (by decide) (by decide) (by omega) (by omega) (.inr (by decide))
    · exact apart 392 8 96 8 (by decide)
    · exact apart 392 8 56 8 (by decide)
    · rw [old]; exact w.apartAt (k:=392) (k':=384) (by decide) (by decide) (by omega) (by omega) (.inl (by decide))
    · exact apart 392 8 88 8 (by decide)
    · exact apart 392 8 32 16 (by decide)
    · rw [link]; exact w.apartAt (k:=392) (n:=8) (k':=416) (n':=8) (by decide) (by decide) (by omega) (by omega) (.inr (by decide))
    · exact apart 392 8 136 4 (by decide)
    · exact apart 392 8 8 16 (by decide)
    · exact apart 392 8 56 8 (by decide)
    · exact apart 392 8 32 16 (by decide)
  have ok := Fwritex.outputAllowed rep (.inr rfl)
  have mask (x : BitVec 32) : Towrite.denied (x &&& 0xffffffdf)=Towrite.denied x := by
    unfold Towrite.denied
    simp only [BitVec.setWidth_and,BitVec.and_assoc]; rfl
  have mode : ModeRoom .temporary c flags := by
    refine ⟨WriteRequest.fileAccessOfSpace file preSpace,link ▸ start.readable (w.readAt (k:=416) (by decide) (by omega)),
      link ▸ start.writable (w.writeAt (k:=416) (by decide) (by decide)),
      fun _ => old ▸ start.writable (w.writeAt (k:=384) (by decide) (by decide)),?_,?_⟩
    · rw [link]; exact Apart.of_space' preSpace (atFile 416 (by decide))
    · change Towrite.denied (memLoad head p 32)=false
      rw [flagsAfter,mask]; exact ok
  exact ⟨file,rep.lock,err ▸ w.writeAt (k:=396) (by decide) (by decide),⟨fun _ => rfl,fun _ => rep.size⟩,
    (fun impossible => OutputSite.noConfusion impossible),mode,fmt ▸ (w.of_space space).readAt (k:=392) (by decide) (by omega),
    freshFormat,link ▸ (w.of_space space).writeAt (k:=416) (by decide) (by decide)⟩


end ProvableZdr.Llama2c.ReadCheckpoint
