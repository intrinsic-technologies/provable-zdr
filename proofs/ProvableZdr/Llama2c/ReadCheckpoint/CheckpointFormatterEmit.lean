import ProvableZdr.Llama2c.ReadCheckpoint.ReopenDescriptor
import ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24.DryHelpers
import ProvableZdr.Llama2c.Musl.Fmt.Print.StderrTempReady
import ProvableZdr.Llama2c.Musl.Fmt.Print.PureEmit

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng Musl.Stdio Musl.Stdio.Formats Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Img
set_option maxRecDepth 6000

private theorem byteOfRead {m : KernelData} {x : Nat} {v : UInt8}
    (h : (Memory.space m).readByte? m.backing .read x=some v) :
    Memory.byte (Memory.space m) m.backing x=v := by
  unfold AddressSpace.readByte? at h
  unfold Memory.byte Memory.location
  cases at_ : (Memory.space m).resolve x with
  | none => simp [at_] at h
  | some cell =>
    obtain ⟨mp,page,off⟩ := cell
    simp only [at_,Option.map_some] at h ⊢
    change (if mp.permissions.allows .read then some (m.backing.read page off) else none)=some v at h
    split at h
    · exact Option.some.inj h
    · contradiction

/-- The bytes checked by the raw pathname lookup are the exact three bytes
    read by the formatter's string traversal. -/
theorem PathBytes.checkpointText {m : KernelData} {p : Ptr} (h : PathBytes (Memory.space m) m.backing p false)
    (rd : Readable m p 8) : CString m p (ascii "/m") := by
  have get (i : Nat) (hi : i<8) (x : UInt8) (byte : (Memory.space m).readByte? m.backing .read (p.toNat+i)=some x) :
      memLoad m (p+BitVec.ofNat 64 i) 8=x.toBitVec := by
    have addr := toNat_add_ofNat rd.1 hi
    have below : (p+BitVec.ofNat 64 i).toNat<Memory.userLimit := by have bound := rd.1; omega
    have eq := memByte_kernel m (p+BitVec.ofNat 64 i) below
    rw [addr,byteOfRead byte] at eq
    simpa [memLoad] using congrArg UInt8.toBitVec eq
  rw [show ascii "/m"=[47,109] by decide +kernel]
  refine ⟨by decide,rd.sub (Nat.le_refl _) (by change p.toNat+3≤p.toNat+8; omega),?_⟩
  intro i hi
  change i<3 at hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact get 0 (by decide) 47 (by simpa only [Nat.add_zero] using h.slash)
  · exact get 1 (by decide) 109 h.name
  · exact get 2 (by decide) 0 h.nul

private theorem formatBytes : ∀ i : Fin (Formats.PrintTemplate.checkpoint.bytes++[0]).length,
    romLoad (0x413013+i.val) 8=(Formats.PrintTemplate.checkpoint.bytes++[0])[i].toBitVec := by
  decide +kernel

/-- The linked format literal and the three pointer-conversion tables in the read-only segment. -/
theorem checkpointEmitRodata {k : KernelData} {B : Ptr} (ro : RodataAtLaunch k) (low : 0x417108≤B.toNat)
    (lim : B.toNat+592≤Memory.userLimit) :
    ProvableZdr.Llama2c.CString k 0x413013 Formats.PrintTemplate.checkpoint.bytes ∧ ErrTables B k := by
  let bs := Formats.PrintTemplate.checkpoint.bytes
  have len : bs.length=22 := by decide +kernel
  have rd := ro.access 0x413013 (bs.length+1) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨by decide +kernel,rd,?_⟩,?_⟩
  · intro i hi
    have small : i<bs.length+1 := by simpa using hi
    have addr := toNat_add_ofNat rd.1 small
    change ((0x413013 : Ptr)+BitVec.ofNat 64 i).toNat=0x413013+i at addr
    rw [ro.load _ _ (by rw [addr]; omega) (by rw [addr]; omega),addr]
    exact formatBytes ⟨i,hi⟩
  · have ul : Memory.userLimit=2^47 := rfl
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    all_goals refine ⟨ro.access _ _ (by decide +kernel) (by decide +kernel),?_,?_⟩
    all_goals first
      | (rw [ro.load _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel)
      | (intro r hr
         simp only [errAway,List.mem_cons,List.not_mem_nil,or_false] at hr
         rcases hr with rfl|rfl
         · exact ro.inj.apart (by decide +kernel) lim (.inl (Nat.le_trans (by decide +kernel) low))
         · exact ro.inj.apart (by decide +kernel) (by decide) (.inl (by decide +kernel)))

private def checkpointItems (p : Ptr) : List Item :=
  [.literal (ascii "Couldn't open file "), .arg (.str p (ascii "/m")), .literal (ascii "\n")]

private def checkpointOutput (c : Call) (B path : Ptr) : EmitContext tempSink (fittingWriter false) :=
  ⟨c,[.str path (ascii "/m")],checkpointItems path,ErrFinal (requireQuiet:=false) B 22 c,tempChoiceFor false 22⟩

private theorem checkpointRendered (c : Call) (B p : Ptr) :
    (checkpointOutput c B p).bytes .checkpoint=ascii "Couldn't open file /m\n" := by
  change renderTemplate .checkpoint [.str (ascii "/m")]=_
  decide +kernel

private theorem checkpointLength (c : Call) (B p : Ptr) :
    ((checkpointOutput c B p).bytes .checkpoint).length=22 := by
  rw [checkpointRendered]; decide +kernel

/-- Physical input at printf_core after vfprintf installs its temporary buffer. -/
structure CheckpointEmitMemory (c : Call) (B R path : Ptr) : Prop where
  base : coreBase c=B+64#64
  stream : word c.args 7=stderr
  direction : c.args[22].get 1=0
  file : ErrFile (requireQuiet:=false) B 0 c.mem
  va : word c.args 2=B+440#64
  gp : memLoad c.mem (B+440#64) 32=u32 16
  area : memLoad c.mem (B+440#64+16#64) 64=R
  vaRead : Readable c.mem (B+440#64) 24
  regs : Readable c.mem R 48
  regsAbove : B.toNat+592≤R.toNat
  slot : memLoad c.mem (R+16) 64=path
  pathAbove : B.toNat+592≤path.toNat
  pathRead : Readable c.mem path 8
  pathBytes : PathBytes (Memory.space c.mem) c.mem.backing path false
  image : RodataAtLaunch c.mem
  format : word c.args 6=0x413013

private theorem checkpointOutputEntry {c : Call} {B R p} (h : CheckpointEmitMemory c B R p)
    (ret : c.Returnable) : EmitEntry .checkpoint (checkpointOutput c B p) := by
  let items := checkpointItems p
  have seq : SnItems items :=
    .lit (by decide +kernel) (.inr ⟨_,_,_,rfl⟩) (.str (.lit (by decide +kernel) (.inl rfl) .nil))
  have low := h.file.low
  have high := h.file.above
  have after_ {a : Ptr} (ha : B.toNat+592≤a.toNat) (n : Nat) : NumAway a n (errAway B) := by
    intro r hr
    simp only [errAway,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact .inr ha
    · exact .inr (Nat.le_trans (by decide : stderr.toNat+232≤0x417108) (by change 0x417108≤a.toNat; omega))
  have ib : items.flatMap Item.bytes=PrintTemplate.checkpoint.bytes := by
    change (checkpointItems 0).flatMap Item.bytes=_
    decide +kernel
  obtain ⟨fmt,tables⟩ := checkpointEmitRodata h.image high low
  have away : NumAway (word c.args 6) ((items.flatMap Item.bytes).length+1) (errAway B) := by
    rw [h.format,ib]
    intro r hr
    simp only [errAway,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact .inl (Nat.le_trans (by decide +kernel) high)
    · exact .inl (by decide +kernel)
  have ops : ErrOps c.mem B R 2 (items.flatMap Item.operands) :=
    ⟨by decide,h.slot,by intro eq; have hp := h.pathAbove; rw [eq] at hp; change _≤0 at hp; omega,
      h.pathBytes.checkpointText h.pathRead,after_ h.pathAbove _,trivial⟩
  have total : itemsOutput items=22 := by
    change itemsOutput (checkpointItems 0)=22
    decide +kernel
  have a64 := toNat_add_ofNat low (by decide : 64<592)
  refine ⟨rfl,.literal _ (.arg (.str p (ascii "/m")) (.literal _ .nil)),ret,?_,?_⟩
  · change Region c.mem (coreBase c) 336
    rw [h.base]; exact ⟨h.file.frame.readAt 64 336 (by decide) (by decide),h.file.frame.writeAt 64 336 (by decide) (by decide),fun a b _ _ => h.file.inj a b trivial trivial⟩
  · intro k saved kept fp va
    change SavedFrame c (coreBase c) k at saved
    change KeptBytes c.mem k [(coreBase c,328)] at kept
    change memLoad k (coreBase c+144#64) 64=word c.args 7 at fp
    change memLoad k (coreBase c+120#64) 64=word c.args 2 at va
    rw [h.base] at saved kept fp va
    rw [h.stream] at fp
    obtain ⟨_,bytes,_,_⟩ := h.file.keep kept (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    rw [checkpointLength]
    change SuccessfulBytes tempSink (word c.args 7) [] c.mem k ∧
      EmitReady (tempChoiceFor false 22) c (coreBase c) (word c.args 7) 22
        (ErrFinal (requireQuiet:=false) B 22 c) items (word c.args 6) 0 0 k
    rw [h.base,h.stream]
    exact ⟨fun _ => ⟨h.file.clear,by simpa only [tempSink,List.append_nil] using bytes⟩,
      stderrTempReady seq tables h.direction h.file h.va h.gp h.area h.vaRead h.regs (after_ h.regsAbove _)
        (h.format ▸ ib ▸ fmt) away ops total (by decide) (fun _ fin => fin) saved kept fp va⟩

/-- Native execution of the five fitting writes leaves the diagnostic bytes in
    the temporary buffer and captures the exact footprint of the emitting core. -/
theorem checkpointEmitWithin {c : Call} {B R path} (h : CheckpointEmitMemory c B R path)
    (ret : c.Returnable) :
    ∃ o, ExecWithin Img.image 15567 (Musl.Fmt.Print.block 0 Fn.printf_core.b0 c.args c.mem) o ∧
      EmitEnd c 22 o ∧ ErrFinal (requireQuiet:=false) B 22 c o.store ∧
      chunk o.store (errBuffer B) 22=ascii "Couldn't open file /m\n" := by
  obtain ⟨o,run,done_,fin,eff⟩ := emitWithin alignedRead (checkpointOutputEntry h ret) (fittingWithinLimit false 22)
  change ErrFinal (requireQuiet:=false) B 22 c o.store at fin
  have clean : clearFile (checkpointOutput c B path).file o.store := by
    change clearFile (word c.args 7) o.store; rw [h.stream]; exact fin.file.clear
  have bytes := (eff clean).1.2.1
  change chunk o.store (field o.store (word c.args 7) 56 64) (pending o.store (word c.args 7)) =
    chunk c.mem (field c.mem (word c.args 7) 56 64) (pending c.mem (word c.args 7)) ++ _ at bytes
  rw [h.stream,fin.file.bytes,h.file.pendingEq] at bytes
  have cost : replayCost (24+itemCost (checkpointItems path)) 350 ((checkpointItems path).flatMap Item.chunks).length=15567 := by
    change replayCost (24+itemCost (checkpointItems 0)) 350 5=15567
    decide +kernel
  rw [checkpointLength] at done_
  change _ = [] ++ (checkpointOutput c B path).bytes .checkpoint at bytes
  rw [List.nil_append,checkpointRendered] at bytes
  exact ⟨o,cost ▸ run,done_,fin,bytes⟩

end ProvableZdr.Llama2c.ReadCheckpoint
