import ProvableZdr.Llama2c.Musl.Fmt.Print.StringCoreEntry
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringFreshFile
import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfBodyCall

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

/-- Data used by vfprintf and the two enclosing returns after formatting. -/
structure SnReturnFrame (c : PrintCall) (vf core : Call) : Prop where
  footer : Vfprintf.Footer vf core.mem
  old : memLoad core.mem (stringBase c+424#64) 64=stringBase c+830#64
  pc : core.ret=Vfprintf.OutputSite.temporary.pc

theorem snCoreAt {c : PrintCall} {d vf core dry} (h : SprintfEntry c)
    (save : SprintfChild c.toCall (stringBase c) d)
    (file : SnFileChild d (stringBase c) (stringFileZero (stringStartMem d) (stringFile (stringBase c)) 29) vf)
    (ready : StringFileReady vf.mem (stringBase c) (word c.args 7))
    (mode : StringMode vf (stringBase c) dry) (lower : KeptBytes vf.mem dry [(stringBase c,808)])
    (copy : SnDryCopy vf (stringBase c) dry) (child : Vfprintf.CoreChild vf core (Vfprintf.stream vf))
    (mem : core.mem=Vfprintf.freshMem .temporary vf dry) :
    SnCore c core ∧ SnReturnFrame c vf core := by
  let B := stringBase c
  obtain ⟨room,sp⟩ := h.geometry
  have low : B.toNat+1328≤Memory.userLimit := room.low
  have rootLow := room.low
  have header : KeptBytes c.mem vf.mem [output c,scratch c] := by rw [file.memory]; exact sprintfHeaderFootprint h save
  have view := lower.space.trans header.space
  have f := snFreshFile mode copy ready lower (h.dst.ofSpace view) (Apart.of_space' view h.dstApart) h.fits
  rw [←mem] at f
  have before : KeptBytes c.mem dry [output c,scratch c] :=
    header.extend lower (a:=B) (n:=1320) (by simp [B,stringBase,scratch,sprintfFrame]) (Nat.le_refl _) (by dsimp [B]; omega) (by omega)
  have kept : KeptBytes c.mem core.mem [output c,scratch c] := before.extend f.kept (a:=B) (n:=1320)
    (by simp [B,stringBase,scratch,sprintfFrame]) (Nat.le_refl _) (by dsimp [B]; omega) (by omega)
  have top := (sprintfSetupUpper h save file).2.1
  have delta := (KeptBytes.refl vf.mem (stringChildWrites c)).extend lower (a:=B) (n:=1080)
    (by simp [B,stringChildWrites]) (Nat.le_refl _) (by dsimp [B]; omega) (by omega)
  have slots := top.keep (delta.extend f.kept (a:=B) (n:=1080) (by simp [B,stringChildWrites])
    (Nat.le_refl _) (Nat.le_refl _) (by omega)) (room.ofSpace header.space) (Apart.of_space' header.space h.dstApart)
  have stack : Vfprintf.base vf=B+400#64 := by unfold Vfprintf.base; rw [file.sp]; change _=stringBase c+400#64; bv_omega
  have link : core.rsp=B+392#64 := by rw [child.sp]; unfold Vfprintf.coreSlot; rw [stack]; bv_omega
  have pc : core.ret=Vfprintf.OutputSite.temporary.pc := by unfold Call.ret; rw [link]; exact f.pc
  refine ⟨⟨?_,child.file.trans mode.stream,child.format.trans (file.fmt.trans save.format),?_,
    ⟨link ▸ f.file.frame.readAt 392 8 (by decide) (by decide),pc ▸ (by decide : Vfprintf.OutputSite.temporary.pc.toNat<Memory.userLimit)⟩,
    kept,f.file,f.flags,f.gp,?_,slots⟩,f.footer,f.old,pc⟩
  · unfold coreBase; rw [link]; change B+392#64-328#64=B+64#64; bv_omega
  · rw [child.copied]; unfold Vfprintf.copy; rw [stack]; change B+400#64+40=B+440#64; bv_omega
  · simpa only [Scan.add_add_lit,BitVec.reduceAdd] using f.base

abbrev stringEmitCost (c : PrintCall) :=
  replayCost (24+itemCost (callItems c)) (57+(10*(payload c).length+470)) ((callItems c).flatMap Item.chunks).length

theorem snEmitWithin {c core} (h : SprintfEntry c) (at_ : SnCore c core) (df : core.args[22].get 1=0) :
    ∃ o, ExecWithin image (stringEmitCost c) (block 0 Fn.printf_core.b0 core.args core.mem) o ∧
      core.Returns o ∧ word o.values 0=u64 (payload c).length ∧ o.values[22]=core.args[22] ∧
      SnFinal (stringBase c) (output c).1 (payload c).length core o.store ∧
      snBytes (output c).1 (stringFile (stringBase c)) o.store=payload c := by
  obtain ⟨o,run,done_,fin,eff⟩ := emitWithin alignedRead (snEmitEntry h at_ df)
    (snWriterRun (stringBase c) (output c).1 (payload c).length (payload c).length)
  have bytes := snContextBytes c core
  have clear : clearFile (snContext c core).file o.store := by
    change memLoad o.store (word core.args 7) 32 &&& 32#32=0
    rw [at_.fileArg,fin.flags]; rfl
  have sent := (eff clear).1.2.1
  change snBytes (output c).1 (word core.args 7) o.store=
    snBytes (output c).1 (word core.args 7) core.mem++(snContext c core).bytes _ at sent
  rw [at_.fileArg,bytes,at_.file.bytes,chunkZero,chunkZero,List.nil_append,List.nil_append] at sent
  exact ⟨o,run,done_.1,bytes ▸ done_.2.1,done_.2.2,fin,sent⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
