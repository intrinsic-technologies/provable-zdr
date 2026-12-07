import ProvableZdr.Llama2c.Main.Exit.OutputSlots
import ProvableZdr.Llama2c.Main.Exit.ReadWalk

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Musl.Stdio Exit.History Llama2c.Calls Trace

noncomputable abbrev outputFrames : List (Frame KernelData) := Musl.Stdio.Exit.frame 7 0x411b4a :: stdioFrames []

structure OutputEntry (c : ExitCall) (parent inner : Call) : Prop where
  room : ExitFile.Room inner
  stack : StackWords.Room 2 inner
  fp : ExitFile.fp inner = Musl.Stdio.stdout
  returnPC : inner.ret = 0x411b4a
  file : FileRep inner.mem (ExitFile.fp inner) .stdout
  sp : inner.rsp = c.rsp-32
  mem : OutputMemory parent inner.mem
  area : StreamArea c.rsp inner.mem

private theorem dispatchChecked : unchecked (accepts CloseSites.sites)
    (.atBlock "close_file" 0 [some ("__stdio_exit",7),some ("exit",10)]) 2 false
    (.atBlock "__stdio_exit" 6 [some ("exit",10)]) = false := by decide +kernel

theorem openOutput {c : ExitCall} {parent : Call} {w m} (start : StaticStart c parent)
    (live : Musl.Stdio.Exit.Live parent w) (old : OutputMemory parent m) (area : StreamArea c.rsp m) :
    ∃ inner t, Musl.Stdio.Exit.Child parent .output w m Musl.Stdio.stdout inner ∧ OutputEntry c parent inner ∧
      Thread.enterFn image "close_file" inner.args inner.mem outputFrames = some t ∧
      Span 2 (Musl.Stdio.Exit.block 6 Fn.__stdio_exit.b6 w m (stdioFrames [])) t := by
  have wr := old.view.writable (start.entry.room.write 2 (by decide))
  obtain ⟨inner,t,child,en,step⟩ := Musl.Stdio.Exit.dispatch .output live
    (old.view.ref start.initial (0x417208,Musl.Stdio.stdout) (by decide)) wr (stdioFrames [])
  have slot : Musl.Stdio.Exit.childSlot parent = c.rsp-32 := by
    unfold Musl.Stdio.Exit.childSlot StackWords.slot; dsimp; rw [start.sp,BitVec.sub_sub]; rfl
  have sp := child.sp.trans slot
  have fr : KeptBytes m inner.mem [(c.rsp-32,8)] := by
    rw [child.store,slot]; exact KeptBytes.store _ _ _
  have deep := deepWord (rsp:=c.rsp) (k:=32) (by decide) (by decide)
  have mem := old.slots start area fr deep
  have area' := area.slots fr deep
  have fp : ExitFile.fp inner = Musl.Stdio.stdout := child.arg
  have file : FileRep inner.mem (ExitFile.fp inner) .stdout := fp ▸ mem.file (.inl rfl) start.stdout
  have room := Musl.Stdio.Exit.childRoom start.entry.room child.sp mem.view.space
  have save : inner.rsp-8=c.rsp-40 := by rw [sp,BitVec.sub_sub]; rfl
  have outside : Outside c.rsp 32712 56 Musl.Stdio.stdout Musl.Stdio.fileBytes :=
    ⟨by decide,.inl (Nat.le_trans (by decide : Musl.Stdio.stdout.toNat+Musl.Stdio.fileBytes ≤ 0x419000) area.floor)⟩
  have ret : inner.ret = 0x411b4a := by
    unfold Call.ret; rw [child.sp,child.store]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have entry : ExitFile.Room inner := by
    refine ⟨⟨file.readable,file.writable,fun x y _ _ => area'.window.injective x y trivial trivial⟩,
      file.nonnull,file.lock,room.write 1 (by decide),?_⟩
    rw [save,fp]; apply Apart.symm
    exact area'.window.outApart outside (x:=(c.rsp-40,8)) ⟨40,by decide,by dsimp; decide,rfl⟩
  obtain ⟨F,found,_,dst⟩ := originOfFunction en
  cases Option.some.inj (ExitFile.lookup.symm.trans found)
  have enter := Thread.enter_of_blocks Musl.Stdio.Exit.lookup (b:=6) (body:=Fn.__stdio_exit.b6 place___stdio_exit) rfl w m (stdioFrames [])
  refine ⟨inner,t,child,⟨entry,room,fp,ret,file,sp,mem,area'⟩,en,?_⟩
  exact spanOfChecked (certifiedSites CloseSites.sites) step (originOfEnter enter).1 (by rw [dst]; exact dispatchChecked)

end ProvableZdr.Llama2c.Main.Exit
