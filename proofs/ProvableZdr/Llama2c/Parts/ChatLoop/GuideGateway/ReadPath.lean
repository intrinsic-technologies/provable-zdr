import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.Path
import ProvableZdr.Llama2c.CallLegs.LocalExpiry
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Fgets
import ProvableZdr.Llama2c.Certificates.ChatCode.Locality.Chat
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnBlock

namespace ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.ChatLoop Musl.Stdio Mallocng Parts.Chat Parts.Chat.NativePrompt
open Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

structure Checked (l : Launch) (n : Nat) (a b : Thread KernelData) : Prop where
  localSteps : LocalExpiry.Walk Img.image n a b
  purePath : PurePath l a n

theorem Checked.join {l n m a b c} (x : Checked l n a b) (y : Checked l m b c) : Checked l (n+m) a c := by
  constructor
  · have walk := x.localSteps
    clear x
    induction walk with
    | zero => simpa using y.localSteps
    | succ loc step _ ih => simpa only [Nat.succ_add] using LocalExpiry.Walk.succ loc step (ih y)
  · intro i u v lt walk step
    by_cases early : i < n
    · exact x.purePath early walk step
    · exact y.purePath (by omega : i-n < m) (ReturnBlock.tail x.localSteps.steps (by omega) walk) step

open Guide Img.Fn.chat
open ForwardSite (lookup)

private theorem readBlock (s : Guide.Site) (v : Regs) (m : KernelData) (st : Public.Frames)
    (stdin : Readable m 0x416fc8 8 ∧ memLoad m 0x416fc8 64 = Musl.Stdio.stdin)
    (slot : Musl.Fmt.Region m (word v 4-8) 8) (userSlot : Musl.Fmt.Region m (word v 4+16) 8) :
    ∃ c, (after s v m st).blockStep Img.image = .next (reading s c st) ∧ ReadArgs s v m c := by
  let addr (i n : Nat) := Img.place_chat.pc code i+7+(Img.place_chat.rel32 code n).signExtend 64
  have systemRef : addr 314 33=0x416fc8 := by dsimp only [addr]; decide +kernel
  have firstRef : addr 381 41=0x416fc8 := by dsimp only [addr]; decide +kernel
  have againRef : addr 108 10=0x416fc8 := by dsimp only [addr]; decide +kernel
  dsimp only [addr] at systemRef firstRef againRef
  have wr : Writable Img.image.code m (v[4].get 64-8) 8 := slot.write
  have wrUser : Writable Img.image.code (memStore m (v[4].get 64+16) (v[4].get 64+656)) (v[4].get 64-8) 8 :=
    (slot.store _ (word v 4+656)).write
  have rd : Readable m (v[4].get 64+16) 8 := userSlot.read
  have sw : Writable Img.image.code m (v[4].get 64+16) 8 := userSlot.write
  have push : Musl.Fmt.Region (savedUser s v m) (word v 4-8) 8 := by cases s <;> first | exact slot | exact slot.store _ _
  have hw : memLoad (readStore s v m) (word v 4-8) 64=s.readPC :=
    memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ push.write
  have ret : Readable (readStore s v m) (word v 4-8) 8 := (push.store _ s.readPC).read
  have low : s.readPC.toNat<Memory.userLimit := by cases s <;> decide
  have path : ∃ a, (after s v m st).blockStep Img.image=.next (reading s ⟨a,readStore s v m⟩ st) ∧
      word a 7=dest s v m ∧ word a 6=512 ∧ word a 2=Musl.Stdio.stdin ∧
      word a 3=(if s=.system then dest s v m else word v 3) ∧ word a 4=word v 4-8 ∧
      a[5]=v[5] ∧ a[12]=v[12] ∧ a[13]=v[13] ∧ a[14]=v[14] ∧ a[15]=v[15] ∧
      savedControls a=savedControls v ∧ a[22]=v[22] := by
    cases s <;> simp only [after,Guide.Site.back,Site.afterBody,Thread.blockStep_enter lookup]
    all_goals first | rw [b88_eval] | rw [b108_eval] | rw [b26_eval]
    all_goals dsimp only
    case' system => rw [systemRef,ite_eq_left stdin.1,ite_eq_left wr]
    case' first => rw [firstRef,ite_eq_left stdin.1,ite_eq_left sw,ite_eq_left wrUser]
    case' again => rw [ite_eq_left rd,againRef,ite_eq_left stdin.1,ite_eq_left wr]
    all_goals
      rw [Thread.transfer_call_fn,Thread.enterFn_of_func Musl.Stdio.Fgets.lookup,Thread.enter_of_func Musl.Stdio.Fgets.lookup]
      exact ⟨_,rfl,rfl,rfl,stdin.2,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,step,dst,size,stream,bx,rsp,bp,r12,r13,r14,r15,controls,df⟩ := path
  have back : (Call.ret ⟨a,readStore s v m⟩)=s.readPC := by change memLoad _ (word a 4) 64=_; rw [rsp,hw]
  refine ⟨⟨a,readStore s v m⟩,step,dst,size,stream,bx,rsp,bp,r12,r13,r14,r15,controls,df,rfl,back,?_,?_⟩
  · change Readable _ (word a 4) 8; rw [rsp]; exact ret
  · rw [back]; exact low


private theorem checkedChat {l s v m c} (apart : Basic.Space.FilesApart m)
    (go : (Guide.after s v m mainCaller).blockStep Img.image = .next (Guide.reading s c mainCaller)) :
    Checked l (max 1 ((Img.Fn.chat.counts s.back).length - 0)) (Guide.after s v m mainCaller) (Guide.reading s c mainCaller) := by
  have path := StepsN.of_blockStep ForwardSite.lookup go
  have bound : 0 + max 1 ((Img.Fn.chat.counts s.back).length-0) ≤ (Img.Fn.chat.counts s.back).length := by cases s <;> decide
  constructor
  · exact LocalExpiry.Walk.ofBlock path ForwardSite.lookup bound
      (Certificates.ChatCode.Locality.Chat.blocks s.back _ (by cases s <;> rfl))
  · refine chatBlock (t := Guide.after s v m mainCaller) (l := l) rfl mainStack bound ?_ apart
    cases s <;> simp only [Guide.after, Guide.Site.afterBody]
    · check_file_body b88
    · check_file_body b108
    · check_file_body b26

open Musl.Stdio.Fgets Img StackWords in
private theorem checkedFgets {l} (c : Call) (e : EntryLayout c) (st : Public.Frames) (hs : ChatStack st)
    (apart : Basic.Space.FilesApart c.mem) :
    ∃ u n, n ≤ 19 ∧ Checked l n (block 0 Fn.fgets.b0 c.args c.mem st) (block 17 Fn.fgets.b17 u (pushed c) st) ∧
      Registers c u ∧ word u 12 = dest c ∧ word u 15 = 511 := by
  let m := pushed c
  have lock : memLoad m (stdin+140) 32 = -1 := (e.kept 140 32 (by decide) (by decide)).trans e.rep.lock
  have rd := (pushed_frame c).readable (e.file.readAt 140 4 (by decide) (by decide))
  have first : ∃ v, (block 0 Fn.fgets.b0 c.args c.mem st).blockStep image = .next (block 1 Fn.fgets.b1 v m st) ∧
      word v 3 = stdin ∧ word v 4 = c.rsp-72 ∧ word v 13 = dest c ∧ savedControls v = savedControls c.args ∧
      (word v 6).setWidth 32 = 512 ∧ word v 15 = 512 := by
    rw [Thread.blockStep_enter Musl.Stdio.Fgets.lookup,Fn.fgets.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    have wr (i : Fgets.Slot) (h : i ≠ 0) := e.room.write i h
    erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 3 (by decide)),
      ite_eq_left (wr 4 (by decide)),ite_eq_left (wr 5 (by decide)),ite_eq_left (wr 6 (by decide))]
    have ptr : Value.get 64 c.args[2] = stdin := e.ptr
    rw [ptr]
    erw [ite_eq_left rd]
    erw [lock]
    change ∃ v, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func Musl.Stdio.Fgets.lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,rfl,rfl,rfl,rfl,e.count,?_⟩
    exact congrArg (BitVec.setWidth 64) e.count
  obtain ⟨v,first,bx,sp,d,ctrl,n,edx⟩ := first
  have second : ∃ w, (block 1 Fn.fgets.b1 v m st).blockStep image = .next (block 2 Fn.fgets.b2 w m st) ∧
      Registers c w ∧ word w 15 = 512 := by
    rw [Thread.blockStep_enter Musl.Stdio.Fgets.lookup,Fn.fgets.b1_eval]
    unfold word at n
    rw [n]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func Musl.Stdio.Fgets.lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨bx,sp,d,rfl,ctrl⟩,edx⟩
  obtain ⟨w,second,regs,n⟩ := second
  have third : ∃ x, (block 2 Fn.fgets.b2 w m st).blockStep image = .next (block 17 Fn.fgets.b17 x m st) ∧
      Registers c x ∧ word x 12 = dest c ∧ word x 15 = 511 := by
    rw [Thread.blockStep_enter Musl.Stdio.Fgets.lookup,Fn.fgets.b2_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func Musl.Stdio.Fgets.lookup,Fn.fgets.ir,Table.reduceGet?,Option.map_some,
      Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨regs.file,regs.sp,regs.dest,regs.lock,regs.ctrl⟩,regs.dest,?_⟩
    change ((word w 15).setWidth 32 - 1).setWidth 64 = 511
    rw [n]; rfl
  obtain ⟨x,third,result⟩ := third

  have am : Basic.Space.FilesApart m := by
    obtain ⟨_,eq⟩ := (pushed_frame c).eq
    change Basic.Space.FilesApart (pushed c)
    rw [eq]; exact apart
  have path₀ := StepsN.of_blockStep Musl.Stdio.Fgets.lookup first
  have path₁ := StepsN.of_blockStep Musl.Stdio.Fgets.lookup second
  have path₂ := StepsN.of_blockStep Musl.Stdio.Fgets.lookup third
  have chk₀ : Checked l 13 (block 0 Fn.fgets.b0 c.args c.mem st) (block 1 Fn.fgets.b1 v m st) := by
    constructor
    · exact LocalExpiry.Walk.ofBlock path₀ Musl.Stdio.Fgets.lookup (by change 13 ≤ (Fn.fgets.counts 0).length; decide)
        (Certificates.ChatCode.Locality.Fgets.blocks 0 _ rfl)
    · refine fgetsBlock (n := 13) (t := block 0 Fn.fgets.b0 c.args c.mem st) (l := l) rfl hs (by change 13 ≤ (Fn.fgets.counts 0).length; decide) ?_ apart
      check_file_body Fn.fgets.b0
  have chk₁ : Checked l 3 (block 1 Fn.fgets.b1 v m st) (block 2 Fn.fgets.b2 w m st) := by
    constructor
    · exact LocalExpiry.Walk.ofBlock path₁ Musl.Stdio.Fgets.lookup (by change 3 ≤ (Fn.fgets.counts 1).length; decide)
        (Certificates.ChatCode.Locality.Fgets.blocks 1 _ rfl)
    · refine fgetsBlock (n := 3) (t := block 1 Fn.fgets.b1 v m st) (l := l) rfl hs (by change 3 ≤ (Fn.fgets.counts 1).length; decide) ?_ am
      check_file_body Fn.fgets.b1
  have chk₂ : Checked l 3 (block 2 Fn.fgets.b2 w m st) (block 17 Fn.fgets.b17 x m st) := by
    constructor
    · exact LocalExpiry.Walk.ofBlock path₂ Musl.Stdio.Fgets.lookup (by change 3 ≤ (Fn.fgets.counts 2).length; decide)
        (Certificates.ChatCode.Locality.Fgets.blocks 2 _ rfl)
    · refine fgetsBlock (n := 3) (t := block 2 Fn.fgets.b2 w m st) (l := l) rfl hs (by change 3 ≤ (Fn.fgets.counts 2).length; decide) ?_ am
      check_file_body Fn.fgets.b2
  exact ⟨x,19,by decide,(chk₀.join chk₁).join chk₂,result⟩

theorem enterChecked {l owns remaining} (site : Guide.Site) (s : KernelState) (v : Regs) (st : List (Frame KernelData))
    (stdio : PipeStdioInv l owns [] s) (input : PipeInputWindow l s remaining)
    (slot : Musl.Fmt.Region s.external (word v 4-8) 8) (userSlot : Musl.Fmt.Region s.external (word v 4+16) 8)
    (separate : StackApart s.external [] (readWrites site v))
    (buffer : ∀ i, (field s.external stdin 8 64).toNat+i < (field s.external stdin 16 64).toNat →
      ∀ w ∈ readWrites site v, Apart s.external (field s.external stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2)
    (files : Basic.Space.FilesApart s.external) (stack : st = mainCaller)
    (physical : ∀ c, ReadArgs site v s.external c →
      AllInjective c.mem ∧ StackWords.Room 10 c ∧
      (∀ i : Fgets.Slot, Apart c.mem (StackWords.slot c i) 8 stdin fileBytes) ∧
      (∀ i, (field c.mem stdin 8 64).toNat+i < (field c.mem stdin 16 64).toNat →
        ∀ w ∈ StackWords.ranges c (Fgets.spills c),
          Apart c.mem (field c.mem stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2)) :
    ∃ c u, PipeGateway l owns remaining site s v st c u ∧ ∃ n, n ≤ 25 ∧ Checked l n (after site v s.external st) (Fgets.block 17 Img.Fn.fgets.b17 u (Fgets.pushed c) (readFrames site st)) := by
  subst st
  obtain ⟨c,call,args⟩ := readBlock site v s.external mainCaller
    (stdio.references (0x416fc8, Musl.Stdio.stdin) (.head _)) slot userSlot
  have atCall : PipeStdioInv l owns [] {s with external := c.mem} :=
    args.mem ▸ Prompt.stackWindow stdio (readFrame site v s.external) separate buffer
  obtain ⟨inj,room,apart,spills⟩ := physical c args
  have file := atCall.staticIn
  have layout : Fgets.EntryLayout c :=
    ⟨args.stream,⟨file.readable,file.writable,fun x y _ _ => inj x y trivial trivial⟩,
      file,room,apart,by rw [args.size]; decide⟩
  have atRead : PipeInputWindow l {s with external := c.mem} remaining :=
    args.mem ▸ Prompt.inputAfterStack input stdio.staticIn (readFrame site v s.external) separate buffer

  have fileC : Basic.Space.FilesApart c.mem := by
    have fr : KeptBytes s.external c.mem _ := args.mem ▸ readFrame site v s.external
    obtain ⟨_,eq⟩ := fr.eq
    unfold Basic.Space.FilesApart at *
    rw [eq]; exact files
  obtain ⟨u,n,le,more,regs,dst,capacity⟩ :=
    checkedFgets (l := l) c layout (readFrames site mainCaller) (innerStack _ _) fileC
  have next := (checkedChat (l := l) files call).join more
  have cost : max 1 ((Img.Fn.chat.counts site.back).length-0) ≤ 6 := by cases site <;> decide
  have atLoop : PipeInputWindow l {s with external := Fgets.pushed c} remaining := by
    apply atRead.afterWrites (Fgets.pushed_frame c)
    · exact layout.kept 8 64 (by decide) (by decide)
    · exact layout.kept 16 64 (by decide) (by decide)
    · exact spills
  exact ⟨c,u,⟨args,atCall,layout,atRead,⟨_,by omega,next.localSteps.steps⟩,regs,dst,capacity,atLoop⟩,
    _,by omega,next⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
