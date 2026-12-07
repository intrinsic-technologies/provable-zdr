import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.Classifier
import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.OffsetCalls

namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Basic Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Mallocng.ScratchDepth.Interior
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

structure AtSeek {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first} {c ds x}
    (_ : Entry a 13 37 0x40204c c ds x) (now : List Decision) (z : State image)
    (o : Fdopen.Out) (rs : List (KernelState × Decision)) (w args : Regs) (seek : Fseek.Activation) : Prop where
  post : Fread.Timer.regularSpec.post c o rs
  one : word o.values 0 = 1
  keep : RegistersKeptBut [19] o.values w
  move : FseekArgs w args
  caller : seek.caller = seekCall w args o.store
  ready : Fseek.Public.Timer.Ready seek
  id : seek.desc.file.file = l.ports.model
  length : seek.desc.size = (Spec.Llama2c.ckptBytes l.body).length
  pc : seek.caller.ret = 0x40206f
  frame : ReaderFrame l ds0 H0 (.fileOpen (Fread.fp c) p.J) now z.machine
  agree : Agrees instrs.lifting z
  running : Running z l.tid (fseekThread args seek.caller.mem)
  only : OnlyTask z.machine l.tid
  path : ReaderExtra l ds0 z.machine.external
  sent : ReaderSentinels l ds0 z.machine.external

theorem seekRetime {o : KernelData} {w args : Regs} {k}
    (h : TimersExpired (seekCall w args o).mem k) :
    ∃ m, TimersExpired o m ∧ k = (seekCall w args m).mem := by
  obtain ⟨m1,h1,rfl⟩ := pushRetime h
  obtain ⟨m,h2,eqm⟩ := commuteStore (o:=o) (a:=0x417324) (v:=memLoad o (word w 4+28) 32) h1
  have same := loadTime h2 (word w 4+28) 32
  refine ⟨m,h2,?_⟩
  change memStore m1 _ _ = memStore (memStore m _ (memLoad m _ 32)) _ _
  rw [eqm,same]
where
  commuteStore {n : Nat} {o k : KernelData} {a : Ptr} {v : BitVec n}
      (h : TimersExpired (memStore o a v) k) : ∃ m, TimersExpired o m ∧ k = memStore m a v := by
    generalize heq : memStore o a v = m0 at h
    induction h generalizing o with
    | refl => exact ⟨o,.refl _,heq.symm⟩
    | @expire src next f opened st dl time found target armed _ ih =>
      subst src
      have same : (memStore o a v).openFiles = o.openFiles := by
        obtain ⟨_,eqn⟩ := (KeptBytes.store o a v).eq; rw [eqn]
      rw [same] at found
      obtain ⟨m,h,eqn⟩ := ih (o:=expiredKernel o f st dl time) (memStore_expiredKernel ..)
      exact ⟨m,.expire time found target armed h,eqn⟩
  loadTime {o m : KernelData} (t : TimersExpired o m) (addr : Ptr) (n : Nat) :
      memLoad m addr n = memLoad o addr n := by
    induction t with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih.trans (memLoad_expiredKernel ..)

theorem groupToSeek {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first} {c ds x}
    (e : Entry a 13 37 0x40204c c ds x) (rules : LocalRules) (loc : LocalWord 28 c)
    (cont : ∀ {now z o rs w args seek}, AtSeek e now z o rs w args seek → Next l now finalPin) :
    Next l ds finalPin := by
  have upper : c.rsp.toNat+24 ≤ (Fread.dst c).toNat := by
    have dst : Fread.dst c = c.rsp+36 := loc.2
    rw [dst,show (c.rsp+36).toNat = c.rsp.toNat+36 from toNat_add_ofNat e.item.room.window.high (i:=36) (by decide)]; omega
  apply e.afterRead rules (body:=Fn.read_checkpoint.b13 place_read_checkpoint) rfl
    (.inl ⟨36,by decide,loc.2,loc.1 ▸ (by decide)⟩)
  intro now y o rs post fr ag run only
  have walk13 {u} (step : (block 13 (Fn.read_checkpoint.b13 place_read_checkpoint) o.values o.store []).blockStep image = .next u) :=
    blockWalk (b:=13) rfl (by check_file_body Fn.read_checkpoint.b13) (by decide +kernel) step
  by_cases one : word o.values 0 = 1
  · obtain ⟨w,go,keep⟩ := count13Full o.values o.store [] one
    have regs := HeaderRegs.tests keep (changed:=[]) (fun _ _ => rfl) (by decide)
    obtain ⟨slotEq,wr⟩ := e.item.returnSlot post regs
    have global := Musl.Stdio.Exit.writableOfSpace (e.item.returnedState post).view e.gs
    obtain ⟨args,step,move⟩ := fseekCall w o.store [] (e.item.groupAfterTest loc post one keep).1 global wr
    rw [enterFseek] at step
    have walk14 := blockWalk (b:=14) rfl (by check_file_body Fn.read_checkpoint.b14) (by decide +kernel) step
    let mid : Pin := fun _ q => ∃ z o rs w args seek, AtSeek e q z o rs w args seek
    apply bind (mid:=mid) _ (by rintro _ ⟨_,_,_,_,_,_,s⟩; exact cont s)
    apply fun tail => walkSites (stop:=mid) (fseekThread args) (fun _ => rfl)
      (fun _ _ _ _ _ => rfl) ?_ tail (prefixStart fr ag run only) ((walk13 go).trans walk14) (.refl _)
    intro q z k reach elapsed
    obtain ⟨m,time,rfl⟩ := seekRetime (args:=args) (w:=w) elapsed
    let o' := {o with store:=m}
    have result : Fread.Timer.regularSpec.post c o' rs := retimePost post time
    obtain ⟨desc,ready,id,len,pc⟩ := e.item.seekReady l.ok.files result one regs move
    let seek : Fseek.Activation := ⟨seekCall w args m,_,desc⟩
    obtain ⟨pref,ex,atZ,noentry,ag',run',only',phys,pipe,kern⟩ := reach
    have old := (running_relation ag run).store
    have new := (running_relation ag' run').store
    have old' : o.store = y.machine.external := old
    have new' : seek.caller.mem = z.machine.external := new
    have bytes := seekFrame w args o.store
    have room : ∀ r ∈ ([(0x417324,4),(slot w,8)] : List Range),
        r = (0x417324,4) ∨ InDest (readerSp l ds0) r.1 r.2 96 := by
      intro r mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact .inl rfl
      obtain rfl := List.mem_singleton.mp tail
      apply Or.inr; apply Or.inl
      rw [slotEq,show c.rsp = _ from e.regs.rsp]
      constructor
      · exact Nat.le_refl _
      · have floor := fr.statics.floor
        change (readerSp l ds0 - BitVec.ofNat 64 96).toNat + 8 ≤ (readerSp l ds0 - BitVec.ofNat 64 48).toNat
        rw [rsp_sub_toNat (by omega),rsp_sub_toNat (by omega)]; omega
    have et : TimersExpired (seekCall w args o.store).mem z.machine.external := by rw [←new']; exact elapsed
    have kb : KeptBytes y.machine.external (seekCall w args o.store).mem [(0x417324,4),(slot w,8)] := by rw [←old']; exact bytes
    have transition := rules.ofKeptBytesGlobal l (ds':=q) (s':=z.machine) fr kb room et pref ex atZ noentry ⟨phys,pipe⟩ kern
    have memAt := memoryAfter e.actual.frame a.context e.item e.mem e.regs upper e.memory post
      (KeptBytes.refl o.store [(c.rsp,8)])
    exact ⟨z,o',rs,w,args,seek,result,one,keep,move,rfl,ready,id,len,pc,transition.1,ag',run',only',
      transition.2.1 (old' ▸ pathAt_iff_extra.mp memAt.path),transition.2.2 (old' ▸ sentinels_iff.mp memAt.sent)⟩
  · obtain ⟨w,go,keep⟩ := count13Short o.values o.store [] one
    exact short e rules post fr ag run only upper one keep (walk13 go)

end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
