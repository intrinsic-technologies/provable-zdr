import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites.Walk

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Musl.Stdio Img Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.ReadCheckpoint.CheckpointSiteStages
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck Mallocng.ScratchDepth.Interior
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem toldFile {l p pages above α obs base acc out}
    (seen : ToldAt (l := l) (α := α) p pages above obs base acc out) :
    word out.values 3 = word p.mid.values 0 := by
  obtain ⟨n,o,r,c,tell,_,_,opened,nz,first,walk,_,_,_,_,_,told,_⟩ := seen
  obtain ⟨_,d,group,_,_,reads,it,_,fread,route,_⟩ := walk
  obtain ⟨w,args,seek,mid,tArgs,test,_,move,callee,_,sought,callTell,tcallee⟩ := route
  obtain ⟨w₀,test₀,firstMove,_⟩ := first
  have firstFp : Fread.fp c = word o.values 0 :=
    firstMove.2.2.2.1.trans (congrArg (Value.get 64) (test₀.get 0 (by decide) (by decide)))
  have bx : word w 3 = Fread.fp d := (congrArg (Value.get 64) (test.get 3 (by decide) (by decide))).trans
    ((TimerItem.returnedABI fread).1.2.2.1.trans it.rbx)
  have seekBx : word seek.caller.args 3 = word w 3 := callee ▸
    congrArg (Value.get 64) (move.2.2.2.2.get 3 (by decide) (by decide))
  have tellBx : word tell.caller.args 3 = word mid.values 3 := tcallee ▸
    congrArg (Value.get 64) (callTell.2.2.get 3 (by decide) (by decide))
  exact told.1.1.2.2.1.trans (tellBx.trans (sought.1.1.2.2.1.trans (seekBx.trans
    (bx.trans (reads.space.2.2.trans (firstFp.trans (opened.same.trans opened.initialized.1.symm)))))))

theorem beforeStore {a b : KernelData} (time : TimersExpired a b) (p v : Ptr)
    {k : KernelData} (eqn : a = memStore k p v) :
    ∃ m, TimersExpired k m ∧ b = memStore m p v := by
  induction time generalizing k with
  | refl => exact ⟨k,.refl _,eqn⟩
  | @expire a b file opened st dl tm found kind armed tail ih =>
    subst a
    obtain ⟨_,stored⟩ := (KeptBytes.store k p v).eq
    have actual : k.openFiles.openFiles.get? file = some opened := by rw [stored] at found; exact found
    obtain ⟨m,h,atEnd⟩ := ih (k:=expiredKernel k file st dl tm) (memStore_expiredKernel ..).symm
    exact ⟨m,.expire tm actual kind armed h,atEnd⟩

noncomputable abbrev Entered (v : Regs) (k : KernelData) : Thread KernelData :=
  ⟨"fclose",0,0,⟨v,Fn.fclose.b0 place_fclose,k⟩,frames 17 0x402083 []⟩

theorem closeSuffix {l ds0 H0 p pages ds x} {out : Fdopen.Out} {pin}
    (rules : LocalRules)
    (atX : AtThread l ds0 H0 (.fileOpen (word p.mid.values 0) p.J) ds x
      (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) out.values out.store []))
    (fo : ReaderFopenContext l ds0 H0 p.a)
    (ctx : B16CloseContext l p (reg (atPrefix l ds0) .rdi)) (owner : FileOwner p)
    (apart : ReaderPathApart l ds0 p.J)
    (history : ∀ k, TimersExpired out.store k →
      ToldAt p pages 488 (fun _ _ => ([] : List Unit)) [] [] {out with store := k})
    (slotEq : slot out.values = readerSp l ds0 - 96)
    (lay : layout l ds0 out.values out.store) (path : pathAt l ds0 out.store)
    (finish : ∀ {k w z o rs q}, TimersExpired out.store k → FileArgs out.values w →
      let a := checkpointFileContextWith (closeCall {out with store := k} w) l.ports.model p.a.E p.J p.a.tp
        (reg (atPrefix l ds0) .rdi)
      (Fclose.Timer.spec l.tid).post a o rs →
      ReaderFrame l ds0 H0 .closed q z.machine → ReaderExtra l ds0 z.machine.external →
      ReaderSentinels l ds0 z.machine.external → Agrees instrs.lifting z →
      Running z l.tid (Returned o) → OnlyTask z.machine l.tid → Suffix pin l q) :
    Suffix pin l ds := by
  have site := ctx (history _ (.refl _))
  obtain ⟨w,step,move⟩ := fcloseCall out.values out.store [] site.size site.push
  rw [Thread.enterFn_of_func Fclose.lookup, Thread.enter_of_func Fclose.lookup] at step
  let last := Entered w (closeStore out.values out.store)
  have walk : ReaderWalk (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) out.values out.store [])
      (last.withStore (closeStore out.values out.store)) := by
    apply ReaderWalk.ofBlock (StepsN.of_blockStep (F:=Fn.read_checkpoint.ir place_read_checkpoint) Llama2c.ReadCheckpoint.lookup step) rfl
    · change 0 + max 1 ((Fn.read_checkpoint.counts 16).length - 0) ≤ (Fn.read_checkpoint.counts 16).length
      decide +kernel
    · exact CheckpointNative.Locality.read_checkpoint.blocks 16 _ rfl
    · check_file_body Fn.read_checkpoint.b16
  intro tail live
  have fr := atX.frame
  have first : AtPrefixVM l ds ds x (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) out.values out.store []) :=
    ⟨List.prefix_refl _,fr.ex,fr.at_,fun _ lo _ lt => (Nat.not_lt_of_ge lo.length_le lt).elim,
      atX.agrees,atX.running,atX.only,fr.physical.1,fr.physical.2,fr.kernel⟩
  apply walkSites last (closeStore out.values out.store) _ tail first walk (.refl _) live
  intro q y m vm elapsed
  obtain ⟨pref,ex,atY,no,ag,run,only,phys,pipe,kernel⟩ := vm
  have st : m = y.machine.external := (running_relation ag run).store
  have st0 : out.store = x.machine.external := (running_relation atX.agrees atX.running).store
  have writes := closeFrame out.values out.store
  have within_ : ∀ r ∈ closeWrites out.values,
      ((readerSp l ds0 - 96).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 + 392).toNat) := by
    intro r hr
    have low := fr.statics.floor
    have high : (readerSp l ds0).toNat ≤ 2 ^ 47 := Nat.le_trans fr.statics.top (by decide)
    rcases List.mem_cons.mp hr with rfl | hr
    · right
      change _ ≤ (word out.values 13).toNat ∧ (word out.values 13).toNat + 8 ≤ _
      rw [lay.2.2.1]
      simp only [BitVec.toNat_add]
      change ((readerSp l ds0).toNat + 104) % 2 ^ 64 ≤ ((readerSp l ds0).toNat + 384) % 2 ^ 64 ∧
        ((readerSp l ds0).toNat + 384) % 2 ^ 64 + 8 ≤ ((readerSp l ds0).toNat + 392) % 2 ^ 64
      omega
    · obtain rfl := List.mem_singleton.mp hr
      left
      change _ ≤ (slot out.values).toNat ∧ (slot out.values).toNat + 8 ≤ _
      rw [slotEq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ _; omega)),
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ _; omega))]
      change (readerSp l ds0).toNat - 96 ≤ (readerSp l ds0).toNat - 96 ∧
        (readerSp l ds0).toNat - 96 + 8 ≤ (readerSp l ds0).toNat - 48
      omega
  have cert := rules.ofKeptBytesGlobal l fr (st0 ▸ writes) (fun r h => Or.inr (within_ r h))
    (st0 ▸ st ▸ elapsed) pref ex atY no ⟨phys,pipe⟩ kernel
  obtain ⟨m₁,h₁,e₁⟩ := beforeStore elapsed (slot out.values) 0x402083 rfl
  obtain ⟨m₀,h₀,e₀⟩ := beforeStore h₁ (word out.values 13) (word out.values 0) rfl
  let out' : Fdopen.Out := {out with store := m₀}
  have told := history _ h₀
  have site' := ctx told
  let a := checkpointFileContextWith (closeCall out' w) l.ports.model p.a.E p.J p.a.tp (reg (atPrefix l ds0) .rdi)
  have meq : a.caller.mem = m := by rw [e₁,e₀]
  have ent : Thread.enterFn image "fclose" w y.machine.external (frames 17 0x402083 []) = some (last.withStore m) := by
    rw [← st, Thread.enterFn_of_func Fclose.lookup, Thread.enter_of_func Fclose.lookup]; rfl
  have entry : CallEntry l "fclose" w q y (last.withStore m) (frames 17 0x402083 []) := ⟨ent,ex,atY,ag,run,only,⟨phys,pipe⟩,kernel⟩
  have pre : (Fclose.Timer.spec l.tid).pre a w y.machine.external :=
    ⟨⟨rfl,(meq.trans st).symm⟩,(congrArg KernelData.current (meq.trans st)).trans run.current, (site'.admits w move).2.1⟩
  obtain ⟨_,_,fo⟩ := fo
  have rsp := move.2.1.trans slotEq
  have fileEq : Fclose.fp a.caller = word p.mid.values 0 := move.1.trans (toldFile (out := out') told)
  have context : ReaderFcloseContext l ds0 (word p.mid.values 0) p.J a :=
    ⟨rsp,rfl,rfl,fileEq,by change p.a.E = _; rw [fo]; rfl,rfl,
      by change p.a.tp = _; rw [fo]; rfl,rfl,rfl,fileEq⟩
  have regEntry : ReaderCallEntry l ds0 w := ⟨rsp,
    (congrArg (Value.get 64) (move.2.2.get 53 (by decide) (by decide))).trans lay.2.2.2.2.2.1⟩
  have pc : a.caller.ret = 0x402083 := by
    change memLoad (memStore _ (slot out.values) (0x402083 : Ptr)) (word w 4) 64 = _
    rw [move.2.1]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((writable_memStore_iff _).mpr site'.push)
  exact fromFclose rules cert.1 entry pre context regEntry pc
    (cert.2.1 (st0 ▸ pathAt_iff_extra.mp path)) apart (cert.2.2 (st0 ▸ lay.sentinels')) owner
    (fun post => finish h₀ move post)

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites
