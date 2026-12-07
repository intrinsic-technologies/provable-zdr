import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Stages
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointEntryStages

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Interior Mallocng Mallocng.ScratchDepth.Interior
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointSiteStages
open Llama2c.ReadCheckpoint.CheckpointReadObligations

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem rawTimers {l v k m} (entry : RawOpenEntry l ⟨v,k⟩) (time : TimersExpired k m) :
    RawOpenEntry l ⟨v,m⟩ := by
  induction time with
  | refl => exact entry
  | @expire k _ id opened st dl tm hit ht hd _ ih =>
    obtain ⟨room⟩ := entry.lookup
    apply ih
    exact { entry with
      frame := entry.frame.ofMemory rfl rfl
      sys := entry.sys.expiredKernel tm hit ht hd
      lookup := ⟨{room with noKvm := noKvm_expiredKernel room.noKvm ..}⟩ }

theorem prepare {l v k w} (shape : OpenArgs v w) (push : Writable code k (slot v) 8)
    (raw : RawOpenEntry l (rawCall v w k)) :
    (rawCall v w k).ret = 0x40208f ∧ openSpec.pre (w,(rawCall v w k).mem) w (rawCall v w k).mem := by
  let c := rawCall v w k
  have pc : c.ret = 0x40208f := by
    change memLoad (memStore k (slot v) _) (word w 4) 64 = _
    rw [shape.2.2.2.1]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ push
  refine ⟨pc,rawCheckpointOpenPre l c (Classical.choice raw.lookup) raw.tree shape.2.1 raw.wide ?_ raw.pathApart⟩
  apply raw.frame.wrapper raw.sys.ready raw.fs
  · exact ⟨by simpa using raw.frame.read (i:=0) (n:=8) (by decide) (by decide),pc ▸ by decide⟩
  · decide

private theorem postKeeps {c rs} (o : Fdopen.Out) :
    ExpiryKeeps (fun k => (Musl.openSpec code).post c {o with store := k} rs) := by
  rintro k file opened st dl tm hit ht hd ⟨⟨t,s,d,v,dst,cur,before,call,paths⟩,unmapped⟩
  refine ⟨⟨t,s,d,v,dst,cur,before,call,?_⟩,unmapped⟩
  rcases paths with ⟨set,s₂,d₂,r₂,k₂,rs,pre,sys,res,rsp,saved,tag,after⟩ |
      ⟨skip,rs,res,rsp,saved,tag,after⟩
  · exact .inl ⟨set,s₂,d₂,r₂,k₂,rs,pre,sys,res,rsp,saved,tag,
      Musl.CallsKeptApart.expiredKernel after file opened st dl tm hit ht hd⟩
  · exact .inr ⟨skip,rs,res,rsp,saved,tag,
      Musl.CallsKeptApart.expiredKernel after file opened st dl tm hit ht hd⟩

theorem exactPost {c o rs} (post : openSpec.post c o rs) : (Musl.openSpec code).post c o rs := by
  obtain ⟨nom,orig,time,eqn⟩ := post
  rw [eqn]
  exact (postKeeps nom).along time orig

theorem tag {c : Call} {o rs} (post : openSpec.post (c.args,c.mem) o rs) :
    o.tag = some ⟨64,c.ret⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,rest⟩ := (exactPost post).1
  rcases rest with ⟨_,_,_,_,_,_,_,_,wr⟩ | ⟨_,_,wr⟩ <;> exact wr.2.2.2.1

noncomputable abbrev openThread (v : Regs) (k : KernelData) : Thread KernelData :=
  ⟨"open",0,0,⟨v,Fn.open_.b0 place_open_,k⟩,frames 18 0x40208f []⟩

theorem enterOpen (v : Regs) (k : KernelData) :
    Thread.enterFn image "open" v k (frames 18 0x40208f []) = some (openThread v k) := by
  have lookup : image.func "open" = some (Fn.open_.ir place_open_) := rfl
  rw [Thread.enterFn_of_func lookup,Thread.enter_of_func lookup]; rfl

structure OpenAt (l : Launch) (ds0 : List Decision) (H0 : HeapState) (c : Call)
    (ds : List Decision) (x : State image) : Prop where
  actual : AtThread l ds0 H0 .closed ds x (openThread c.args c.mem)
  raw : RawOpenEntry l c
  ret : c.ret = 0x40208f
  flags : word c.args 6 = 0
  path : word c.args 7 = reg (atPrefix l ds0) .rdi
  regs : ReaderCallEntry l ds0 c.args
  extra : ReaderExtra l ds0 c.mem
  layout_ : layout l ds0 c.args c.mem
  header : parsedHeader l ds0 x.machine
  source : sourceAt l ds0 x.machine

theorem OpenAt.mem {l ds0 H0 c ds x} (h : OpenAt l ds0 H0 c ds x) : c.mem = x.machine.external :=
  (running_relation h.actual.agrees h.actual.running).store

theorem OpenAt.pre {l ds0 H0 c ds x} (h : OpenAt l ds0 H0 c ds x) :
    openSpec.pre (c.args,c.mem) c.args x.machine.external := by
  rw [←h.mem]
  apply rawCheckpointOpenPre l c (Classical.choice h.raw.lookup) h.raw.tree h.flags h.raw.wide _ h.raw.pathApart
  apply h.raw.frame.wrapper h.raw.sys.ready h.raw.fs
  · exact ⟨by simpa using h.raw.frame.read (i:=0) (n:=8) (by decide) (by decide),h.ret ▸ by decide⟩
  · decide

end ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites
