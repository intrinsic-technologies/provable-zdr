import ProvableZdr.Llama2c.MapWeights.MallocSites
import ProvableZdr.Llama2c.RunState.HeapFrame
import ProvableZdr.Llama2c.ReadCheckpoint.Lift
import ProvableZdr.Mallocng.ScratchDepth.MallocSpec
import ProvableZdr.Mallocng.Free.Public
import ProvableZdr.Llama2c.Basic.Contracts

namespace ProvableZdr.Llama2c.MapWeights.Allocation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Compute.Forward Img.Fn.memory_map_weights

set_option maxRecDepth 16000

abbrev allocSpec := ReadCheckpoint.relax (ScratchDepth.mallocTightSpec 720 replyRule)

def writes (a : Allocation) (v : Regs) : List Range := match a with
  | .descriptor .tokens => [(word v 12 + 24,8),(word v 12 + 88,8)]
  | .embedding => [(word v 6 + 8,8),(word v 12,8),(word v 4 + 48,8)]
  | .descriptor .query => [(word v 4 + 8,4)]
  | .descriptor .key => [(word v 12 + 32,8),(word v 4 + 8,8),(word v 4 + 64,8),(word v 4 + 56,8),(word v 4 + 48,8)]
  | .descriptor .value => [(word v 12 + 40,8),(word v 4 + 72,8),(word v 4 + 64,8),(word v 4 + 56,8),(word v 4 + 16,8)]
  | .descriptor .attentionOut => [(word v 12 + 48,8),(word v 4 + 56,8),(word v 4 + 16,8)]
  | .descriptor .gate => [(word v 12 + 56,8),(word v 4 + 16,8)]
  | .descriptor .down => [(word v 12 + 64,8),(word v 4,8)]
  | .descriptor .up => [(word v 12 + 72,8),(word v 4,8)]
  | .descriptor .classifier => []

theorem prepareFrame (a : Allocation) (v : Regs) (m : KernelData) : KeptBytes m (a.prepared v m) (a.writes v) := by
  cases a
  case' descriptor f => cases f
  all_goals first
    | exact KeptBytes.refl m []
    | exact KeptBytes.store ..
    | exact (KeptBytes.store ..).trans (KeptBytes.store ..)
    | exact ((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)
    | exact ((((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans
        (KeptBytes.store ..)).trans (KeptBytes.store ..)

theorem pushFrame (a : Allocation) (v : Regs) (m : KernelData) :
    KeptBytes m (a.pushed v m) (a.writes v++[(word v 4-8,8)]) :=
  (prepareFrame a v m).trans (KeptBytes.store ..)

theorem Room.push {a v m} (h : Room a v m) : Writable Img.image.code m (word v 4-8) 8 := by
  cases a
  case' descriptor f => cases f
  all_goals
    simp only [Room] at h
    first
      | exact h
      | exact h.2.2
      | exact h.2.2.2
      | exact h.2.2.2.2
      | exact h.2.2.2.2.2.2
      | exact h.2.2.2.2.2.2.2.2.2

noncomputable def child (a : Allocation) (v w : Regs) (m : KernelData) : Call := ⟨w,a.pushed v m⟩

theorem savedPC {a v w m} (room : Room a v m) (args : Args a v w) : (a.child v w m).ret=a.retPC := by
  change memLoad (memStore _ (word v 4-8) a.retPC) (word w 4) 64=_
  rw [args.rsp]
  exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ ((prepareFrame a v m).writable room.push)

noncomputable def resumeBody : Allocation → Body KernelData
  | .descriptor .tokens => b3 π
  | .embedding => b5 π
  | .descriptor .query => b9 π
  | .descriptor .key => b13 π
  | .descriptor .value => b16 π
  | .descriptor .attentionOut => b19 π
  | .descriptor .gate => b22 π
  | .descriptor .down => b25 π
  | .descriptor .up => b28 π
  | .descriptor .classifier => b34 π

/-- At every site the CALL enters 144 bytes below the mapper's caller. A's
    remaining 1024 bytes are contained within the 1168-byte outer window. -/
theorem mallocPre {a v w m} (args : Args a v w) (room : Room a v m)
    {E H tp keep rsp below above} (heap : HeapHere E H tp keep m rsp below above)
    (init : H.ctx.initDone≠0) (safe : ∀ x∈a.writes v++[(word v 4-8,8)], HeapSafe H tp x)
    (sp : word v 4=rsp-136) (deep : 1168≤below) (top : 8≤above) (codeEq : E.code=Img.code)
    (fs : word v 53=tp) (df : v[22].get 1=0) (aligned : rsp.toNat%16=8)
    (errno : Outside rsp below above (errnoAddr tp) 4)
    /- R35 room/auxv at weights malloc. -/
    (mallocRoom : (a.request v).toNat ≤ 9223372036854771710 →
      DataRoom (a.pushed v m) H (Budget.need (a.request v).toNat))
    (keepScratch : ∀ x∈keep, NumDisjoint x (rsp-1168,stackScratch)) :
    allocSpec.pre ⟨a.child v w m,E,H,tp,keep⟩ w (a.pushed v m) := by
  have after := heap.keptSafe init (pushFrame a v m) safe
  have childSP : (a.child v w m).rsp=rsp-144 := by change word w 4=_; rw [args.rsp,sp]; bv_omega
  have nat := heap.window.at_ (k:=144) (by omega)
  change (rsp-144).toNat=rsp.toNat-144 at nat
  have childAlign : (a.child v w m).rsp.toNat%16=8 := by
    rw [childSP,nat]; have low := heap.window.low; omega
  have ret : (a.child v w m).Returnable := by
    constructor
    · change Readable (a.pushed v m) _ 8; rw [childSP]
      exact after.window.readAt (k:=144) (by omega) (by omega)
    · rw [savedPC room args]
      cases a with
      | embedding => decide +kernel
      | descriptor f => cases f <;> decide +kernel
  exact ⟨after.pre (k:=144) codeEq rfl childSP deep top ret
    (by change word w 53=_; unfold word; rw [args.tls]; exact fs)
    (args.df ▸ df) childAlign errno (by
      intro n eq bound
      have req : (a.request v).toNat = n :=
        (congrArg BitVec.toNat args.bytes).symm.trans (Option.some.inj eq)
      exact req ▸ mallocRoom (req.symm ▸ bound)) keepScratch,heapReplyRule _⟩

end ProvableZdr.Llama2c.MapWeights.Allocation
