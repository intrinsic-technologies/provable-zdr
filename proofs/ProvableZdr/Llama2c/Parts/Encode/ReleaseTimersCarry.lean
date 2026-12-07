import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Stages
import ProvableZdr.Llama2c.RunState.Machine.Retimed

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode Llama2c.BuildTokenizer.Encode
open ProvableZdr.Llama2c.RunState.Machine (atStore preAtObservedStore)

namespace ReleaseTimersCarry

/-! Block 21 reads the saved registers and tail-jumps to free. At the
    release boundary the registers, layout and selected heap are fixed.
    The physical execution may have taken timer steps since the encode
    path selected the release. We transport the precondition forwards
    and the allocator's return evidence backwards across these steps. -/

/-- Attach the pre-call expiries to the history recorded in the allocator's
    kernel frame. The allocator records that history with its task phase set. -/
private theorem kernelFromEarlier {m k out : KernelData}
    (times : TimersExpired m k) (frame : KernelKept k out) :
    KernelKept m out := by
  induction times with
  | refl => exact frame
  | @expire m _ file desc st dl tm found target armed _ ih =>
    obtain ⟨tid,task,phase,final,cur,lookup,elapsed,eqn,other,orig⟩ := ih frame
    refine ⟨tid,task,phase,final,cur,lookup,?_,eqn,other,orig⟩
    exact .expire tm found target armed elapsed

/-- The allocator's mapping, byte and file-system evidence can be read at
    the earlier entry. Its kernel evidence includes the earlier expiry. -/
private theorem frameFromEarlier {hc : HeapCall} {out H file st dl tm}
    (one : TimersExpired hc.call.mem (expiredKernel hc.call.mem file st dl tm))
    (frame : HeapFrame (atStore hc (expiredKernel hc.call.mem file st dl tm))
      (expiredKernel hc.call.mem file st dl tm) out H freeScratch) :
    HeapFrame hc hc.call.mem out H freeScratch where
  mappings := frame.mappings
  bytes := frame.bytes
  files := frame.files
  kernel := kernelFromEarlier one frame.kernel

/-- Move the free contract's entry back across a single expiry. In
    particular the output, filtered heap and allocator charge stay fixed. -/
private theorem postFromEarlier {hc : HeapCall} {o H file st dl tm}
    (one : TimersExpired hc.call.mem (expiredKernel hc.call.mem file st dl tm))
    (post : HeapPost (atStore hc (expiredKernel hc.call.mem file st dl tm))
      o H freeScratch none) :
    HeapPost hc o H freeScratch none where
  returns := post.returns
  inv := post.inv
  inj := post.inj
  errno := post.errno
  keep := post.keep
  frame := frameFromEarlier one post.frame
  sys := post.sys
  dataBase := post.dataBase
  keepAfterAtLeastOne := post.keepAfterAtLeastOne
  df := post.df
  charge := post.charge
  cold := post.cold

/-- Block 21 pops six registers from slots in the original encode frame.
    Their values and the caller's return word survive the expiry. -/
private theorem roomAfter {outer v m} (room : ReleaseRoom outer v m) (file st dl tm) :
    ReleaseRoom outer v (expiredKernel m file st dl tm) where
  reads := room.reads
  stack := room.stack
  ret := room.ret
  bx := room.bx
  bp := room.bp
  r12 := room.r12
  r13 := room.r13
  r14 := room.r14
  r15 := room.r15
  controls := room.controls

/-- Registers supplied by the retimed tail jump also satisfy the
    original release arguments. The return tag reads the same word. -/
private theorem argsBefore {outer v w m file st dl tm}
    (args : ReleaseArgs outer v w (expiredKernel m file st dl tm)) :
    ReleaseArgs outer v w m where
  pointer := args.pointer
  stack := args.stack
  saved := args.saved
  df := args.df
  ret := args.ret

/-- The selected heap supplies pointer ownership. Timer history
    transports the common heap precondition and the current-task rule. -/
private theorem freeAfter {hc : HeapCall} {k}
    (one : TimersExpired hc.call.mem k)
    (pre : (freeSpec replyRule).pre hc hc.call.args hc.call.mem) :
    (freeSpec replyRule).pre (atStore hc k) hc.call.args k := by
  refine ⟨preAtObservedStore (c := hc) one pre.1, pre.2.1, ?_⟩
  change HeapRuleAt k.current replyRule
  rw [one.memory.2.2.1]
  exact pre.2.2

/-- Retain the selected free and invoke its continuation with a postcondition
    indexed by the store at which that continuation was supplied. -/
private theorem releaseAfter {ec entry J ptr g v m file st dl tm}
    (release : SelectedEncode.Release ec entry J ptr g v m)
    (one : TimersExpired m (expiredKernel m file st dl tm)) :
    SelectedEncode.Release ec entry J ptr g v (expiredKernel m file st dl tm) := by
  refine {
    stack := roomAfter release.stack file st dl tm
    array := release.array
    count := release.count
    other := release.other
    heap := ?_
  }
  intro w args
  let hc : HeapCall := ⟨⟨w,m⟩,ec.loop.env,J,0x418078,encodeFreeKeep entry⟩
  obtain ⟨pointer,pre,owned,covered,next⟩ := release.heap w (argsBefore args)
  refine ⟨pointer,freeAfter (hc := hc) one pre,owned,covered,?_⟩
  intro o H post filtered bytes
  have original : HeapPost hc o H freeScratch none :=
    postFromEarlier (hc := hc) one post
  have kept : BytesKept m o.store H.allocs := bytes
  exact next o H original filtered kept

/-- Token IDs are read from the same array and count slot when the
    open-file description of a timer changes. -/
private theorem storedAfter {m array count ids}
    (stored : Stored m array count ids) (file st dl tm) :
    Stored (expiredKernel m file st dl tm) array count ids where
  read := stored.read
  number := stored.number
  cells := stored.cells

/-- Carry the witnesses for the selected release as a unit. The layout
    passed to free is also the layout witnessing the stored sequence. -/
private theorem dataAfter {ec entry J ptr v m file st dl tm}
    (data : ReleaseData ec entry J ptr v m)
    (one : TimersExpired m (expiredKernel m file st dl tm)) :
    ReleaseData ec entry J ptr v (expiredKernel m file st dl tm) := by
  obtain ⟨g,ids,release,stored,valid,cap⟩ := data
  have selected :
      SelectedEncode.Release ec entry J ptr g v (expiredKernel m file st dl tm) :=
    releaseAfter release one
  have tokens :
      Stored (expiredKernel m file st dl tm) g.array g.num ids :=
    storedAfter stored file st dl tm
  exact ⟨g, ids, selected, tokens, valid, cap⟩

end ReleaseTimersCarry

/-- Retime block 21, its selected free precondition and caller-frame continuation. -/
theorem releaseTimers : ReleaseTimers := by
  intro ec entry J ptr v m k data times
  induction times with
  | refl => exact data
  | @expire m _ file desc st dl tm found target armed _ ih =>
    have one := TimersExpired.expire tm found target armed (.refl _)
    have atExpiry := ReleaseTimersCarry.dataAfter data one
    exact ih atExpiry

end ProvableZdr.Llama2c.Parts.Encode
