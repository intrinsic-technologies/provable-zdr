import ProvableZdr.Llama2c.Musl.Mman.Wrapper
import ProvableZdr.Llama2c.Main.Cleanup.ClosePhysical

namespace ProvableZdr.Llama2c.Main.Cleanup.Close
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl

/-- The AIO return, sixth argument, and return into close's third block. -/
def beforeWrites (v : Regs) : List Range := [(word v 4-16,8),(word v 4-24,8),(word v 4-32,8)]

/-- A successful normalization writes only the return address for
__syscall_ret. Both intervening phase changes and every permitted expiry
refer to the actual stores on either side of the recorded close. -/
def History (v : Regs) (m final_ : KernelData) (rs : List (KernelState × Decision)) : Prop :=
  ∃ tid s answers val dst cp initial resume middle,
    m.current=some tid ∧ rs=[(s,.reply answers)] ∧
    KeptBytes m cp (beforeWrites v) ∧ TimersExpired cp initial ∧ PhaseChanged initial s.external tid ∧
    CallReplied s (.reply answers) Syscalls.Files.Close.number (·=closeArguments v) val dst ∧
    NoKvm s.external ∧ CloseOutcome s.external (closeArguments v) val dst ∧
    PhaseChanged dst resume tid ∧ TimersExpired resume middle ∧
    (¬ErrorResult (closeResult val) → Musl.Mman.StoredThen middle final_ [(word v 4-16,8)])

/-- The converter pushes its own saved word and return PC and writes TLS
errno on failure. A successful close only pushes its return PC at RSP − 16. -/
noncomputable def writes (v : Regs) (m : KernelData) (result : BitVec 64) : List Range :=
  (beforeWrites v ++ [(word v 4-16,8)]) ++
    if result = -1 then [(word v 4-32,8),(word v 4-48,8),(errnoSlotOf v m,4)] else []

noncomputable def spec (cm : UserProcess.CodeMap) : CallsSpec :=
  {closeSpec cm with
    post := fun c o rs => (closeSpec cm).post c o rs ∧ History c.1 c.2 o.store rs ∧
      Physical c.2 o.store (writes c.1 c.2 (word o.values 0))}

/-- The register containing DF passes unchanged through every return of close. -/
theorem preservedDF {cm v m o rs} (post : (spec cm).post (v,m) o rs) : o.values[22]=v[22] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,returned⟩ := post.1
  exact returned.2.2.1 22 (by decide)

theorem History.expired {v m k rs} (h : History v m k rs) {file opened st dl}
    (time : TimeState) (found : k.openFiles.openFiles.get? file=some opened)
    (target : opened.target=.timerfd st) (armed : st.timer=.armed dl) :
    History v m (expiredKernel k file st dl time) rs := by
  obtain ⟨tid,s,a,raw,dst,cp,at_,r,b,cur,log,stack,prior,ph,replied,kvm,out,back,later,after_⟩ := h
  exact ⟨tid,s,a,raw,dst,cp,at_,r,b,cur,log,stack,prior,ph,replied,kvm,out,back,later,
    fun success => Musl.Mman.StoredThen.expiredKernel (after_ success) time found target armed⟩

end ProvableZdr.Llama2c.Main.Cleanup.Close
