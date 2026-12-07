import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Composition.CallLegs

/-- Use the kernel store at the observed entry, retaining the registers, heap and caller's ranges. -/
def atStore (c : HeapCall) (k : KernelData) : HeapCall := {c with call := {c.call with mem := k}}

private theorem preAtExpiry {c : HeapCall} {m args depth request}
    (h : HeapPre (atStore c m) args m depth request) (file st dl tm) :
    HeapPre (atStore c (expiredKernel m file st dl tm)) args (expiredKernel m file st dl tm) depth request := by
  have sys : HeapSys (expiredKernel m file st dl tm) :=
    ⟨⟨currentQuiet_expiredKernel h.sys.ready.quiet file st dl tm,
       noKvm_expiredKernel h.sys.ready.kvm file st dl tm, h.sys.ready.noHandler⟩,
     h.sys.space, ⟨h.sys.allocated.files,h.sys.allocated.mapped⟩,h.sys.files,h.sys.process⟩
  exact {
    holds := ⟨h.holds.1,rfl⟩
    ret := h.ret
    inj := h.inj
    inv := heapAfterExpiry h.inv file st dl tm
    errno := h.errno
    fs := h.fs
    df := h.df
    stack := h.stack
    keepApartAtLeastOne := h.keepApartAtLeastOne
    keepMappedAtLeastOne := h.keepMappedAtLeastOne
    scratchApart := h.scratchApart
    sys := sys
    auxv := h.auxv
    rspAlign := h.rspAlign
    tlsApart := h.tlsApart
    code := h.code
    room := h.room }

/-- Every timer-shifted entry has a native precondition indexed by its actual kernel store. -/
theorem preAtObservedStore {c : HeapCall} {m k args depth request}
    (history : TimersExpired m k) (h : HeapPre (atStore c m) args m depth request) :
    HeapPre (atStore c k) args k depth request := by
  induction history with
  | refl => exact h
  | expire _ _ _ _ _ ih => exact ih (preAtExpiry h _ _ _ _)

theorem mallocAtObservedStore {c : HeapCall} {k args}
    (h : (mallocSpec replyRule).pre c args c.call.mem) (history : TimersExpired c.call.mem k) :
    (mallocSpec replyRule).pre (atStore c k) args k := by
  refine ⟨preAtObservedStore (c:=c) history h.1,?_⟩
  change HeapRuleAt k.current replyRule
  rw [history.memory.2.2.1]
  exact h.2

end ProvableZdr.Llama2c.RunState.Machine
