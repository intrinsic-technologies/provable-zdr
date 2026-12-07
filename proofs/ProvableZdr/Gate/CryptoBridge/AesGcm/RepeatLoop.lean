import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatInput

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.Lift

/-- The primitive's actual bare loop invariant with a remaining iteration count. -/
def RepeatOp.loop [Bindings] (op : RepeatOp) (s : RamState) (remaining : Nat) : Prop :=
  match op with
  | .movsb => RepMovsbLoop s remaining
  | .movsq => ReadyRepLoop 0x48 s remaining
  | .stosb => RepStosbLoop s remaining
  | .stosq => RepStosqLoop 0x48 s remaining

theorem RepeatOp.start_loop [Bindings] (op : RepeatOp) {s : RamState} {pc}
    (guard : op.aggregatePre pc s) (nz : rcx.read s ≠ 0) (ready : ReadyToStep s)
    (code : CodeIn (codeRange pc op.bytes) s) : op.loop s (rcx.read s).toNat := by
  rcases guard with ⟨_, zero⟩ | pre
  · exact False.elim (nz zero)
  cases op
  case movsb | movsq =>
    exact ⟨ready.midRep, pre.df, pre.rip ▸ code.bytesAt, pre.rip ▸ code.low (by decide) (by decide),
      (by simp), pre.srcLow, pre.dstLow, pre.srcMem, pre.dstMem, pre.disjoint,
      pre.dstTables, pre.rip ▸ pre.dstCode⟩
  case stosb | stosq =>
    exact ⟨ready.midRep, pre.df, pre.rip ▸ code.bytesAt, pre.rip ▸ code.low (by decide) (by decide),
      (by simp), pre.dstLow, pre.dstMem, pre.dstTables, pre.rip ▸ pre.dstCode⟩

/-- The existing loop invariants advance on the same raw successor as the
paired Linux step; determinism identifies the successor with the primitive's. -/
theorem RepeatOp.next_loop [inst : Bindings] (op : RepeatOp) (stride : Prelude.UnitStringStride inst)
    {r t : RamState} {n} (before : op.loop r (n+2)) (step : Machine.step r = some (.next t)) :
    op.loop t (n+1) := by
  have rex : RexWPrefix (0x48 : UInt8).toBitVec := by decide
  cases op with
  | movsb =>
    have h : RepMovsbLoop r (n+2) := before
    obtain rfl := Machine.StepResult.next.inj (Option.some.inj (step.symm.trans (h.step stride (by omega))))
    exact h.next
  | stosb =>
    have h : RepStosbLoop r (n+2) := before
    obtain rfl := Machine.StepResult.next.inj (Option.some.inj (step.symm.trans (h.step stride (by omega))))
    exact h.next
  | movsq =>
    have h : ReadyRepLoop 0x48 r (n+2) := before
    obtain rfl := Machine.StepResult.next.inj (Option.some.inj (step.symm.trans (h.step stride rex (by omega))))
    exact h.next
  | stosq =>
    have h : RepStosqLoop 0x48 r (n+2) := before
    obtain rfl := Machine.StepResult.next.inj (Option.some.inj (step.symm.trans (h.step stride rex (by omega))))
    exact h.next

/-- Each nonempty iteration has the first-try RAM guard for its actual byte
or quadword, including page-table separation for its destination. -/
theorem RepeatOp.loop_guard [Bindings] (op : RepeatOp) {r : RamState} {pc n} (ip : r.RIP = pc)
    (before : op.loop r (n+1)) : op.pre pc r := by
  cases op with
  | movsb | movsq =>
    first | change RepMovsbLoop r _ at before | change ReadyRepLoop 0x48 r _ at before
    have sl := before.srcLow
    have dl := before.dstLow
    refine ⟨⟨ip, before.df, MemReadable.readable ⟨by omega, fun i hi => before.srcMem _ (by omega)⟩,
      MemWritable.writable ⟨by omega, fun i hi => before.dstMem _ (by omega), ?_⟩⟩, before.rcx_ne (by omega)⟩
    have apart := before.dstTables
    omega
  | stosb | stosq =>
    first | change RepStosbLoop r _ at before | change RepStosqLoop 0x48 r _ at before
    have dl := before.dstLow
    refine ⟨⟨ip, before.df, MemWritable.writable ⟨by omega, fun i hi => before.dstMem _ (by omega), ?_⟩⟩,
      before.rcx_ne (by omega)⟩
    have apart := before.dstTables
    omega

end ProvableZdr.Gate.CryptoBridge.AesGcm
