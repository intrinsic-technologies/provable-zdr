import ProvableZdr.Gate.Proof.Machine.Cut.Interval
import ProvableZdr.Gate.Proof.Machine.Cut.PeerMonitor
import ProvableZdr.Gate.Proof.Machine.Cut.CursorUnique
import ProvableZdr.Gate.Contracts.Wire.Frames

/-! The PID-1 program-counter fields of `MachineCuts`, stated over PID 1's visible context
instead of the processor, so that they survive edges on which PID 1 is parked. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser CallSetup

structure PcCut (h : List Edge) (w : Cursor) (s : KernelState) (ctx : Machine.ThreadContext) : Prop where
  record : ctx.RIP = BitVec.ofNat 64 ReleasePC.readFrame →
    RecordMemory s (rxAt installed h) (monAt installed h).session.phase w.ready w.next
  serving : ctx.RIP.toNat ∈ [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES] →
    ∃ k, HasKeys (rxAt installed h) k ∧ keysAt s k ∧ w.ready = true ∧ w.next < 2^64 ∧
      bytesAt s 0x5510d0 (littleBytes 8 w.next)
  send : ctx.RIP.toNat ∈ ReleasePC.frameWrites →
    ∃ f next, (monAt installed h).session.phase = .sending f next ∧
      bytesAt s 0x5510e1 f.encode ∧ ctx.get .rdx = BitVec.ofNat 64 f.encode.size ∧
      f.encode.size ≤ 13889
  paused : ctx.RIP.toNat = ReleasePC.pause →
    ∀ off < 0x14c728, bytesAt s (0x408000 + off) (octets [0])
  createOpen : ctx.RIP = 0x4003b0 → ∃ kw keys, (monAt installed h).session.phase = .creating kw keys

private theorem captureGet (s : KernelState) (r : X86.Syntax.Reg) :
    (Machine.ThreadContext.capture s).get r = s.regValue r := by
  cases r <;> rfl

/-- A prepared frame fits the 13889-byte send buffer. -/
theorem prepared_size_le {h s w ch f next b j} (p : PreparedSend installed h s w ch f next b j) :
    f.encode.size ≤ 13889 := by
  have := Contracts.Wire.public_frame_bound p.authorized.public
  rw [wire_size]; omega

/-- The cut at a state where PID 1 runs, in context form. -/
theorem pcCut_of_cuts {h s w t} (cuts : MachineCuts installed h s w)
    (prepared : s.RIP.toNat ∈ ReleasePC.frameWrites →
      ∃ ch f next b j, PreparedSend installed h s w ch f next b j)
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some t)
    (user : t.phase = .user) : PcCut h w s (Machine.ThreadContext.capture s) where
  record pc := cuts.record ⟨cur, by simp [found, user, Task.Phase.isUser], pc⟩
  serving pc := cuts.serving cur pc
  send pc := by
    obtain ⟨f, n, a, b, c⟩ := cuts.send cur pc
    obtain ⟨_, f', n', _, _, p⟩ := prepared pc
    have same : Phase.sending f n = Phase.sending f' n' := a.symm.trans p.phase
    cases same
    exact ⟨f, n, a, b, by rw [captureGet]; exact c, prepared_size_le p⟩
  paused pc := cuts.paused cur pc
  createOpen pc := cuts.createOpen ⟨cur, by simp [found, user, Task.Phase.isUser]⟩ pc

/-- The program-counter fields of `MachineCuts` at a state whose visible context carries the cut,
when PID 1 is never parked while it is the current task. -/
theorem pcFields_of_pcCut {h w u ctx} (pc : PcCut h w u ctx)
    (shown : Control.scrubContext u = some ctx)
    (unparked : u.external.current = some pid1 → ∀ t, u.external.task? pid1 = some t → t.phase = .user) :
    (AtRecord u → RecordMemory u (rxAt installed h) (monAt installed h).session.phase w.ready w.next) ∧
    (u.external.current = some pid1 → u.RIP.toNat ∈ [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES] →
      ∃ k, HasKeys (rxAt installed h) k ∧ keysAt u k ∧ w.ready = true ∧ w.next < 2^64 ∧
        bytesAt u 0x5510d0 (littleBytes 8 w.next)) ∧
    (u.external.current = some pid1 → u.RIP.toNat ∈ ReleasePC.frameWrites →
      ∃ f next, (monAt installed h).session.phase = .sending f next ∧
        bytesAt u 0x5510e1 f.encode ∧ u.regValue .rdx = BitVec.ofNat 64 f.encode.size) ∧
    (u.external.current = some pid1 → u.RIP.toNat = ReleasePC.pause →
      ∀ off < 0x14c728, bytesAt u (0x408000 + off) (octets [0])) ∧
    CreateOpenCut installed h u := by
  have capture : u.external.current = some pid1 → ctx = Machine.ThreadContext.capture u := by
    intro cur
    cases found : u.external.task? pid1 with
    | none => simp [Control.scrubContext, found] at shown
    | some t =>
      have user := unparked cur t found
      simpa [Control.scrubContext, found, user, cur, bind, Option.bind, guard, pure] using shown.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨cur, _, rip⟩
    exact pc.record (by rw [capture cur]; exact rip)
  · intro cur rip
    exact pc.serving (by rw [capture cur]; exact rip)
  · intro cur rip
    obtain ⟨f, n, a, b, c, _⟩ := pc.send (by rw [capture cur]; exact rip)
    exact ⟨f, n, a, b, by rw [capture cur, captureGet] at c; exact c⟩
  · intro cur rip
    exact pc.paused (by rw [capture cur]; exact rip)
  · intro sel rip
    exact pc.createOpen (by rw [capture sel.1]; exact rip)

end ProvableZdr.Gate.Proof.Cut
