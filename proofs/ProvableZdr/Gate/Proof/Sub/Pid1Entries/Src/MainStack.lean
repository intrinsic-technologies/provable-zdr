import ProvableZdr.Gate.Contracts.Receive.MainStack
import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Census.StackAligned
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk

/-! # `gate_main`'s stack facts from the source facts

The walk's main-stack premises at one state of one history, from `SourceFacts` at that state and
(by `Sub.Pid1FdSources.src_at`) at the source of each of its edges. Nothing here reads the
global history induction.

* `switchAt_of_src`, `onlyStartAt_of_src`, `liveFramesAt_of_src`, `retAlignedAt_of_src`: the
  per-state premises of `Receive.mainStackInv_step_at` and `Receive.gate_main_ret_frame_on`.
* `mainStackInv_of_src`: `Receive.MainStackInv` along the history.
* `main_rsp_src`: at a selected PC in `gate_main`'s body, `RSP = 0x44bfa0`.
* `mainRet_src`: at `gate_main`'s RET (`0x4009b4`), the top frame returns to `0x40000f`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The table-jump bounds at the source, from the carried stack-switch fact. -/
theorem switchAt_of_src {h s} (src : SourceFacts h s) : Census.SwitchAt h s :=
  fun {_} _ active j pc => src.extra.stack.toSS.switch.bound active j pc

/-- Only `0x40000a` enters `gate_main` from outside it, at the source. -/
theorem onlyStartAt_of_src {h s} (src : SourceFacts h s) : Receive.Pid1OnlyStartAt h s :=
  Census.pid1OnlyStartAt_of_switch (switchAt_of_src src)

/-- The live return slots at the source, from the carried live frames. -/
theorem liveFramesAt_of_src {h s} (src : SourceFacts h s) : Receive.LiveFramesAt h s :=
  fun {_} _ => src.extra.liveFrames

/-- The RET alignment at the source, from the carried stack-switch fact. -/
theorem retAlignedAt_of_src {h s} (src : SourceFacts h s) : Receive.Pid1RetAlignedAt h s :=
  fun {_} inv active lo hi opcode =>
    (privconst% ProvableZdr.Gate.Census.StackAligned
      ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) src.extra.stack.toSS inv active lo hi opcode

/-- `Receive.MainStackInv` at a state with source facts, by induction along its history. -/
theorem mainStackInv_of_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Receive.MainStackInv h s := by
  have go : ∀ (n : Nat) {h s w}, h.length = n → Invariant installed h s w → SourceFacts h s →
      Receive.MainStackInv h s := by
    intro n
    induction n with
    | zero =>
      intro h s w hlen inv' _
      have empty : h = [] := List.eq_nil_of_length_eq_zero hlen
      cases inv'.reached with
      | boot _ loaded => exact Receive.mainStackInv_boot loaded
      | snoc => simp at empty
    | succ n ih =>
      intro h s w hlen inv' src'
      cases inv'.reached with
      | boot => simp at hlen
      | @snoc pre s0 d _ es _ step =>
        obtain ⟨prior, snap⟩ := inv'.prefix pre.length ⟨s0, d, s, es⟩ (by simp)
        have invPrev : Invariant installed pre s0 prior := by simpa using snap
        have srcPrev : SourceFacts pre s0 :=
          Sub.Pid1FdSources.src_at src' (pre := pre) (x := ⟨s0, d, s, es⟩) (tail := []) rfl
        exact Receive.mainStackInv_step_at
          (src'.extra.transfers (pre := pre) (e := ⟨s0, d, s, es⟩) (post := []) rfl)
          (onlyStartAt_of_src srcPrev) Pid1Phase.reply Pid1Phase.resume
          (liveFramesAt_of_src srcPrev) (retAlignedAt_of_src srcPrev)
          Receive.pid1VisibleKept_closed invPrev srcPrev.machine step
          (ih (by simpa using hlen) invPrev srcPrev)
  exact go h.length rfl inv src

/-- At any selected PC in `gate_main`'s body, PID 1's stack pointer is `0x44bfa0`
(`Receive.gateMain_body_rsp` from the source facts). -/
theorem main_rsp_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (body : Receive.MainRows.InMainBody s.RIP.toNat) :
    s.regValue .rsp = 0x44bfa0 :=
  ((mainStackInv_of_src inv src).1 _ (Control.activeContext sel.1 sel.2)).2.2.2.2.2.2.2.2 body

/-- At `gate_main`'s RET the top frame is the one `0x40000a` pushed
(`Receive.gate_main_ret_frame` from the source facts). -/
theorem mainRet_src {h s w f older} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (atPC : s.RIP = 0x4009b4) (head : callStack h = f :: older) :
    f.continuation = 0x40000f :=
  Receive.gate_main_ret_frame_on SourceFacts (fun src split => Sub.Pid1FdSources.src_at src split)
    onlyStartAt_of_src Pid1Phase.reply Pid1Phase.resume liveFramesAt_of_src retAlignedAt_of_src
    (fun src => src.machine) inv src active atPC head

end ProvableZdr.Gate.Proof.Pid1Entries
