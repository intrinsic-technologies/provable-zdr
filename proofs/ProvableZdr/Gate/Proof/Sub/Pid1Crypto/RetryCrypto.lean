import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.RetrySeed
import ProvableZdr.Gate.Proof.SoloAtCall
import ProvableZdr.Gate.Contracts.CallSetup.ValidatorReturn
import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! # The first scalar-validator return in a draw iteration -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge CallSetup Receive Sub.Kept

local instance : X86.Machine.Bindings := Platform.Profile.bindings 0

private theorem next_source {a z : KernelState} {front : List Edge} {x tail endState}
    (first : DispatcherPath a front z) (whole : DispatcherPath a (front ++ x :: tail) endState) :
    x.before = z := by
  induction first with
  | nil => cases whole; rfl
  | cons _ _ rest ih => cases whole with | cons _ _ path => exact ih path

private theorem framed_selected {a z body}
    (path : DispatcherPath a body z)
    (frame : ∀ x ∈ body, FramedEdge pid1 (fun _ _ _ => True) (fun _ => True)
      (fun t _ u => KernelTables t u) x) (solo : Solo pid1 a) :
    ∀ x ∈ body, Control.selected x.before := by
  induction path with
  | nil => simp
  | @cons t d u es rest endState st _ _ ih =>
    have ⟨cond, mine⟩ := frame _ List.mem_cons_self
    have next : Solo pid1 u := by
      rcases cond.2.2 with ⟨i, dec, who, _⟩ | ⟨other, _⟩
      · exact solo.of_tables (mine i dec who)
      · rcases solo.interleaving (fun _ _ => False) other st with view | dead
        · exact view.solo solo
        · contradiction
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨task, present, user⟩ := solo.user
      exact ⟨solo.current, by simp [present, user, Task.Phase.isUser]⟩
    · exact ih (fun e mem => frame e (List.mem_cons_of_mem _ mem)) next x later

/-- Every step from a certified CALL through its first return is draw-free. -/
theorem quiet_crypto_return {pre call mid t w im ret}
    (inv : Invariant installed (pre ++ call :: mid) t w) (issued : CryptoCall im call ret)
    (cert : CertifiedInvocation im call ret) (off : ¬ChildWindow call.before.RIP.toNat)
    (inside : ∀ x ∈ mid, ¬ (ParentUser x.before ∧ x.before.RIP.toNat = ret ∧
      reg x.before .rsp = reg call.before .rsp)) :
    (∀ x ∈ call :: mid, AttestDrawEdge x) ∧ (rxAt installed (call :: mid)).draws = [] := by
  obtain ⟨_, src⟩ := inv_split inv rfl
  have trace := (last_segment (e := call) inv.reached).2
  have framed : ∀ x ∈ mid, FramedEdge pid1 (fun _ _ _ => True) (fun _ => True)
      (fun s _ u => KernelTables s u) x := by
    rcases interval_with_frame (I := fun _ => True) (keeps := fun s _ u => KernelTables s u)
        cert.cert (fun _ => trivial) (fun _ => trivial) (fun live run => (cert.ownFrame live run).tables)
        cert.path cert.entry trace with ⟨all, _⟩ | ⟨g, rest, z, split, path, done_, all⟩
    · exact all
    · cases rest with
      | nil => simpa [split] using all
      | cons x tail =>
        have before := next_source path (split ▸ trace)
        obtain ⟨ref, _⟩ := done_.user
        have user : ParentUser z := ⟨ref.selected, by rw [← Option.some_get ref.present]; exact ref.user⟩
        apply False.elim
        apply inside x (by simp [split])
        rw [before]
        exact ⟨user, (congrArg BitVec.toNat done_.pc).trans cert.returnPC,
          congrArg BitVec.toNat (done_.sp.trans cert.returnSP)⟩
  have sel := CallSetup.active issued
  have each := framed_selected trace framed (Refined.soloAtCryptoCall src issued)
  apply quiet_visible inv (selected_outside_no_child src sel off)
  intro x mem
  have on : Control.selected x.before := (List.mem_cons.mp mem).elim (fun eq => eq ▸ sel) (each x)
  exact ⟨_, Control.activeContext on.1 on.2⟩

/-- Relate the decoder to the first scalar return using the very seed recorded
since this iteration's head. -/
theorem scalar_return_result (atScalar : ∀ {g t v}, Invariant installed g t v → Control.selected t →
      t.RIP = 0x401547 → SeedReady g t)
    (image : ImageCertificate .p256) (auth : Crypto.AtCall Crypto.secretOp) {pre call mid t w}
    (inv : Invariant installed (pre ++ call :: mid) t w) (pc : call.before.RIP = 0x401547)
    (issued : CryptoCall .p256 call 0x40154c) (entry : call.after.RIP.toNat = Crypto.secretOp.entry)
    (inside : ∀ x ∈ mid, ¬ (ParentUser x.before ∧ x.before.RIP.toNat = 0x40154c ∧
      reg x.before .rsp = reg call.before .rsp))
    (returned : ParentUser t ∧ t.RIP.toNat = 0x40154c ∧ reg t .rsp = reg call.before .rsp) :
    ∃ b, b.size = 32 ∧ HeadDraw (pre ++ call :: mid) b ∧
      (match Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b with
       | none => ¬ success t
       | some _ => success t ∧ wordAt t 0x447bb0 32) := by
  obtain ⟨_, src⟩ := inv_split inv rfl
  obtain ⟨b, size, head, buffer⟩ := atScalar src (CallSetup.active issued) pc
  obtain ⟨cert⟩ := Crypto.AtCall.invocation .secretKey auth src.reached src
    (by rw [pc]; decide) issued entry image
  have quiet := quiet_crypto_return inv issued cert (by rw [pc]; decide) inside
  have result := attest_scalar_of_buffer inv size buffer issued pc inside returned image auth
  refine ⟨b, size, head.extend quiet.1 quiet.2, ?_⟩
  split at result <;> simp_all

end ProvableZdr.Gate.Proof.Pid1Crypto
