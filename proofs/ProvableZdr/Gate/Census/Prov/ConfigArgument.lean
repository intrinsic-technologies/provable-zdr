import ProvableZdr.Gate.Census.Prov.ConfigArgumentRows
import ProvableZdr.Gate.Census.Prov.WrapperCaller

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup ConfigArgument X86 X86Proofs X86.UserProcess

set_option maxRecDepth 8192 in
private theorem text (pc : Nat) (mem : pc ∈ tracked) :
    0x400000 < pc ∧ pc < 0x407000 ∧ savedContinuation pc = false ∧ pc ∉ ReleasePC.repeatString ∧
    pc ∉ indirectTargets ∧ (∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ pc) ∧
    (∀ p ∈ (previousStart pc).toList, p ∈ sources) ∧ (∀ p ∈ gateDirectSources pc, p ∈ sources) := by
  revert pc
  decide +kernel

private theorem recordedSource {h} {e : Edge} {dest : BitVec 64} {pc}
    (atStep : GateTransferAt h e) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (record : parentInstruction e = some pc) (atDest : parentAt e.after dest) (member : dest.toNat ∈ tracked) :
    e.before.RIP.toNat ∈ sources := by
  obtain ⟨lo,hi,saved,single,indirect,crypto,fall,direct⟩ := text _ member
  by_cases live : Control.LiveCrypto h e.before
  · rcases live_gate_arrival live step atDest (Nat.le_of_lt lo) hi with idle | ⟨_,_,_,_,_,call⟩
    · rw [idle.1] at record; contradiction
    · exact (crypto _ call.call rfl).elim
  obtain ⟨i,run,_,ip⟩ := parentInstruction_source record
  have transfer := atStep live (fun _ _ eq => by rw [run] at eq; cases eq)
    (fun _ _ eq => by rw [run] at eq; cases eq) lo hi atDest
  cases transfer with
  | idle none _ => rw [none] at record; contradiction
  | next p logged _ prev _ =>
    have loc := ip.trans (Option.some.inj (record.symm.trans logged))
    exact loc ▸ fall _ (by simp [prev])
  | direct low high encoded => exact direct _ (relative_source_listed low high (Nat.le_of_lt lo) hi encoded)
  | repeated site => exact (single site).elim
  | indirect site => exact (indirect site).elim
  | continuation word => exact Bool.noConfusion (word.symm.trans saved)

set_option maxRecDepth 8192 in
private theorem visibleArgument {h s w ctx} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (vis : Control.scrubContext s = some ctx)
    (member : ctx.RIP.toNat ∈ tracked) : ctx.get .rsi = 0x44e008 := by
  have reach := inv.reached
  induction reach generalizing ctx w with
  | boot _ loaded =>
    have initial := Control.bootContext (boot_machine (img := Img.image) rfl loaded).entry (boot_pid1_process loaded).2 ctx vis
    rw [initial] at member
    exact ((by decide +kernel : (0x400000 : Nat) ∉ tracked) member).elim
  | @snoc pre t d u es _ step ih =>
    let e : Edge := ⟨t,d,u,es⟩
    obtain ⟨v,src⟩ := inv.prefix pre.length e (by simp [e])
    have before : Invariant installed pre t v := by simpa [e] using src
    have prior : PriorTransfers pre := fun {front a tail} split =>
      past (pre := front) (post := tail ++ [e]) (by simp [split,e])
    have archive : ∀ a ∈ pre, MachineInv a.before := fun a m => machines a (List.mem_append_left _ m)
    have atDest : parentAt u ctx.RIP := ⟨ctx,vis,rfl⟩
    cases seen : parentInstruction e with
    | none =>
      obtain ⟨old,held,ip⟩ := (privconst% ProvableZdr.Gate.Proof.MeasuredWrapperEntry ProvableZdr.Gate.Proof.wrapper_idle)
        before (machines e (by simp [e])) step seen (text _ member).2.2.1 atDest
      have same := idle_keeps_scrub Receive.pid1VisibleKept_closed before (machines e (by simp [e])) step seen held
      obtain rfl := Option.some.inj (same.symm.trans vis)
      exact ih before prior archive held member
    | some pred =>
      obtain ⟨i,choice,sel,_⟩ := parentInstruction_source seen
      change d = .run i at choice
      subst d
      change Control.selected t at sel
      have allowed := recordedSource (past (pre := pre) (e := e) (post := []) rfl) step seen atDest member
      have after : Control.selected u := by
        obtain row | ⟨_,_,_,_,issue⟩ := pid1_run_row_or_syscall before sel step
        · exact ⟨row.current.trans sel.1,by rw [row.task]; exact sel.2⟩
        · exact ((by decide +kernel : ∀ pc ∈ sources, pc ∉ syscallPCs.map BitVec.toNat) _ allowed
            (List.mem_map_of_mem issue.site)).elim
      obtain rfl := Option.some.inj ((Control.activeContext after.1 after.2).symm.trans vis)
      change u.regValue .rsi = _
      change u.RIP.toNat ∈ tracked at member
      change t.RIP.toNat ∈ (loads ++ tracked) ++ skips at allowed
      rcases List.mem_append.mp allowed with normal | skip
      · rcases List.mem_append.mp normal with load | keep
        · exact load_step before sel load step
        · exact (kept_step before sel keep step).trans (ih before prior archive (Control.activeContext sel.1 sel.2) keep)
      · exact (skip_step before sel skip step member).elim

/-- Every request-preparation store writes the literal CONFIG pointer supplied
by the selected caller, across all six gate_main paths and both shared prologues. -/
theorem configPointer_after_requestStore {h s w i u es} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s)
    (pc : s.RIP = 0x402bdf) (step : Engine.step P s (.run i) = .next u es) : configPointer u = 0x44e008 := by
  apply (configPointer_at_store inv on pc step).trans
  exact visibleArgument inv past machines (Control.activeContext on.1 on.2)
    (by change s.RIP.toNat ∈ tracked; rw [pc]; decide +kernel)

end ProvableZdr.Gate.Proof.Census.Prov
