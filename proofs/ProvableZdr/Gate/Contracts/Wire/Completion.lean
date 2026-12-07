import ProvableZdr.Gate.Contracts.Wire.Syscall
import ProvableZdr.Gate.Contracts.Wire.Terminal
import ProvableZdr.Gate.Proof.Network

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- A socket write completion which itself emits no bytes, including a failed
resumption after earlier packets. The monitor starts cleanup on the actual
return count and never requests another frame over any reference input suffix. -/
theorem observed_short_write {h e c w pre issued old ch f next b j ret}
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    (call : e.call = some c) (parent : c.tid = pid1) (write : c.nr = 1)
    (result : c.result = some ret) (short : ret < Int.ofNat f.encode.size)
    (quiet : e.events = []) (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (inputs : List Input) :
    let a := monAt installed h
    let s := (observe installed a e).session
    s = step a.session (.sent false) ∧ TerminalPhase (inputs.foldl step s).phase ∧
      (inputs.foldl step s).frames = a.session.frames := by
  obtain ⟨before,decision,after,events⟩ := e
  change events = [] at quiet
  subst events
  let e := Edge.mk before decision after []
  intro a s
  have phase : a.session.phase = .sending f next := p.phase
  have unequal : (ret == Int.ofNat f.encode.size) = false := beq_eq_false_iff_ne.mpr (Int.ne_of_lt short)
  obtain ⟨_,_,file,atFd,id,peer⟩ := p.fd
  have target : file.target = .socket ch.socket := by
    cases ht : file.target <;> simp [installed, vsockAPI, ht] at id <;> simp_all
  have ns := nsm_silent (e := e) log
  dsimp only [e] at ns
  have observed : s = step a.session (.sent false) := by
    dsimp only [s]
    unfold observe
    simp only [call, Option.bind_some, atFd, peer, ns, List.filterMap_nil,
      List.forIn'_nil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      parent, write, result, target, phase, unequal, Id.run, bind, pure, forIn]
    simp
    conv =>
      lhs
      arg 1
      whnf
    have trunc := (short_write a.session phase).1
    simp only [phase, trunc]
    split
    · change (match a.active with | some idx => _ | none => _ : Monitor).session = _
      split <;> rfl
    · rfl

  exact ⟨observed, observed ▸ after_short_write a.session phase inputs⟩

end ProvableZdr.Gate.Contracts.Wire
