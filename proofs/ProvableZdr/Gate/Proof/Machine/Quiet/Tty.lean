import ProvableZdr.Gate.Proof.Machine.Quiet.Frame
import ProvableZdr.Gate.Proof.ReplyCatalogCases

/-! # No edge writes to a tty

The gate half of `effect_edge_tty`: a permitted call is never a `write` or `writev` to a tty
(`permittedCall`'s last clause, `noTtyWrite_of_permitted`). The model half is `TtyOutputFrame`:
an accepted step changes a tty's output only through such a call. In lean-x86 the only writer of
`Tty.output` is `Tty.writeOutput`, called only from the tty targets of `Syscalls.Files.Write`
(catalog number 1) and `Syscalls.Files.Writev` (20); `Tty.readInput` and `Tty.setTermios` keep the
output, and `KernelData.modifyTty` is the only writer of `KernelData.ttys` after the loader. The
statement quantifies over every state, so it is a fact about `Engine.step` alone, for a walker
over its closure. It covers the calls of the reply census (`gateReplyNumbers`, the 30 numbers
`permittedCall` admits): LinuxUser's other handlers are never run by a permitted edge, so the
proof states nothing about them. -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The edge's call, if it has one, is no `write` or `writev` to a tty. -/
def NoTtyWrite (e : Edge) : Prop :=
  ∀ c, e.call = some c → (c.nr = 1 ∨ c.nr = 20) →
    ∀ f, e.callFile c = some f → ∀ tty, f.target ≠ .tty tty

/-- The edge's call, if it has one, is in the reply census. -/
def CensusCall (e : Edge) : Prop :=
  ∀ c, e.call = some c → c.nr ∈ gateReplyNumbers

/-- Model fact: an accepted step whose call is in the reply census and is no `write` or `writev`
to a tty keeps every tty's output. -/
def TtyOutputFrame : Prop :=
  ∀ s d u es, Engine.step P s d = .next u es → NoTtyWrite ⟨s,d,u,es⟩ → CensusCall ⟨s,d,u,es⟩ →
    TtyKept s.external u.external

theorem noTtyWrite_of_permitted {e : Edge}
    (permitted : ∀ c, e.call = some c → permittedCall installed e c) : NoTtyWrite e := by
  intro c call nr f file tty
  exact ((permitted c call).2.2.2.2.2.2.2 nr f file).1 tty

/-- Each of the three call-policy branches lies in the reply census. -/
theorem censusCall_of_permitted {e : Edge}
    (permitted : ∀ c, e.call = some c → permittedCall installed e c) : CensusCall e := by
  intro c call
  have member := (permitted c call).1
  split at member
  · exact (by decide : ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat) ⊆ gateReplyNumbers) member
  · split at member
    · exact (by decide : Llama2c.allowedNumbers ⊆ gateReplyNumbers) member
    · exact (by decide : ([1,33,34,59,117,119,231,302] : List Nat) ⊆ gateReplyNumbers) member

/-- `effect_edge_tty` from the model fact and the edge's permitted calls. -/
theorem tty_of_permitted (frame : TtyOutputFrame) {s d u es}
    (step : Engine.step P s d = .next u es)
    (permitted : ∀ c, (Edge.mk s d u es).call = some c → permittedCall installed ⟨s,d,u,es⟩ c) :
    ∀ t, ttyWritten s u t = [] :=
  ttyWritten_nil (frame s d u es step (noTtyWrite_of_permitted permitted)
    (censusCall_of_permitted permitted))

end ProvableZdr.Gate.Proof.Quiet
