import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorInput
import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorSite
import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorInvocation
import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatEdge

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Proof Spec Spec.Gate
open _root_.AesGcm.Spec.Program
attribute [local instance] bodyBindings

abbrev AtCaller (a : CursorInput) (r : RamState) :=
  r.RIP = a.boundary.rip ∧ r.regValue .rsp = a.boundary.rsp

/-- Origin and destination of one lifted REP. The continuation applies to the
last real RAM successor, for any process state with the outgoing live flags.
The intermediate position retains the decoded operation and remaining count. -/
structure RepeatCursor (a : CursorInput) (r : RamState) (k : KernelState) where
  op : RepeatOp
  pc : BitVec 64
  site : (pc.toNat,op) ∈ repeatSites
  start : RamState
  small : Ram
  guard : op.aggregatePre pc {start with external := small}
  watched : WatchedStore a.watch small
  bounded : ∀ wr ∈ (op.aggregate pc start).writes, ∀ b, wr.component.Covers b → a.inside b.toNat
  flags : StatusFlag → Prop
  rejoin : ∀ {t u}, t = nextStates (max (rcx.read start).toNat 1) start → SameFlags flags t u →
    AtCaller a t ∨ Nonempty (BlockCursor a.origin t u)
  iteration : Nat
  remaining : Nat
  count : iteration + (remaining+1) = (rcx.read start).toNat
  index : r = nextStates iteration start
  ip : r.RIP = pc
  loop : op.loop r (remaining+1)
  position : RepeatPosition op start iteration k
  liveFlags : SameFlags flags r k
  ready : ReadyMidRepAt 0 false k

inductive CursorLive (a : CursorInput) (r : RamState) (k : KernelState) : Prop
  | regular (machine : CursorMachine a r k) (ramReady : ReadyToStep r) (kernelReady : ReadyToStepAt 0 false k)
      (cursor : BlockCursor a.origin r k)
  | repeating (machine : CursorMachine a r k) (cursor : RepeatCursor a r k)

theorem CursorLive.observation {a r k} (h : CursorLive a r k) : CursorObservation .aesGcm a.watch r k := by
  have observe (m : CursorMachine a r k) {bytes} (site : aesText.Site r.RIP.toNat bytes) :
      CursorObservation .aesGcm a.watch r k :=
    ⟨⟨_,site,loaded_site m.loaded site⟩,m.cpu,m.context.solo.current,m.context.user,
      fun hit => fetch_site m.cpu m.loaded hit (a.watches hit) m.context.executable⟩
  cases h with
  | regular m _ _ c => obtain ⟨_,hit⟩ := c.site; exact observe m hit
  | repeating m c => exact observe m (c.ip ▸ repeat_sites c.site)

theorem RepeatCursor.peer {a r k u} (c : RepeatCursor a r k) (same : SameProcessView k u) :
    Nonempty (RepeatCursor a r u) := by
  have registers : u.GPR = k.GPR := congrArg (·.GPR) same.cpu
  have flags : u.RFLAGS = k.RFLAGS := congrArg (·.RFLAGS) same.cpu
  have pos : RepeatPosition c.op c.start c.iteration u := by
    obtain ⟨dst,src,cnt⟩ := c.position
    exact ⟨by simpa only [Operand.read,registers] using dst,
      fun used => by simpa only [Operand.read,registers] using src used,
      by simpa only [Operand.read,registers] using cnt⟩
  have ready : ReadyMidRepAt 0 false u := by
    rw [same.cpu]
    exact EngineProjection.ready_replaceKernel (clearRep k) _ _ _ c.ready
  have kept : SameFlags c.flags r u := fun f live => by simpa only [flags] using c.liveFlags f live
  exact ⟨{c with position := pos, ready := ready, liveFlags := kept}⟩

theorem CursorLive.peer {a r k d u es} (h : CursorLive a r k)
    (other : ∀ i, d = .run i → k.external.current ≠ some pid1)
    (step : Engine.step Machine.Profile.platform k d = .next u es) : CursorLive a r u := by
  have view (m : CursorMachine a r k) : SameProcessView k u := by
    obtain same | impossible := m.context.solo.interleaving (fun _ _ => False) other step
    exact same
    exact impossible.elim
  cases h with
  | regular m ready kernel c =>
    have same := view m
    obtain ⟨next⟩ := c.peer same
    exact .regular (m.peer same) ready (same.cpu ▸ EngineProjection.ready_replaceKernel _ _ _ _ kernel) next
  | repeating m c =>
    have same := view m
    obtain ⟨next⟩ := c.peer same
    exact .repeating (m.peer same) next

end ProvableZdr.Gate.CryptoBridge.AesGcm
