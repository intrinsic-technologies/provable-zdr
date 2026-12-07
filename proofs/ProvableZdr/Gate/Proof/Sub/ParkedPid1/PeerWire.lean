import ProvableZdr.Gate.Proof.Sub.ParkedPid1.WireInterval
import ProvableZdr.Gate.Proof.Files.ModelExecCut
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser

def AwaitingReply (a : Monitor) : Prop :=
  ∃ i q, a.active = some i ∧ a.attempts[i]? = some q ∧ q.emittedReply = none

/-- The remaining observation rows at an individual peer edge. They refer to PID 1's
task and descriptor tables even when the processor belongs to a different task. -/
structure PeerWireStep (e : Edge) : Prop where
  bytes : ∀ {a bs}, bytesAt e.before a bs → bytesAt e.after a bs
  live : ∀ ch : SessionFd, ch.live installed e.before → ch.live installed e.after
  output : e.events.filterMap installed.vsock.output = []

private structure MonitorRows (a b : Monitor) : Prop where
  sent : b.sentBytes = a.sentBytes
  active : b.active = a.active
  attempts : b.attempts = a.attempts

/-- With no socket output and no parent call, a peer can change the observer's validity
flag (for example by issuing an invalid child write). The wire counters and attempts all
retain their previous values. -/
private theorem peer_observe (a : Monitor) (e : Edge) (out : e.events.filterMap installed.vsock.output = [])
    (other : ∀ c, e.call = some c → c.tid ≠ pid1) :
    MonitorRows a (observe installed a e) := by
  generalize nsm : installed.nsm.observe e = pair
  obtain ⟨requests,responses⟩ := pair
  have noResponse := Files.nsm_quiet_other other
  rw [nsm] at noResponse
  change responses = [] at noResponse
  subst responses
  cases requests <;> cases call : e.call with
  | none =>
    simp [observe,out,nsm,call,Id.run,bind,pure,forIn] <;> exact ⟨rfl,rfl,rfl⟩
  | some c =>
    have peer := other c call
    simp [observe,out,nsm,call,peer,Id.run,bind,pure,forIn] <;>
      repeat' first | split | exact ⟨rfl,rfl,rfl⟩

private structure KeptWire (h h' : List Edge) (s u : KernelState) : Prop where
  bytes : ∀ {a bs}, bytesAt s a bs → bytesAt u a bs
  live : ∀ ch : SessionFd, ch.live installed s → ch.live installed u
  stream : vsockOut installed.vsock (history h') = vsockOut installed.vsock (history h)
  inputs : SameSources (rxAt installed h) (rxAt installed h')
  session : (monAt installed h').session = (monAt installed h).session
  sent : (monAt installed h').sentBytes = (monAt installed h).sentBytes
  reply : AwaitingReply (monAt installed h) → AwaitingReply (monAt installed h')

private theorem KeptWire.snoc {pre : List Edge} {e : Edge} (step : PeerWireStep e)
    (other : ∀ c, e.call = some c → c.tid ≠ pid1) : KeptWire pre (pre ++ [e]) e.before e.after := by
  have seen := peer_observe (monAt installed pre) e step.output other
  have mon : monAt installed (pre ++ [e]) =
      {observe installed (monAt installed pre) e with pos := (monAt installed pre).pos+1} := by
    simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact ⟨fun h => step.bytes h,step.live,by simp [vsockOut,step.output],
    quiet_sources other (Files.nsm_quiet_other other),
    by rw [mon]; exact (Files.observe_other _ e other).session,
    by rw [mon]; exact seen.sent, by simp only [AwaitingReply,mon,seen.active,seen.attempts]; exact id⟩

private theorem KeptWire.trans {h h' h'' : List Edge} {s u v : KernelState}
    (x : KeptWire h h' s u) (y : KeptWire h' h'' u v) : KeptWire h h'' s v :=
  ⟨fun h => y.bytes (x.bytes h), fun ch old => y.live ch (x.live ch old),
   y.stream.trans x.stream, ⟨y.inputs.1.trans x.inputs.1, y.inputs.2.1.trans x.inputs.2.1,
   y.inputs.2.2.trans x.inputs.2.2⟩, y.session.trans x.session, y.sent.trans x.sent, y.reply ∘ x.reply⟩

private theorem keptWire_trace {s u : KernelState} {tail : List Edge}
    (path : CryptoBridge.Edges pid1 (fun _ _ _ => True) s tail u) (pre : List Edge)
    (calls : ∀ e ∈ tail, ∀ c, e.call = some c → c.tid ≠ pid1)
    (each : ∀ p e rest, tail = p ++ e :: rest → PeerWireStep e) :
    KeptWire pre (pre ++ tail) s u := by
  induction path generalizing pre with
  | nil => exact ⟨fun h => h,fun _ => id,by simp,by simp [SameSources],by simp,by simp,by simp⟩
  | @cons a d u events rest final accepted condition more ih =>
    let e : Edge := ⟨a,d,u,events⟩
    have one := KeptWire.snoc (pre := pre) (each [] e rest rfl) (calls e List.mem_cons_self)
    have later := ih (pre ++ [e]) (fun q mem => calls q (.tail e mem)) (by
      intro p q suffix eq
      simpa [List.append_assoc] using each (e :: p) q suffix (by simp [e,eq]))
    simpa [List.append_assoc] using one.trans later

/-- An edge before which PID 1 is visible reports no PID-1 call. -/
private theorem no_pid1_call {x : Edge} {ctx} (shown : Control.scrubContext x.before = some ctx) :
    ∀ c, x.call = some c → c.tid ≠ pid1 := by
  intro c call who
  cases d : x.decision with
  | reply a =>
    obtain ⟨ref, _, _, _, _⟩ := Contracts.Attempt.call_reply d call
    obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task ref
    rcases c with ⟨tid, nr, args, res⟩
    dsimp only at who ref found phase
    subst who
    simp [Control.scrubContext, found, phase] at shown
  | resume tid a =>
    obtain ⟨same, task, entry, wt, found, phase, _⟩ := Contracts.Attempt.call_resume d call
    rw [← same, who] at found
    simp [Control.scrubContext, found, phase] at shown
  | _ => simp [Edge.call, d] at call

/-- Build the multi-edge frame from peer rows. A completed syscall is observed by installing its
saved registers in the state just after completion; its external tables are those of that state. -/
theorem wireInterval_of_steps {pre tail : List Edge} {a s u : KernelState}
    (path : CryptoBridge.Edges pid1 (fun _ _ _ => True) s tail u) (tables : a.external = s.external)
    (ctx : Machine.ThreadContext.capture u = Machine.ThreadContext.capture a)
    (owner : siteAt (pre ++ tail) u = siteAt pre a)
    (peers : ∀ e ∈ tail, CryptoBridge.Other pid1 e.before e.decision)
    (visible : ∀ e ∈ tail, ∃ c, Control.scrubContext e.before = some c)
    (each : ∀ p e rest, tail = p ++ e :: rest → PeerWireStep e) :
    WireInterval pre a tail u := by
  have one := keptWire_trace path pre (fun e mem => by
    obtain ⟨c, found⟩ := visible e mem
    exact no_pid1_call found) each
  have sameBytes (addr n) : memory a pid1 addr n = memory s pid1 addr n := by simp only [memory,tables]
  have sameFd (ch : SessionFd) : ch.live installed a → ch.live installed s := by
    exact Eq.mp (congrArg (fun k => ch.live installed {s with external := k}) tables)
  refine ⟨ctx,fun {addr bs} read => one.bytes (by simpa only [bytesAt,sameBytes] using read),
    fun ch old => one.live ch (sameFd ch old),owner,one.inputs.1,one.inputs.2.1,one.inputs.2.2,
    one.stream,one.session,one.sent,one.reply,peers,?_⟩
  intro e mem _
  obtain ⟨p,rest,eq,_⟩ := List.eq_append_cons_of_mem mem
  exact (each p e rest eq).output

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
