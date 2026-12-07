import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Frame
import ProvableZdr.Gate.Census.Rows.F400000
import ProvableZdr.Gate.Census.Rows.F400980P0

/-! # Boot ledger walk: shared helpers

Context projections, the call-chain change of a step, the transport of the history facts across a
selected PID-1 instruction (`Moves`), the plain levels of `mainRow`, and the two exits of the
boot prefix (`gate_stop` and the first framed read enter a site). -/

set_option linter.deprecated false

namespace ProvableZdr.Gate.Proof.Boot.W1
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup Census

theorem capture_get (s : KernelState) (r : X86.Syntax.Reg) :
    (ThreadContext.capture s).get r = s.regValue r := by cases r <;> rfl

theorem capture_rip (s : KernelState) : (ThreadContext.capture s).RIP = s.RIP := rfl

theorem selected_of_runRow {s u : KernelState} (row : Pid1Phase.RunRow s u)
    (active : Control.selected s) : Control.selected u :=
  ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩

/-! ## Call chains -/

theorem callers_keep {h : List Edge} {e : Edge} (k : stackChange e = .keep) :
    callers (h ++ [e]) = callers h := by
  simp [callers, callStack_snoc, k, adjustStack]

theorem callers_push {h : List Edge} {e : Edge} {n : Nat} (k : stackChange e = .push ⟨e, n⟩) :
    callers (h ++ [e]) = e.before.RIP.toNat :: callers h := by
  simp [callers, callStack_snoc, k, adjustStack]

theorem callers_pop {h : List Edge} {e : Edge} (k : stackChange e = .pop) :
    callers (h ++ [e]) = (callers h).tail := by
  simp [callers, callStack_snoc, k, adjustStack, List.map_tail]

/-! ## History facts across a selected PID-1 instruction -/

structure Moves (h : List Edge) (s : KernelState) (e : Edge) : Prop where
  stage : ∀ st : Stage, st.Holds h → st.Holds (h ++ [e])
  desc : ∀ fd, descriptorFile? e.after pid1 fd = descriptorFile? s pid1 fd
  socks : ∀ t, e.after.external.socketForTarget? t = s.external.socketForTarget? t

theorem moves {h s w i u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    Moves h s ⟨s, .run i, u, es⟩ :=
  let ⟨a, b, _⟩ := run_frame inv mi active step
  ⟨a, b, run_sockets inv mi active step⟩

variable {h : List Edge} {s : KernelState} {e : Edge}

theorem Moves.marker (mv : Moves h s e) (m : MarkerOnly s) : MarkerOnly e.after :=
  fun n f hf => m n f (by rw [← mv.desc]; exact hf)

theorem Moves.sockFd {fd id : Nat} (mv : Moves h s e) (x : SockFd s fd id) : SockFd e.after fd id := by
  unfold SockFd; rw [mv.desc]; exact x

theorem Moves.peerFd {fd : Nat} (mv : Moves h s e) (x : PeerFd s fd) : PeerFd e.after fd :=
  PeerFd.transport (mv.desc fd) mv.socks x

theorem Moves.heartbeat {st : Nat → Stage} {fd : Nat} (mv : Moves h s e) (x : HeartbeatAt st h s fd) :
    HeartbeatAt st (h ++ [e]) e.after fd :=
  let ⟨id, a, b, c⟩ := x
  ⟨id, mv.stage _ a, mv.sockFd b, (st id).heartbeatPeer_transport mv.peerFd
    (LivePeerFd.transport (mv.desc fd) mv.socks) c⟩

theorem Moves.sessionAt {fd : Nat} (mv : Moves h s e) (x : SessionAt h s fd) :
    SessionAt (h ++ [e]) e.after fd :=
  x.transport (fun id => mv.stage (.sessionConnected id)) (fun _ => mv.sockFd)
    (LivePeerFd.transport (mv.desc fd) mv.socks)

/-! ## Plain levels of `mainRow` -/

/-- The facts `mainRow` asks at a PC with no register condition: `0` nothing, `1` the fresh
stage, `2` the fresh stage and `MarkerOnly`. `none` at the PCs with register or branch facts. -/
def mainLevel (pc : Nat) : Option Nat :=
  if 0x4009a6 ≤ pc ∧ pc ≤ 0x4009b4 then some 0
  else if 0x400980 ≤ pc ∧ pc < 0x400a88 then some 2
  else if 0x400a88 ≤ pc ∧ pc < 0x400aa7 then some 1
  else none

def Level : Nat → List Edge → KernelState → Prop
  | 0, _, _ => True
  | 1, h, _ => Stage.fresh.Holds h
  | _, h, s => Stage.fresh.Holds h ∧ MarkerOnly s

theorem level_of_mainRow {ctx : ThreadContext} {l : Nat} (lv : mainLevel ctx.RIP.toNat = some l)
    (row : mainRow h s ctx) : Level l h s := by
  simp only [mainLevel] at lv
  simp only [mainRow] at row
  generalize ctx.RIP.toNat = pc at lv row
  by_cases a : 0x4009a6 ≤ pc ∧ pc ≤ 0x4009b4
  · rw [if_pos a] at lv; cases lv; trivial
  rw [if_neg a] at lv
  by_cases b : 0x400980 ≤ pc ∧ pc < 0x400a88
  · rw [if_pos b] at lv; cases lv
    rw [if_neg (by omega), if_neg a, if_pos (by omega)] at row; exact row
  rw [if_neg b] at lv
  by_cases c : 0x400a88 ≤ pc ∧ pc < 0x400aa7
  · rw [if_pos c] at lv; cases lv
    rw [if_neg (by omega), if_neg a, if_neg (by omega), if_pos (by omega)] at row; exact row.1
  rw [if_neg c] at lv
  cases lv

theorem mainRow_of_level {ctx : ThreadContext} {l : Nat} (lv : mainLevel ctx.RIP.toNat = some l)
    (x : Level l h s) : mainRow h s ctx := by
  simp only [mainLevel] at lv
  simp only [mainRow]
  generalize ctx.RIP.toNat = pc at lv ⊢
  by_cases a : 0x4009a6 ≤ pc ∧ pc ≤ 0x4009b4
  · rw [if_neg (by omega), if_pos a]; trivial
  rw [if_neg a] at lv
  by_cases b : 0x400980 ≤ pc ∧ pc < 0x400a88
  · rw [if_pos b] at lv; cases lv
    rw [if_neg (by omega), if_neg a, if_pos (by omega)]; exact x
  rw [if_neg b] at lv
  by_cases c : 0x400a88 ≤ pc ∧ pc < 0x400aa7
  · rw [if_pos c] at lv; cases lv
    rw [if_neg (by omega), if_neg a, if_neg (by omega), if_pos (by omega)]
    exact ⟨x, fun e => absurd e (by omega)⟩
  rw [if_neg c] at lv
  cases lv

theorem Level.mono {l l' : Nat} (le : l' ≤ l) (x : Level l h s) : Level l' h s := by
  match l', l, le, x with
  | 0, _, _, _ => trivial
  | 1, 1, _, x => exact x
  | 1, _ + 2, _, x => exact x.1
  | _ + 2, _ + 2, _, x => exact x

theorem Level.move {l : Nat} (mv : Moves h s e) (x : Level l h s) : Level l (h ++ [e]) e.after := by
  match l, x with
  | 0, _ => trivial
  | 1, x => exact mv.stage _ x
  | _ + 2, x => exact ⟨mv.stage _ x.1, mv.marker x.2⟩

/-! ## Leaving the boot prefix -/

theorem exit_false {u : KernelState} (sel : Control.selected u) (enterU : enterSite u = none)
    (pc : u.RIP.toNat = 0x400083 ∨ u.RIP.toNat = 0x400b5d) : False := by
  unfold enterSite at enterU
  have c : (u.external.current != some pid1 ||
      !(u.external.task? pid1).any (fun t => t.phase.isUser)) = false := by
    simp [sel.1, sel.2]
  rw [c] at enterU
  rcases pc with pc | pc <;> simp [pc] at enterU

end ProvableZdr.Gate.Proof.Boot.W1
