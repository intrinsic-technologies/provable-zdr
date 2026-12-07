import ProvableZdr.Gate.Proof.Pid1Prov.PointerTransfer
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubCore
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Census.Rows.F4011a0P07

/-! The five decoder calls in the phase initialize the cursor and result pointers with LEAs.
The cursor stays in RSI down to the cursor stores in both Dec::head and Dec::take. -/
namespace ProvableZdr.Gate.Proof.Pid1Prov.Decoder
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax CallSetup Census Census.Prov Sub.Kept

set_option maxRecDepth 65536

def regRow (reg : Reg) (starts : List Nat) (live : List Span) : Row where
  anchors := starts.map (fun pc => Span.at pc)
  live := live
  regs := [reg]

/-- Recover a register from the most recent setting instruction on a closed row. -/
theorem regAt {reg starts spans value}
    (closed : (regRow reg starts spans).closed = true)
    (setAt : ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      s.RIP.toNat ∈ starts → Engine.step P s (.run i) = .next u es → u.regValue reg = value)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (live : covers spans s.RIP.toNat [] = true) : s.regValue reg = value := by
  let row := regRow reg starts spans
  have holds := SlotLoops.holds_of_src (r := row) closed rfl rfl inv src
  obtain ⟨p, member, lo, hi, chain⟩ := covers_sound live (List.nil_prefix : [] <+: callSites h)
  obtain ⟨pre,e,v,tail,j,cut,old,decision,sel,anchor,regs,_⟩ :=
    holds _ (here_capture on) ⟨p, member, lo, hi, chain⟩
  rw [show s.regValue reg = (ThreadContext.capture s).get reg from rfl,
    regs reg (List.mem_singleton_self _)]
  rcases anchor with ⟨_, p, listed, atPC⟩ | ⟨p, listed, _⟩
  · obtain ⟨pc, hm, rfl⟩ := List.mem_map.mp listed
    have low : pc ≤ e.before.RIP.toNat := atPC.1
    have high : e.before.RIP.toNat ≤ pc := atPC.2.1
    exact setAt old (src_prefix src cut) sel (Nat.le_antisymm high low ▸ hm)
      (PhaseSrc.anchor_step inv cut decision)
  · cases listed

private def cursorStarts : List Nat := [0x402f4a, 0x402f7c, 0x402fcb, 0x402ffd, 0x403045]

def cursorLive : List Span := [
    Span.at 0x402f52, Span.at 0x402f84, Span.at 0x402fd3,
    Span.at 0x403005, Span.at 0x40304d, ⟨0x405e70, 0x405eb6, []⟩,
    ⟨0x405ee0, 0x405f04, []⟩, ⟨0x405f27, 0x405f35, []⟩, ⟨0x405f61, 0x405f6f, []⟩,
    ⟨0x405f9a, 0x405fa8, []⟩, ⟨0x406010, 0x406021, []⟩, ⟨0x40602f, 0x40603c, []⟩,
    ⟨0x406060, 0x406073, []⟩, ⟨0x4062b0, 0x4062bd, []⟩, ⟨0x406310, 0x406320, []⟩]

private theorem cursorClosed : (regRow .rsi cursorStarts cursorLive).closed = true := by
  decide +kernel

private theorem cursorSet {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (source : s.RIP.toNat ∈ cursorStarts)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .rsi = 0x447a50 := by
  simp only [cursorStarts, List.mem_cons, List.mem_nil_iff, or_false] at source
  rcases source with ip | ip | ip | ip | ip
  · have pc := SlotLoops.ripOf ip (by decide)
    have set := (F4011a0P07.row402f4a.step inv.endpoint.refined.machine on pc step).1.writes
    change u.regValue .rsi = s.regValue .rsp + 0x80 at set
    rw [phaseRsp_eq inv.endpoint.refined.machine on pc (by decide)] at set
    exact set.trans (by decide)
  · have pc := SlotLoops.ripOf ip (by decide)
    have set := (F4011a0P07.row402f7c.step inv.endpoint.refined.machine on pc step).1.writes
    change u.regValue .rsi = s.regValue .rsp + 0x80 at set
    rw [phaseRsp_eq inv.endpoint.refined.machine on pc (by decide)] at set
    exact set.trans (by decide)
  · have pc := SlotLoops.ripOf ip (by decide)
    have set := (F4011a0P07.row402fcb.step inv.endpoint.refined.machine on pc step).1.writes
    change u.regValue .rsi = s.regValue .rsp + 0x80 at set
    rw [phaseRsp_eq inv.endpoint.refined.machine on pc (by decide)] at set
    exact set.trans (by decide)
  · have pc := SlotLoops.ripOf ip (by decide)
    have set := (F4011a0P07.row402ffd.step inv.endpoint.refined.machine on pc step).1.writes
    change u.regValue .rsi = s.regValue .rsp + 0x80 at set
    rw [phaseRsp_eq inv.endpoint.refined.machine on pc (by decide)] at set
    exact set.trans (by decide)
  · have pc := SlotLoops.ripOf ip (by decide)
    have set := (F4011a0P07.row403045.step inv.endpoint.refined.machine on pc step).1.writes
    change u.regValue .rsi = s.regValue .rsp + 0x80 at set
    rw [phaseRsp_eq inv.endpoint.refined.machine on pc (by decide)] at set
    exact set.trans (by decide)

theorem cursorAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (live : covers cursorLive s.RIP.toNat [] = true) :
    s.regValue .rsi = 0x447a50 :=
  regAt cursorClosed (fun old _ => cursorSet old) inv src on live

private def resultStarts : List Nat := [0x402f42, 0x402f74, 0x402fc3, 0x402ff5, 0x40303d]

def resultLive : List Span := [
    ⟨0x402f4a, 0x402f52, []⟩, ⟨0x402f7c, 0x402f84, []⟩, ⟨0x402fcb, 0x402fd3, []⟩,
    ⟨0x402ffd, 0x403005, []⟩, ⟨0x403045, 0x40304d, []⟩, ⟨0x406060, 0x40606b, []⟩,
    ⟨0x4062b0, 0x4062b5, []⟩, ⟨0x406310, 0x40631a, []⟩]

private theorem resultClosed : (regRow .rdi resultStarts resultLive).closed = true := by
  decide +kernel

private theorem resultSet {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (source : s.RIP.toNat ∈ resultStarts)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue .rdi = 0x447b10 := by
  simp only [resultStarts, List.mem_cons, List.mem_nil_iff, or_false] at source
  rcases source with ip | ip | ip | ip | ip
  · have pc := SlotLoops.ripOf ip (by decide)
    have set := (F4011a0P07.row402f42.step inv.endpoint.refined.machine on pc step).1.writes
    change u.regValue .rdi = s.regValue .rsp + 0x140 at set
    rw [phaseRsp_eq inv.endpoint.refined.machine on pc (by decide)] at set
    exact set.trans (by decide)
  · have pc := SlotLoops.ripOf ip (by decide)
    have set := (F4011a0P07.row402f74.step inv.endpoint.refined.machine on pc step).1.writes
    change u.regValue .rdi = s.regValue .rsp + 0x140 at set
    rw [phaseRsp_eq inv.endpoint.refined.machine on pc (by decide)] at set
    exact set.trans (by decide)
  · have pc := SlotLoops.ripOf ip (by decide)
    have set := (F4011a0P07.row402fc3.step inv.endpoint.refined.machine on pc step).1.writes
    change u.regValue .rdi = s.regValue .rsp + 0x140 at set
    rw [phaseRsp_eq inv.endpoint.refined.machine on pc (by decide)] at set
    exact set.trans (by decide)
  · have pc := SlotLoops.ripOf ip (by decide)
    have set := (F4011a0P07.row402ff5.step inv.endpoint.refined.machine on pc step).1.writes
    change u.regValue .rdi = s.regValue .rsp + 0x140 at set
    rw [phaseRsp_eq inv.endpoint.refined.machine on pc (by decide)] at set
    exact set.trans (by decide)
  · have pc := SlotLoops.ripOf ip (by decide)
    have set := (F4011a0P07.row40303d.step inv.endpoint.refined.machine on pc step).1.writes
    change u.regValue .rdi = s.regValue .rsp + 0x140 at set
    rw [phaseRsp_eq inv.endpoint.refined.machine on pc (by decide)] at set
    exact set.trans (by decide)

theorem resultAt {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (live : covers resultLive s.RIP.toNat [] = true) :
    s.regValue .rdi = 0x447b10 :=
  regAt resultClosed (fun old _ => resultSet old) inv src on live

private theorem cursorChecks : ∀ p ∈ cursorPairs,
    covers cursorLive p.1 [] = true ∧ regsOK (regRow .rsi [] []) p.1 = true ∧
    literalDispPointer p.2 .rsi 0x447a50 FixedObject.phaseLocals.objectBound Control.phaseSP = true := by
  decide +kernel

theorem cursorPointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (selected : cursorPairs.contains (s.RIP.toNat, u.RIP.toNat) = true) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  obtain ⟨live, keeps, target⟩ := cursorChecks _ (List.contains_iff_mem.mp selected)
  have still := own_regs keeps inv on rfl step .rsi (List.mem_singleton_self _)
  exact literalDispLanding target reached (still.trans (cursorAt inv src on live))
    ⟨_, rfl, rfl⟩ (by decide)

end ProvableZdr.Gate.Proof.Pid1Prov.Decoder
