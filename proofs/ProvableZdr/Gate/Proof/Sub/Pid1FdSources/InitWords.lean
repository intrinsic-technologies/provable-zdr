import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ResetStores
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Boot
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc

/-! # The seven descriptor words when PID 1 activates the session -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open CallSetup Census Sub.Kept

set_option maxRecDepth 100000
set_option maxHeartbeats 900000

/-- Bytes of the model descriptor and the six pipe ends. -/
def sessionFdByte (a : Nat) : Prop :=
  (0x451080 ≤ a ∧ a < 0x451098) ∨ (0x5510dc ≤ a ∧ a < 0x5510e0)

private def initRow (pc next base len : Nat) : Row where
  anchors := [Span.at pc]
  live := [⟨next,0x400b56,[]⟩]
  bytes := [(base,base+len)]

private theorem init_byte (pc next base len : Nat) (store : GateEffectSite) (atPc : store.pc.toNat = pc)
    (closed : (initRow pc next base len).closed = true)
    (quiet : PhaseSrc.noSys ⟨next,0x400b56,[]⟩ = true ∧ PhaseSrc.noCrypto ⟨next,0x400b56,[]⟩ = true)
    (le : next ≤ 0x400b56) (reset : (store.pc,WriteCensus.WriteKind.const (BitVec.ofNat 64 base) len) ∈ descriptorClears)
    {a : Nat} (low : base ≤ a) (high : a < base+len) (lo : 0x408000 ≤ a) (hi : a < 0x554728)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (rip : s.RIP.toNat = 0x400b56) : Control.gateByte s a = some 255 := by
  let r := initRow pc next base len
  have calls : ∀ p ∈ r.live, CallMisses r p := by
    intro p mem
    obtain rfl := List.mem_singleton.mp mem
    exact PhaseSrc.calls_quiet quiet.1 quiet.2
  have run := Row.holds_of_parts r closed (by simp [r,initRow]) calls (by simp [r,initRow])
    inv (parts_of_src src) (fun cut => parts_of_src (src_at src cut))
  have live : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_,List.mem_singleton_self _,by change next ≤ s.RIP.toNat; omega,Nat.le_of_eq rip,List.nil_prefix⟩
  obtain ⟨g,e,_,tail,i,cut,prior,d,sel,anch,_,bytes,_⟩ := run _ (here_capture on) live
  have which : e.before.RIP = store.pc := by
    rcases anch with ⟨_,p,mem,low,high,_⟩ | ⟨p,never,_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact BitVec.eq_of_toNat_eq ((Nat.le_antisymm high low).trans atPc.symm)
    · cases never
  have st := d ▸ step_at inv cut
  obtain ⟨_,after⟩ := PhaseSrc.after_inv inv cut
  have fill := (descriptor_clear prior sel (which ▸ reset) st after.endpoint.refined.machine
    (PhaseSrc.selected_after store prior sel st which) a lo hi).1
  rw [bytes _ ⟨_,List.mem_singleton_self _,low,high⟩]
  apply fill
  refine ⟨a-base,by omega,?_⟩
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

private def file := initRow 0x400b20 0x400b2a 0x5510dc 4
private def input := initRow 0x400b2a 0x400b35 0x451080 8
private def output := initRow 0x400b35 0x400b40 0x451088 8
private def status := initRow 0x400b40 0x400b4b 0x451090 8
private theorem file_closed : file.closed = true := by kept_closed file
private theorem input_closed : input.closed = true := by kept_closed input
private theorem output_closed : output.closed = true := by kept_closed output
private theorem status_closed : status.closed = true := by kept_closed status

/-- Immediately before ACTIVE is set, every byte of every fd word is 0xff.
This includes the two ends of each of the three pipe buffers. -/
theorem init_fd_bytes {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x400b56) (a : Nat) (addr : sessionFdByte a) :
    Control.gateByte s a = some 255 := by
  rcases addr with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · by_cases first : a < 0x451088
    · exact init_byte _ _ _ _ F400980P0.row400b2a rfl input_closed (by decide +kernel)
        (by decide) (by decide +kernel) lo first (by omega) (by omega) inv src on pc
    by_cases second : a < 0x451090
    · exact init_byte _ _ _ _ F400980P0.row400b35 rfl output_closed (by decide +kernel)
        (by decide) (by decide +kernel) (by omega) second (by omega) (by omega) inv src on pc
    · exact init_byte _ _ _ _ F400980P0.row400b40 rfl status_closed (by decide +kernel)
        (by decide) (by decide +kernel) (by omega) hi (by omega) (by omega) inv src on pc
  · exact init_byte _ _ _ _ F400980P0.row400b20 rfl file_closed (by decide +kernel)
      (by decide) (by decide +kernel) lo hi (by omega) (by omega) inv src on pc

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
