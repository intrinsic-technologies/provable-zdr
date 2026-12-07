import ProvableZdr.Gate.Proof.Machine.Quiet.RestGateWire
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkCalm

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude

theorem attested_of_run {h s w i u es} (inv : Invariant installed h s w) (hist : h ≠ [])
    (quiet : NoEmission h s (.run i) u es)
    (owner : siteAt (h ++ [⟨s,.run i,u,es⟩]) u ∈ Successor.keySites → siteAt h s ∈ Successor.keySites)
    (scalar : memory u pid1 0x451040 32 = memory s pid1 0x451040 32) {key}
    (site : siteAt (h ++ [⟨s,.run i,u,es⟩]) u ∈ Successor.keySites)
    (phase : (monAt installed (h ++ [⟨s,.run i,u,es⟩])).session.phase = .load key ∨
      ∃ f, (monAt installed (h ++ [⟨s,.run i,u,es⟩])).session.phase = .sending f (.load key)) :
    AttestedKey installed (h ++ [⟨s,.run i,u,es⟩]) u key := by
  rw [quiet.2.2.2.2] at phase
  have old := (inv.endpoint.refined.wire hist).attested key (owner site) phase
  obtain ⟨pre, e, post, raw, doc, split, observed, accepted, keyAt⟩ := old.atResponse
  refine ⟨⟨pre, e, post ++ [⟨s,.run i,u,es⟩], raw, doc, by simp [split],
    observed, accepted, keyAt⟩, quiet.2.2.1 ▸ old.derived, old.scalarSize, ?_⟩
  simpa only [bytesAt, old.scalarSize, scalar] using old.scalar

/-- The header setup ends in a NOP. Its source already has the connected
descriptor, the empty cursor and all three loop registers. -/
theorem header_entry {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (pc : s.RIP = 0x400b6f)
    (step : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  obtain ⟨eff, ext⟩ := Pid1Entries.plain Census.F400980P0.row400b6f
    inv.endpoint.refined.machine sel pc step (fun _ => rfl)
  have rip : u.RIP = 0x400b70 := eff.rip
  have regs (r : X86.Syntax.Reg) : u.regValue r = s.regValue r := by
    have same := eff.agrees.agree (.reg (Sub.SealSite.regIx r)) (of_decide_eq_true rfl) rfl
    cases r <;> exact same
  have on : Control.selected u := by simpa only [Control.selected, ext] using sel
  have none : enterSite u = none :=
    Pid1Entries.enterSite_none_of_quiet (by rw [rip]; decide)
  have owner : siteAt (h ++ [⟨s,.run i,u,es⟩]) u = siteAt h s := by
    simp only [siteAt, List.foldl_append, List.foldl_cons, List.foldl_nil, none, Option.getD_none]
  have ip : u.RIP.toNat = 0x400b70 := congrArg BitVec.toNat rip
  constructor
  · intro header _ cut
    cases header with
    | false => rw [ip] at cut; exact absurd cut (by decide)
    | true =>
      obtain ⟨ch, live, cur, fd, ptr, len⟩ := src.extra.readLoop sel pc
      obtain ⟨desc, file, found, socket, peer⟩ := live
      refine ⟨.header, (s.regValue .rsp).toNat + 8, .empty, ch, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨by simpa only [quiet.2.2.2.2] using cur.pending, cur.remaining,
          by simpa only [bytesAt, memory, ext] using cur.buffer, fun _ _ eq => nomatch eq⟩
      · refine ⟨by simpa only [descriptorId, ext] using desc, file,
          by simpa only [ext] using found, socket, ?_⟩
        rw [LinuxLemmas.peer_eq] at peer ⊢
        change ((u.external.socketForTarget? file.target).bind _) = _
        rw [ext]
        exact peer
      · rw [regs]
      · change ((u.regValue .r15).setWidth 32).toNat = _ ∧ _ ∧ _
        simpa only [regs, ByteArray.size_empty, ReadPart.capacity, Nat.add_zero, Nat.sub_zero]
          using And.intro fd (And.intro ptr len)
      · rw [ip]; exact fun bad => absurd bad (by decide)
  · intro d v events c _ _ called pid; exact (Successor.user_no_call on called pid).elim
  · intro _ cut; rw [ip] at cut; exact absurd cut (by decide)
  · intro d v events c _ _ called pid; exact (Successor.user_no_call on called pid).elim
  · intro _ _ cut; rw [ip] at cut; exact absurd cut (by decide)
  · intro _ _ cut; rw [ip] at cut; exact absurd cut (by decide)
  · intro _ _ cut; rw [ip] at cut; exact absurd cut (by decide)
  · intro _ _ cut; rw [ip] at cut; exact absurd cut (by decide)
  · intro _ lo _; rw [ip] at lo; exact absurd lo (by decide)
  · exact fun _ => attested_of_run inv hist quiet (owner ▸ id) (by simp only [memory, ext])

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
