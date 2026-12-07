import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReturnScrub
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadCursor
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadStoredKeys

/-! # The first record-scrub instruction from its three remaining sources

`ParentFirstScrub.first_scrub_rest` covers the arrivals at `0x40108a` from the WEIGHTS arm's
`jne` (`0x400e2a`), the committed REP's jump (`0x400fa9`) and the LOAD arm's jump (`0x401000`).
Each case reduces to the source's record (`scrub_of_record`) or to an existing supplier:

* `0x401000`: `Create.load_scrub_of_stores` with `Create.keyStores_of_return`, from
  `Create.CryptoReturnStores` (the crypto return leaves the LOAD keys stored);
* `0x400fa9`: `rep_scrub_of_full`, from a returned send that wrote the whole REP frame
  (`RepCommitFull`, proved here from `ReturnedSend.repPath`);
* `0x400e2a`: `scrub_of_record` across the `jne`, from the record at its taken side
  (`WeightsScrubRecord`).

`first_scrub_rest_of` is the reduction and uses only `inv` and `src`. `first_scrub_rest_of_inputs`
supplies `RepCommitFull` and keeps the other two facts as inputs. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.FirstScrub
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- At the committed REP's jump into the scrub, the returned send wrote the whole frame. -/
def RepCommitFull : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → h ≠ [] → Control.selected s →
    s.RIP = 0x400fa9 → ∃ finish f next, ReturnedSend installed h s w finish (Int.ofNat f.encode.size) f next

/-- The committed REP's jump lies on the REP send's checks, so the returned send's `repPath`
gives the whole frame. -/
theorem repCommitFull : RepCommitFull := by
  intro h s w inv src hist sel jump
  have at9 : s.RIP.toNat = 0x400fa9 := by rw [jump]; rfl
  obtain ⟨owner, _⟩ := send_history 2 inv src sel (by rw [at9]; decide)
  obtain ⟨finish, ret, f, next, sent⟩ :=
    (inv.endpoint.refined.wire hist).returnedSend sel owner (by rw [at9]; decide)
  obtain rfl := sent.repPath (by rw [at9]; decide)
  exact ⟨finish, f, next, sent⟩

/-- At the WEIGHTS arm's `jne` into the scrub (a chunk that is not the last), the record
holds for the session phase. -/
def WeightsScrubRecord : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → h ≠ [] → Control.selected s →
    s.RIP = 0x400e2a → Engine.step P s (.run i) = .next u es → u.RIP = 0x40108a →
    RecordMemory s (rxAt installed h) (monAt installed h).session.phase w.ready w.next

private theorem rip_of_toNat {s : KernelState} {n : Nat} (small : n < 2^64) (at_ : s.RIP.toNat = n) :
    s.RIP = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (at_.trans (Nat.mod_eq_of_lt small).symm)

/-- The WEIGHTS arm's `jne` keeps the kernel data, so its source's record is the scrub's. -/
theorem weights_scrub (record : WeightsScrubRecord) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (on : Control.selected u) (pc : u.RIP = 0x40108a) (jump : s.RIP = 0x400e2a) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have ext := (Receive.jumpForm_step_exact (.jcc32 5 0x25a) inv.endpoint.refined.machine sel
    (by rw [jump]; decide) (by rw [jump]; decide) (by rw [jump]; decide +kernel) run).2.1
  exact scrub_of_record inv hist quiet on pc ext (record inv src hist sel jump run pc)

/-- The first record-scrub instruction from the WEIGHTS `jne`, the committed REP and LOAD, from
the three source facts. -/
theorem first_scrub_rest_of (stores : Create.CryptoReturnStores) (rep : RepCommitFull)
    (weights : WeightsScrubRecord) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (hist : h ≠ []) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (quiet : NoEmission h s (.run i) u es)
    (on : Control.selected u) (pc : u.RIP = 0x40108a)
    (from_ : s.RIP.toNat ∈ [0x400e2a, 0x400fa9, 0x401000]) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at from_
  rcases from_ with at_ | at_ | at_
  · exact weights_scrub weights inv src hist sel run quiet on pc (rip_of_toNat (by decide) at_)
  · have jump := rip_of_toNat (by decide) at_
    obtain ⟨finish,f,next,sent⟩ := rep inv src hist sel jump
    exact rep_scrub_of_full inv hist sel run quiet on pc jump sent
  · exact Create.load_scrub_of_stores (Create.keyStores_of_return stores) inv src hist sel
      (rip_of_toNat (by decide) at_) run quiet on pc

/-- `first_scrub_rest_of` with the committed REP supplied. -/
theorem first_scrub_rest_of_inputs (stores : Create.CryptoReturnStores) (weights : WeightsScrubRecord)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s) (hist : h ≠ [])
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (pc : u.RIP = 0x40108a)
    (from_ : s.RIP.toNat ∈ [0x400e2a, 0x400fa9, 0x401000]) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w :=
  first_scrub_rest_of stores repCommitFull weights inv src hist sel run quiet on pc from_

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.FirstScrub
