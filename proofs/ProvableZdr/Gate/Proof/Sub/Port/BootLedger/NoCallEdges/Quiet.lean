import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Defs
import ProvableZdr.Gate.Contracts.Boot.IoLedger

/-! # Boot ledger: an edge with no call and no socket output keeps every stage -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude

namespace K1

theorem holds_quiet {st : Stage} {h : List Edge} {e : Edge} (call : e.call = none)
    (out : e.events.filterMap installed.vsock.output = []) (old : st.Holds h) :
    st.Holds (h ++ [e]) := by
  obtain ⟨sock, chan, count⟩ := old
  refine ⟨?_, ?_, ?_⟩
  · rw [(privconst% ProvableZdr.Gate.Contracts.Wire.SocketRoute
      ProvableZdr.Gate.Contracts.Wire.SocketRoute.history_append), out, List.foldl_nil]
    rw [← sock]
    simp [io_acquire_eq, call, Id.run, pure]
  · simpa [vsockOut, history, out] using chan
  · simpa [call] using count

end K1
end ProvableZdr.Gate.Proof.Boot
