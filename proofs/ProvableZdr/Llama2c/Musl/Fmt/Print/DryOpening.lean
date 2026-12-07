import ProvableZdr.Llama2c.Musl.Fmt.Print.Opening
import ProvableZdr.Llama2c.Musl.Fmt.Print.DryHead
import ProvableZdr.Llama2c.Musl.Fmt.Print.DryPercent

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

theorem dryEnding {c B m v p} (f : CoreFrame c B m) (ret : c.Returnable) (null : word c.args 7 = 0#64)
    (bp : v[5].get 64 = B + 320#64) (df : v[22] = c.args[22]) (ctl : savedControls v = savedControls c.args)
    (n : Fin 32) (start : v[14].get 64 = p) (cnt : v[8].get 64 = 0#64) (prev : v[15].get 64 = BitVec.ofNat 64 n)
    (e : Ending) (s : DryText c B p e.bytes) (table : e.table c B) :
    Scan.Runs 562 (block 14 Fn.printf_core.b14 v m) (DryResult c B) := by
  have h := (s.afterWrites f.kept).head
  apply dryHead (N := 438) f ret null bp df ctl n start cnt prev h.1 h.2
  intro nz w bp' ptr original al sum limit d cc
  cases e with
  | nul => exact (nz rfl).elim
  | conversion k rest => exact dryPercent f ret null bp' d cc n original ptr al sum limit k s table

/-- A nonempty initial literal continues to the next iteration. At that
point the saved format cursor is the beginning of the suffix and R15D is
the number of literal bytes just skipped. -/
theorem dryLeading {c B m v p} (f : CoreFrame c B m) (ret : c.Returnable) (null : word c.args 7 = 0#64)
    (bp : v[5].get 64 = B + 320#64) (df : v[22] = c.args[22]) (ctl : savedControls v = savedControls c.args)
    (start : v[14].get 64 = p) (cnt : v[8].get 64 = 0#64) (prev : v[15].get 64 = 0#64)
    (lit : Bytes) (e : Ending) (short : lit.length < 32) (ord : 37 ∉ lit)
    (s : DryText c B p (lit ++ e.bytes)) (table : e.table c B) :
    Scan.Runs 1220 (block 14 Fn.printf_core.b14 v m) (DryResult c B) := by
  let n : Fin 32 := ⟨lit.length, short⟩
  have tail := s.dropLiteral lit
  obtain ⟨read,byte⟩ := (s.afterWrites f.kept).head
  by_cases empty : lit = []
  · subst lit
    exact (dryEnding f ret null bp df ctl 0 start cnt prev e s table).mono (by decide)
  have positive : n.val ≠ 0 := by simpa [n] using empty
  have lowNe : ∀ j : Fin 32, j.val ≠ 0 → (BitVec.ofNat 64 j).setWidth 32 ≠ 0#32 := by decide +kernel
  have nonzero := lowNe n positive
  apply Scan.Runs.mono
  apply dryHead (N := 1096) f ret null bp df ctl 0 start cnt prev read byte
  · intro _ z rbp r12 r14 al count limit d cc
    obtain ⟨u, path, ku, pos, ch⟩ := literalScan lit e.bytes (s.afterWrites f.kept) ord r12 al
    have tailHead := (tail.afterWrites f.kept).head
    have rest : Scan.Runs 706 (block 3 Fn.printf_core.b3 u m) (DryResult c B) := by
      apply delimiter (N := 626) pos ch tailHead.1 tailHead.2 (e.delimiter tail f.kept)
      intro w kw endPtr bx
      have keep := ku.trans kw
      apply dryCount (N := 594) f null 0 n (keep.bp ▸ rbp) (keep.start ▸ r14) endPtr bx
        (by dsimp only [n]; bv_omega) (keep.count ▸ count) (keep.limit ▸ limit)
      intro y m' fr bp' bx' cnt' len width df' ctl'
      apply Scan.Runs.mono
      core_step Fn.printf_core.b12_eval [len, nonzero]
      core_step Fn.printf_core.b13_eval []
      exact dryEnding fr ret null bp' (df'.trans (keep.df.trans d)) (ctl'.trans (keep.ctrl.trans cc)) n
        bx' cnt' width e tail table
      decide
    obtain ⟨o, run, ok⟩ := rest
    exact ⟨o,(path.exec run).mono (by omega),ok⟩
  · decide

end ProvableZdr.Llama2c.Musl.Fmt.Print
