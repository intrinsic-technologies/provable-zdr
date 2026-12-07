import ProvableZdr.Llama2c.Musl.Fmt.Print.Templates
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFormat

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Stdio Stdio.Formats

/-- Output of the literal pass immediately before a conversion is empty.
For integer zero musl writes a padding byte and then an empty digit span. -/
def directiveWrites : ArgVal → List Bytes
  | .str s => [[], [], s]
  | .int i => if i = 0 then [[], [], ascii "0", []] else
      [[], if i < 0 then ascii "-" else [], ascii (toString i.natAbs)]

def writeChunks : List Segment → List ArgVal → List Bytes
  | [], _ => []
  | .lit s :: rest, vs => s :: writeChunks rest vs
  | .arg _ :: rest, v :: vs => directiveWrites v ++ writeChunks rest vs
  | .arg _ :: _, [] => []

theorem directiveBytes (v : ArgVal) : (directiveWrites v).flatten = v.render := by
  cases v with
  | str s => simp [directiveWrites, ArgVal.render]
  | int i =>
    by_cases z : i = 0
    · subst i; decide +kernel
    · by_cases neg : i < 0 <;> simp [directiveWrites, ArgVal.render, decimal, z, neg]

theorem chunkBytes (segs : List Segment) (vs : List ArgVal) :
    (writeChunks segs vs).flatten = renderSegments segs vs := by
  induction segs generalizing vs with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | lit bs => simp [writeChunks, renderSegments, ih]
    | arg k => cases vs <;> simp [writeChunks, renderSegments, List.flatten_append, directiveBytes, ih]

theorem releaseWrites (t : PrintTemplate) (vs : List ArgVal) (kinds : vs.map ArgVal.kind = t.args) :
    (writeChunks (segments t) vs).flatten = renderTemplate t vs :=
  (chunkBytes ..).trans (segmentsRender t vs kinds)

/-- A sequence of successful writer calls with their intervening scratch updates. -/
inductive Sent (s : FileSink) (p : BitVec 64) : KernelData → List Bytes → KernelData → Prop
  | done {m n} (quiet : s.Emits p [] m n) : Sent s p m [] n
  | write {m a b n bytes rest} (setup : s.Emits p [] m a) (output : s.Emits p bytes a b)
      (next : Sent s p b rest n) : Sent s p m (bytes :: rest) n

theorem Sent.flatten {s p m chunks n} (h : Sent s p m chunks n) : s.Emits p chunks.flatten m n := by
  induction h with
  | done quiet => exact quiet
  | write setup output _ ih => simpa using s.append setup (s.append output ih)

theorem formatted {s t vs p c o} (kinds : vs.map ArgVal.kind = PrintTemplate.args t)
    (abi : Call.Returns c o) (sent : Sent s p c.mem (writeChunks (segments t) vs) o.store)
    (count : word o.values 0 = BitVec.ofNat 64 (renderTemplate t vs).length) :
    FileFormatResult s t vs p c o :=
  ⟨abi, releaseWrites t vs kinds ▸ sent.flatten, count⟩

/-- A write confined to formatter scratch leaves the public stream unchanged,
including bytes already pending in its FILE. -/
theorem fileSinkQuiet {s : Session} {m n : KernelData} {p : BitVec 64} {W : List Range}
    (frame : KeptBytes m n W) (file : FileAccess m p)
    (fileAway : ∀ w ∈ W, Apart m p 232 w.1 w.2)
    (low : (field m p 56 64).toNat + pending m p ≤ Memory.userLimit)
    (windowAway : ∀ w ∈ W, Apart m (field m p 56 64) (pending m p) w.1 w.2) :
    (fileSink s).Emits p [] m n := by
  have kept (off : Nat) (fits : off + 8 ≤ 232) : field n p off 64 = field m p off 64 := by
    apply frame.load (file.readAt off 8 fits (by decide)).1
    intro w hw
    have addr := toNat_add_ofNat file.read.1 (by omega : off < 232)
    apply Apart.symm
    apply (fileAway w hw).symm.sub file.read.1 <;> omega
  have base := kept 56 (by decide)
  have count : pending n p = pending m p := by unfold pending; rw [base,kept 40 (by decide)]
  have chunks : WriteRequest.chunk n ⟨(field m p 56 64).toNat, pending m p⟩ =
      WriteRequest.chunk m ⟨(field m p 56 64).toNat, pending m p⟩ := by
    unfold WriteRequest.chunk
    congr 1; funext i
    have bound : i.val < pending m p := i.isLt
    have addr := toNat_add_ofNat low bound
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    congr 1
    apply frame.load (by change _ + 1 ≤ _; omega)
    intro w hw
    apply Apart.symm
    apply (windowAway w hw).symm.sub low <;> omega
  obtain ⟨backing, eq⟩ := frame.eq
  have tty : n.tty? s.pty = m.tty? s.pty := by rw [eq]; rfl
  change streamContents s p n = streamContents s p m ++ []
  simp only [streamContents, tty, base, count, chunks, List.append_nil]

end ProvableZdr.Llama2c.Musl.Fmt.Print
