import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticHandoff
import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticRanges

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Spec Composition Llama2c.Calls Llama2c.Main.Exit

local instance (a b : Range) : Decidable (NumDisjoint a b) := by
  unfold NumDisjoint; infer_instance

/-- The live tokenizer FILE allocation is outside the static stderr and
errno ranges at a short-read diagnostic. -/
theorem shortFileApart {l s H fp keep base below above}
    (heap : HeapHere (Concrete.heapEnv l) H 0x418078 keep s.external base below above)
    (layout : ReadCheckpoint.StdioLayout (Concrete.heapEnv l) 0x418078 base below above)
    (stdio : PipeStdioInv l (FileHeap.owns H) [⟨fp,.tokenizer⟩] s) :
    NumDisjoint (fp,Musl.Stdio.fileBytes) (stderr,Musl.Stdio.fileBytes) ∧ NumDisjoint (fp,Musl.Stdio.fileBytes) (0x4180ac,4) := by
  have owned := (stdio.heapFiles ⟨fp,.tokenizer⟩ (List.mem_singleton_self _)).2.1
  constructor
  all_goals
    apply NumDisjoint.symm
    exact ReadCheckpoint.StdioLayout.fileApart heap.inv owned ⟨_,layout.dataSeg,by decide,by decide⟩

/-- Reuse the entry stack window and the original heap FILE after printing.
The native writer supplies the new stderr representation and preserves bytes
outside stderr, errno and its stack window. -/
theorem DiagnosticReturn.afterPrint {l d fp v w m k above}
    (entry : DiagnosticReturn l d fp v m above)
    (rsp : word w 4=word v 4) (fs : word w 53=word v 53)
    (view : Memory.space k=Memory.space m)
    (outside : ∀ (a : Ptr) (bits : Nat), a.toNat+bits/8≤Memory.userLimit →
      (a.toNat+bits/8≤0x419000 ∨ d=.short) →
      (∀ r∈diagnosticWrites (word v 4), NumDisjoint (a,bits/8) r) → memLoad k a bits=memLoad m a bits)
    (err : FileRep k stderr .stderr)
    (apart : d=.short → NumDisjoint (fp,Musl.Stdio.fileBytes) (stderr,Musl.Stdio.fileBytes) ∧ NumDisjoint (fp,Musl.Stdio.fileBytes) (0x4180ac,4)) :
    DiagnosticReturn l d fp w k above := by
  have rd {a n} (h : Readable m a n) : Readable k a n := ⟨h.1,Accessible.of_space' view h.2⟩
  have wr {a n} (h : Writable code m a n) : Writable code k a n :=
    ⟨h.1,Accessible.of_space' view h.2.1,fun x hx => Apart.of_space' view (h.2.2 x hx)⟩
  have base : (word v 4-2216).toNat=(word v 4).toNat-2216 := entry.window.base
  have floor := entry.floor
  have low {a : Ptr} {bits} (bound : a.toNat+bits/8≤0x419000)
      (stream : NumDisjoint (a,bits/8) (stderr,Musl.Stdio.fileBytes)) (errno : NumDisjoint (a,bits/8) (0x4180ac,4)) :
      memLoad k a bits=memLoad m a bits := by
    apply outside _ _ (Nat.le_trans bound (by decide)) (.inl bound)
    intro r hr
    simp only [diagnosticWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact .inl (by change a.toNat+bits/8 ≤ (word v 4-2216).toNat; omega)
    · exact stream
    · exact errno
  have fieldStable {p : Ptr} (read : Readable m p Musl.Stdio.fileBytes)
      (where_ : p.toNat+Musl.Stdio.fileBytes≤0x419000 ∨ d=.short)
      (sep : ∀ r∈diagnosticWrites (word v 4), NumDisjoint (p,Musl.Stdio.fileBytes) r)
      (off bits : Nat) (fit : off+bits/8≤Musl.Stdio.fileBytes) : field k p off bits=field m p off bits := by
    have bound := read.1
    change p.toNat+Musl.Stdio.fileBytes≤Memory.userLimit at bound
    have user : Memory.userLimit<2^64 := by decide
    have addr : (p+BitVec.ofNat 64 off).toNat=p.toNat+off := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off<2^64 by omega),Nat.mod_eq_of_lt (by omega)]
    apply outside _ _ (by rw [addr]; omega) (where_.imp_left (fun h => by rw [addr]; omega))
    intro r hr
    have h := sep r hr
    change p.toNat+Musl.Stdio.fileBytes≤r.1.toNat ∨ r.1.toNat+r.2≤p.toNat at h
    change _+bits/8≤r.1.toNat ∨ r.1.toNat+r.2≤_
    rw [addr]; omega
  have heap {f} (hf : f∈diagnosticFiles d fp) :
      ∀ r∈diagnosticWrites (word v 4), NumDisjoint (f.ptr,Musl.Stdio.fileBytes) r := by
    cases d with
    | openFile => exact nomatch hf
    | short =>
      obtain rfl := List.mem_singleton.mp hf
      intro r hr
      simp only [diagnosticWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact (entry.heapApart rfl _ (by simp)).symm
      · exact (apart rfl).1
      · exact (apart rfl).2
  have sep {p : Ptr} (hp : Musl.Stdio.Exit.Represented (diagnosticFiles d fp) p) (ne : p≠stderr) :
      ∀ r∈diagnosticWrites (word v 4), NumDisjoint (p,Musl.Stdio.fileBytes) r := by
    rcases hp with rfl|rfl|rfl|⟨f,hf,rfl⟩
    all_goals first | exact (ne rfl).elim | exact heap hf | skip
    all_goals
      intro r hr
      simp only [diagnosticWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact Or.inl (Nat.le_trans (by decide : _≤0x419000) (show 0x419000≤(word v 4-2216).toNat by omega))
      · first | exact .inl (by decide) | exact .inr (by decide)
      · first | exact .inl (by decide) | exact .inr (by decide)
  have location {p : Ptr} (hp : Musl.Stdio.Exit.Represented (diagnosticFiles d fp) p) :
      p.toNat+Musl.Stdio.fileBytes≤0x419000 ∨ d=.short := by
    cases d with
    | short => exact .inr rfl
    | openFile =>
      rcases hp with rfl|rfl|rfl|⟨f,hf,_⟩
      all_goals first | exact .inl (by decide) | exact nomatch hf
  let files := diagnosticFiles d fp
  have links (xs : List OpenFileSlot) (sub : ∀ f∈xs, f∈files) (prev head : Ptr) :
      Linked m prev head xs → Linked k prev head xs := by
    induction xs generalizing prev head with
    | nil => exact id
    | cons f tail ih =>
      rintro ⟨eq,back,next⟩
      have member := sub f (.head _)
      have r : Musl.Stdio.Exit.Represented files f.ptr := .inr (.inr (.inr ⟨f,member,rfl⟩))
      have atFile := fieldStable (entry.files.windows f.ptr r).1.read (location r) (heap member)
      refine ⟨eq,(atFile 104 64 (by decide)).trans back,?_⟩
      rw [atFile 112 64 (by decide)]
      exact ih (fun g hg => sub g (.tail _ hg)) _ _ next
  have table : ExitFileTable files k := by
    refine ⟨entry.files.list,rd entry.files.head,wr entry.files.headWritable,?_,?_,
      ⟨rd entry.files.flag.1,(low (by decide) (by decide) (by decide)).trans entry.files.flag.2⟩,err,?_,?_⟩
    · rw [low (a:=ListAdd.head) (bits:=64) (by decide) (by decide) (by decide)]
      exact links _ (fun _ h => h) _ _ entry.files.links
    · intro r hr
      have h := entry.files.refs r hr
      rcases List.mem_cons.mp hr with rfl|more
      · exact ⟨rd h.1,(low (by decide) (by decide) (by decide)).trans h.2⟩
      rcases List.mem_cons.mp more with rfl|last
      · exact ⟨rd h.1,(low (by decide) (by decide) (by decide)).trans h.2⟩
      obtain rfl := List.mem_singleton.mp last
      exact ⟨rd h.1,(low (by decide) (by decide) (by decide)).trans h.2⟩
    · intro p hp
      by_cases isErr : p=stderr
      · exact isErr ▸ ⟨_,err⟩
      obtain ⟨kind,rep⟩ := entry.files.objects p hp
      exact ⟨kind,rep.ofFields view (fieldStable rep.readable (location hp) (sep hp isErr))⟩
    · intro p hp
      obtain ⟨acc,drained,consumed⟩ := entry.files.windows p hp
      refine ⟨WriteRequest.fileAccessOfSpace acc view,?_⟩
      by_cases isErr : p=stderr
      · subst p; exact ⟨(ReadCheckpoint.stderrBounds err).1,err.noPendingRead (.inr rfl)⟩
      have stable := fieldStable acc.read (location hp) (sep hp isErr)
      exact ⟨(stable 40 64 (by decide)).trans (drained.trans (stable 56 64 (by decide)).symm),
        (stable 8 64 (by decide)).trans (consumed.trans (stable 16 64 (by decide)).symm)⟩
  refine ⟨rsp ▸ entry.window.of_space view,rsp ▸ entry.floor,fs.trans entry.fs,
    ⟨rd entry.self.1,(low (by decide) (by decide) (by decide)).trans entry.self.2⟩,table,rsp ▸ entry.heapApart,?_,
    (low (by decide) (by decide) (by decide)).trans entry.tid⟩
  exact ⟨⟨rd entry.shutdown.fini.1,(low (by decide) (by decide) (by decide)).trans entry.shutdown.fini.2⟩,
    ⟨rd entry.shutdown.weak.1,(low (by decide) (by decide) (by decide)).trans entry.shutdown.weak.2⟩,
    ⟨rd entry.shutdown.lock.1,(low (by decide) (by decide) (by decide)).trans entry.shutdown.lock.2⟩,
    rd entry.shutdown.tid,rd entry.shutdown.flag⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
