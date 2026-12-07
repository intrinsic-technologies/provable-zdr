import ProvableZdr.Llama2c.Musl.Stdio.FgetsPipeScan
import ProvableZdr.Llama2c.Musl.Stdio.FgetsCopyRange
import ProvableZdr.Llama2c.Musl.Stdio.Direction

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- On a buffered LF hit, scan and copy through the LF while the next line
    can already be present in the same FILE window. -/
theorem copyWindow {c v m target} {capacity : Ptr} {xs : List UInt8}
    (window : BufferedBytes m xs) (hit : xs.idxOf 10 < xs.length)
    (file : FileRep m stdin .stdin)
    (scan : ScanRoom c m xs.length (field m stdin 8 64))
    (copy : CopyRoom c m (xs.idxOf 10+1) (field m stdin 8 64) target)
    (cursorApart : ∀ r ∈ scanWrites c, Apart m (stdin+8) 8 r.1 r.2)
    (fits : xs.idxOf 10+1 ≤ capacity.toNat) (small : capacity.toNat ≤ 511)
    (regs : Registers c v) (pos : word v 12 = target) (len : word v 15 = capacity)
    (df : v[22].get 1 = 0) :
    ∃ z n, StepsLe image (9*xs.idxOf 10+63 + (4*(xs.idxOf 10+1)+25))
      (block 17 Fn.fgets.b17 v m) (block 21 Fn.fgets.b21 z n) ∧ Registers c z ∧
      word z 12 = target+BitVec.ofNat 64 (xs.idxOf 10+1) ∧ word z 5 = BitVec.ofNat 64 (xs.idxOf 10+1) ∧
      KeptBytes m n (scanWrites c ++ [(scratch c,8),(target,xs.idxOf 10+1)]) ∧
      ∀ i (hi : i < xs.idxOf 10+1), memByte n (target+BitVec.ofNat 64 i) = xs[i]'(by omega) := by
  have nonempty := List.length_pos_iff.mp (show 0 < xs.length by omega)
  obtain ⟨w,k,search,wf,wp,wl,found,saved⟩ := scanWindow window nonempty scan regs pos len
  have inK : CopyRoom c k (xs.idxOf 10+1) (field m stdin 8 64) target :=
    ⟨copy.injective.of_space saved.space,saved.readable copy.pos,saved.readable copy.read,
      saved.writable copy.write,saved.readable copy.src,saved.writable copy.dst,
      copy.separate,copy.returnApart,copy.sourceApart⟩
  have old : field k stdin 8 64 = field m stdin 8 64 := saved.load scan.pos.1 cursorApart
  have start : Thread.enter image "fgets" 17 v m [] = some (block 17 Fn.fgets.b17 v m) := by
    rw [Thread.enter_of_func lookup]; rfl
  have dir : w[22] = v[22] := (Direction.steps search
    (Direction.Start.running ⟨"fgets",17,v,m,[],by decide,trivial,rfl,start⟩)).2.2.choose_spec.1
  rw [Memchr.answer,ite_eq_left hit] at found
  obtain ⟨z,n,path,zf,zp,zn,kept,bytes⟩ :=
    copyBuffered inK fits small (bufferedSourceNeZero file window nonempty) wf wp wl found old (dir ▸ df)
  refine ⟨z,n,search.trans path,zf,zp,zn,saved.trans kept,?_⟩
  intro i hi
  have bound : i < xs.length := by omega
  have addr := toNat_add_ofNat (window.readable nonempty).1 bound
  have place := (window.readable nonempty).1
  have stays := saved.bytes (field m stdin 8 64 + BitVec.ofNat 64 i) (by omega) (by
    intro r member
    rcases List.mem_cons.mp member with rfl|tail
    · exact (scan.source i bound).1
    · obtain rfl := List.mem_singleton.mp tail
      exact (scan.source i bound).2)
  exact (bytes i hi).trans (stays.trans (by apply UInt8.toBitVec_inj.mp; simpa [memLoad] using window.bytes i bound))

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
