import ProvableZdr.Llama2c.Registry.Replay
import ProvableZdr.Llama2c.Img.Image
import LinuxUserProofs.Musl.InitLibc
import LinuxUserProofs.Musl.Exit
import LinuxUserProofs.Musl.CopyTls
import LinuxUserProofs.Musl.Memcpy.Proof
import LinuxUserProofs.Musl.SyscallCp
import LinuxUserProofs.Musl.SyscallRet

namespace ProvableZdr.Llama2c.Registry

open X86Proofs X86Proofs.VM LinuxUserProofs LinuxUserProofs.Musl ProvableZdr.Llama2c.Img

set_option Elab.async false
set_option maxRecDepth 8192

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.initSsp_satisfies `ProvableZdr.Llama2c.Registry.Proof.initSsp
    [(`LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__init_ssp, `ProvableZdr.Llama2c.Img.Fn.__init_ssp)]

theorem __init_ssp_satisfies :
    Satisfies image "__init_ssp" (arrayFnSpec image.code emptyFootprint) :=
  Proof.initSsp image place___init_ssp (Image.ofList_entry namesNodup (i := 29) rfl)

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.funcsOnExit_satisfies `ProvableZdr.Llama2c.Registry.Proof.funcsOnExit
    [(`LinuxUserProofs.Musl.Exit.Generated.Fn.__funcs_on_exit, `ProvableZdr.Llama2c.Img.Fn.__funcs_on_exit),
     (`LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__init_ssp, `ProvableZdr.Llama2c.Img.Fn.__funcs_on_exit)]

theorem __funcs_on_exit_satisfies :
    Satisfies image "__funcs_on_exit" (arrayFnSpec image.code emptyFootprint) :=
  Proof.funcsOnExit image place___funcs_on_exit (Image.ofList_entry namesNodup (i := 34) rfl)

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.errnoLocation_satisfies `ProvableZdr.Llama2c.Registry.Proof.errnoLocation
    [(`LinuxUserProofs.Musl.ErrnoLocation.Generated.Fn.__errno_location, `ProvableZdr.Llama2c.Img.Fn.__errno_location)]

theorem __errno_location_satisfies :
    Satisfies image "__errno_location" (errnoLocationSpec) :=
  Proof.errnoLocation image place___errno_location (Image.ofList_entry namesNodup (i := 111) rfl)

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.memcpy_satisfies `ProvableZdr.Llama2c.Registry.Proof.memcpy
    [(`LinuxUserProofs.Musl.Memcpy.Generated.Fn.memcpy, `ProvableZdr.Llama2c.Img.Fn.memcpy)]

theorem memcpy_satisfies :
    Satisfies image "memcpy" (memcpySpec image.code) :=
  Proof.memcpy image place_memcpy (Image.ofList_entry namesNodup (i := 98) rfl)

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.syscallCp_satisfies `ProvableZdr.Llama2c.Registry.Proof.syscallCp
    [(`LinuxUserProofs.Musl.SyscallCp.Generated.Fn.__syscall_cp, `ProvableZdr.Llama2c.Img.Fn.__syscall_cp),
     (`LinuxUserProofs.Musl.SyscallCp.Generated.Fn.__syscall_cp_c, `ProvableZdr.Llama2c.Img.Fn.__syscall_cp_c)]

theorem __syscall_cp_satisfies :
    VM.SatisfiesCalls image "__syscall_cp" (syscallCpSpec image.code) :=
  Proof.syscallCp image place___syscall_cp place___syscall_cp_c
    (Image.ofList_entry namesNodup (i := 103) rfl) (Image.ofList_entry namesNodup (i := 102) rfl)

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.syscallRet_satisfies `ProvableZdr.Llama2c.Registry.Proof.syscallRet
    [(`LinuxUserProofs.Musl.SyscallRet.Generated.Fn.__syscall_ret, `ProvableZdr.Llama2c.Img.Fn.__syscall_ret)]

theorem __syscall_ret_satisfies :
    Satisfies image "__syscall_ret" (syscallRetSpec image.code) :=
  Proof.syscallRet image place___syscall_ret (Image.ofList_entry namesNodup (i := 37) rfl)
    placed___syscall_ret ⟨__errno_location_satisfies, trivial⟩

run_cmd do
  Replay.contract
    `LinuxUserProofs.Musl.copyTls_satisfies `ProvableZdr.Llama2c.Registry.Proof.copyTls
    [(`LinuxUserProofs.Musl.InitTls.Generated.Fn.__copy_tls, `ProvableZdr.Llama2c.Img.Fn.__copy_tls)]

theorem __copy_tls_satisfies :
    Satisfies image "__copy_tls" (copyTlsSpec (place___copy_tls.sym "__libc") image.code) :=
  Proof.copyTls image place___copy_tls (Image.ofList_entry namesNodup (i := 109) rfl)
    placed___copy_tls ⟨⟨by decide +kernel, trivial⟩, trivial, trivial⟩ ⟨memcpy_satisfies, trivial⟩

end ProvableZdr.Llama2c.Registry
