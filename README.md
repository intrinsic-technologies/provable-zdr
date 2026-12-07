# provable-zdr: Verifiable Zero Data Retention for LLM Inference

We present an LLM inference service that runs in AWS Nitro enclaves using the [llama2.c](https://github.com/karpathy/llama2.c) CPU inference engine and offers formally verified ZDR. User prompts, model weights and outputs are end-to-end encrypted and never visible to the provider. We provide a formal proof in Lean that the binaries running in the enclave satisfy ZDR and run the llama2.c inference engine with the user's input and weights.

Our Lean proofs of ZDR are based on the x86 binary images running in the AWS Nitro enclave. Using the [lean-x86](https://github.com/intrinsic-technologies/lean-x86) and [lean-linux-user](https://github.com/intrinsic-technologies/lean-linux-user) semantics for x86 Linux user space, the proofs show that the binaries do no extraneous logging and only send public protocol messages and replies to user requests, with every reply encrypted for the user. This involves verifying that the Hybrid Public Key Encryption (HPKE) stack in the inference gateway and the cross-process calls between the gateway and the inference engine work properly. The user can then use AWS Nitro attestations to verify that these exact binaries are running on the server, giving a strong combined ZDR guarantee.

## How it works

We consider the two participants in a simplified standard inference setup:

- The **user** brings the model weights and the prompts. They want ZDR for the weights, the prompts and the answers, and they want each answer to be computed by their own model.
- The **inference provider** runs the llama2.c CPU inference service on an EC2 instance and starts the enclave. It wants to offer ZDR that the user can verify rather than take on trust.

provable-zdr provides both with two layers:

- **A trusted execution environment (TEE).** Inference runs in an AWS Nitro enclave, which the provider cannot access. The provider stores the weights encrypted under the user's weights key. The user's client checks the enclave's attestation, then sends that key and each request encrypted to a key generated inside the enclave, so the provider only ever handles ciphertext and public messages.
- **Formal verification.** Attestation identifies the programs in the enclave but gives no guarantee about what they can do. Lean proofs about their compiled binaries show that everything they send is public or encrypted for the user, with no unexpected logging or retention. The proofs also show that each reply carries the output of the exact engine on the user's request and weights, unless the engine failed to start, in which case the reply reports the failure.

![The user's machine talks to the Nitro enclave through the provider's server. Requests, replies and weights are encrypted, the attestation is an AWS Nitro attestation, and ZDR for the gateway and the engine is verified in Lean](assets/architecture.svg)

We implement this with the following four services, where the user's client and the provider's relay run outside the enclave, and the gateway and the engine run inside it.

- **Client (`zdr-client`)** runs on the user's machine. It encrypts the weights for the provider to store. After checking the attestation, it sends the weights key through the relay, encrypted to the enclave's key, and the relay streams the encrypted weights into the enclave. It encrypts each request and decrypts each reply.
- **Relay (`zdr-relay`)** runs on the EC2 instance that hosts the enclave (the parent instance). It is untrusted. It forwards frames and streams the encrypted weights.
- **Gateway (`zdr-gate`)** is the enclave's PID 1 and the only program that talks to the outside. It decrypts the weights into the file `/m`, runs the engine once per request, and sends each reply at a fixed time per request (a 500-second slot).
- **Engine (`runq`)** is unmodified `runq.c` from llama2.c. It runs unprivileged, reads the two prompt lines on stdin and writes its output to stdout.

The enclave runs Linux 6.18.57 with no console. Its only links to the outside are vsock and the Nitro Security Module (NSM), which signs attestation documents.

## ZDR guarantees from formal verification

The programs in the enclave are formally verified to provide ZDR. Two Lean theorems, [`zdr`](proofs/ProvableZdr/Spec/Gate/Statements.lean#L198) and [`faithful`](proofs/ProvableZdr/Spec/Gate/Statements.lean#L199), show that they never log the user's data or send it out unencrypted, and that every answer comes from the user's model. The theorems are about the exact compiled bytes of the gateway and the engine, and hold for every run from boot, whatever the provider sends. They are stated in the semantics of Linux 6.18 user space ([lean-linux-user](https://github.com/intrinsic-technologies/lean-linux-user)) and of the x86 ISA ([lean-x86](https://github.com/intrinsic-technologies/lean-x86)).

Usually ZDR is a promise from the provider that it does not log or keep the user's data. Here the provider cannot access the enclave, so ZDR comes down to what the programs inside it do. They must log nothing and send out user data only encrypted for the user. `zdr` states this, and `faithful` adds that the answers come from the user's model.

- **`zdr`** says that everything the gateway sends out of the enclave is public or encrypted for the user. It opens at most two vsock connections and asks the NSM for at most one attestation. Apart from a fixed one-byte heartbeat, every message it sends is a fixed failure message, the attestation document from AWS, or a message encrypted under the keys the user's client set up. No program writes to a terminal or to any file except the weights file `/m`.
- **`faithful`** says that each reply answers one request from the user's client. It carries the output of the exact `runq` binary run on that request and the user's weights, or says that the engine did not start or crashed in the program loader.

**`zdr` in detail.** `zdr` says that every run is [`Confidential`](proofs/ProvableZdr/Spec/Gate/Statements.lean#L153):

```lean
def Confidential (model : Model) (tr : Trace) : Prop :=
  NoGapExceptEnvironment tr ∧ OnlyVsock model tr ∧
    OutputOk model tr (received model tr) ∧ NSMRequestsOk model tr (received model tr)
```

- [`OnlyVsock`](proofs/ProvableZdr/Spec/Gate/Statements.lean#L127) says that the gateway opens no channel besides two vsock connections, no process writes to a terminal, and the only file written is `/m`.
- [`OutputOk`](proofs/ProvableZdr/Spec/Gate/Statements.lean#L143) says that every frame sent on the session is a fixed failure message (FAIL), the attestation document exactly as the NSM returned it, or a frame sealed under the keys set up by the client's key message (LOAD). No seal nonce repeats.
- [`NSMRequestsOk`](proofs/ProvableZdr/Spec/Gate/Statements.lean#L137) says that the NSM is asked for at most one attestation of the client's nonce and the gateway's public key.
- [`NoGapExceptEnvironment`](proofs/ProvableZdr/Spec/Gate/Statements.lean#L150) says that the gateway and the engine never do anything the Linux and x86 semantics leave out (a system call, step or kernel feature they do not cover), so they cannot satisfy the theorem by stepping outside the semantics. A run leaves the semantics only through the environment, at a kernel response or outside event that the semantics do not cover, such as `clone` failing or a vsock receive faulting part-way. The theorem covers the run up to that point.

**`faithful` in detail.** `faithful` says that every run is a [`FaithfulRun`](proofs/ProvableZdr/Spec/Gate/Statements.lean#L170), meaning every reply frame sent on the session answers a request authenticated under the user's keys. By [`FaithfulReply`](proofs/ProvableZdr/Spec/Gate/Statements.lean#L158), the reply's plaintext `m` takes one of three forms:

```lean
(m = frameOf .notStarted .empty ∧ NoEngineFor tr q) ∨
(m = frameOf (.signaled Signal.SIGSEGV) .empty ∧ LoaderDeathFor tr q) ∨
∃ ending out run start, childProjection tr q = some run ∧
  runqLaunch gate b req weights run start ∧ IsRunOf tr q run start ending out ∧ m = frameOf ending out
```

- The engine did not start, and the reply says so.
- The kernel killed the engine with SIGSEGV while loading it, before any `runq` instruction ran. The reply reports SIGSEGV with no output, the same as a `runq` run that dies of SIGSEGV before writing anything.
- The gateway launched the exact `runq` binary on the request and the weights (`runqLaunch`), and the reply carries the output and ending of that run (`IsRunOf`).

This verification rests on the following trusted components:

- **Lean's kernel.** The verification relies on Lean's kernel (Lean 4.36.0), which checks the proofs, and on its three standard axioms (`propext`, `Quot.sound` and `Classical.choice`).
- **The statements.** The statements of `zdr` and `faithful` are trusted as written, along with the definitions they use in `proofs/ProvableZdr/Spec/`, `proofs/ProvableZdr/Ladder.lean`, `proofs/ProvableZdr/Ladder/` and `proofs/Standards/` (P-256, HKDF and AES-GCM, written from the published standards).
- **The cryptography.** HPKE (P-256, HKDF-SHA256) and AES-128-GCM must be secure, and the enclave's random numbers must be unpredictable. The proofs show that the gateway computes these functions as the standards define them, not that they are hard to break.
- **The x86 semantics.** The instruction decoder and semantics in [lean-x86](https://github.com/intrinsic-technologies/lean-x86) v0.0.4 must match the x86 ISA.
- **The Linux user-space semantics.** The Linux 6.18 semantics in [lean-linux-user](https://github.com/intrinsic-technologies/lean-linux-user) v0.0.4 (system calls, the program loader, processes, vsock and the NSM device) must match Linux 6.18.57, and the enclave must boot as those semantics assume.

## Build and run

Building the inference demo requires Docker (`linux/amd64`), Rust 1.98.1, Python 3, `bash`, `curl`, `git`, `tar` with `xz`, `sha256sum`, GNU binutils and a C compiler.

```sh
# 1. Rebuild the engine and the gateway from source, and check that they match the binaries
#    in proofs/program/, which are the exact bytes the proofs are about. The image packs
#    those committed binaries, so this step shows that they come from this source.
engine-llama2c/build.sh                         # unmodified runq.c from llama2.c, built with musl
cmp build/llama2c/runq proofs/program/runq.elf  # identical, byte for byte
gateway/build-gate.sh                           # the gateway, built from gateway/ with Rust
# The gateway matches proofs/program/zdr-gate.elf in every loaded segment (compare the PT_LOAD
# segments of the two files); only its unloaded string table differs.

# 2. Build the enclave image: the Linux 6.18.57 kernel with the gateway (as /init), the engine
#    and the tokenizer built into it. First fetch the kernel source and check its pinned hash.
#    256 is the minor device number of /dev/nsm.
mkdir -p build/image/src
curl -fL -o build/image/src/linux-6.18.57.tar.xz \
  https://cdn.kernel.org/pub/linux/kernel/v6.x/linux-6.18.57.tar.xz
echo '5bd9acdc82ec5efc3790ae840e5aaa40dfde7efff261cf6dde902dc570acf98c  build/image/src/linux-6.18.57.tar.xz' | sha256sum -c
tar -xf build/image/src/linux-6.18.57.tar.xz -C build/image/src
image/build.sh gate 256                         # writes build/image/gate/gate.eif

# 3. Build the client for your machine, and the relay for the parent instance (a static
#    binary: run rustup target add x86_64-unknown-linux-musl first).
(cd client && cargo build --locked --release)
(cd host/zdr-relay && cargo build --release --locked --target x86_64-unknown-linux-musl)

# 4. On your machine: encrypt the model weights. The provider stores the sealed files (STORE);
#    the credential that unlocks them stays with you.
zdr-client seal-weights CHECKPOINT STORE NEW_CREDENTIAL

# 5. On the parent instance (an m7a.2xlarge launched with host/launch-parent.sh, holding
#    gate.eif, zdr-relay and STORE): start the relay, then the enclave. Never pass
#    --debug-mode: it zeroes the PCRs, so the client refuses the enclave.
./zdr-relay gate 127.0.0.1:8080 STORE --cid 16 nitro-cli terminate-enclave --all &
nitro-cli run-enclave --eif-path gate.eif --cpu-count 2 --memory 10752 --enclave-cid 16

# 6. On your machine, through a tunnel to the relay: the client checks the enclave's
#    attestation against the signed PCR record, sends the sealed weights key, then sends one
#    sealed request per SYS_FILE USER_FILE NEW_FRAME triple and prints each answer.
zdr-client session http://127.0.0.1:8080 AUDITOR_KEY SIGNED_RECORD CREDENTIAL SYS_FILE USER_FILE NEW_FRAME
```

**Verify the enclave image.** When the enclave starts, AWS Nitro hashes the image it boots into three values, PCR0, PCR1 and PCR2. The enclave cannot change them, and AWS signs them into every attestation document. Before sending any secret, `zdr-client` checks that the document chains to AWS's Nitro root, carries the client's fresh nonce and is recent. It also checks that the document's PCRs equal a record signed by an auditor. The auditor is whoever you trust to have rebuilt the image and checked the proofs, including yourself. Get `zdr-client`, the signed record and the auditor's Ed25519 public key from the auditor, never from the provider. When built on Ubuntu 24.04 with gcc 13.3.0 and GNU ld 2.42 (the kernel toolchain pinned in `PINS.toml`), the image you rebuilt in step 2 should have these PCRs:

| PCR | Value |
|---|---|
| PCR0 | `8f84fbadb31585e8dc5b7009946ab1ea665eeafb86508409e8b66be0ddf7aa94dba47453f6ea5e8faa1eb6fa2ac73443` |
| PCR1 | `8f84fbadb31585e8dc5b7009946ab1ea665eeafb86508409e8b66be0ddf7aa94dba47453f6ea5e8faa1eb6fa2ac73443` |
| PCR2 | `21b9efbc184807662e966d34f390821309eeac6802309798826296bf3e8bec7c10edb30948c90ba67310f7b964fc500a` |

PCR0 covers the whole image, consisting of the kernel (with the gateway, the engine and the tokenizer built in), the kernel command line and a 16-byte marker ramdisk. PCR1 covers the kernel, its command line and the first ramdisk. Here the first ramdisk is the only one, so those make up the whole image and PCR1 equals PCR0. PCR2 covers any further ramdisks, and this image has none.

The PCRs bind the image to the proofs through the three files packed into it. The image build script, `image/build.sh`, refuses to build if any of them differs from these hashes:

| File | SHA-256 |
|---|---|
| `proofs/program/zdr-gate.elf` | `70e874cbb93e2cf933db5d0b169c7b1fb1bbb4afe1ae4bb6fa87850f3654346f` |
| `proofs/program/runq.elf` | `28259211e3d962239f41167df11613b8f184d39a1d458b6d32f0dfa5c4ff3cd4` |
| `third_party/llama2.c/tokenizer.bin` | `50a52ef822ee9e83de5ce9d0be0a025a773d019437f58b5ff9dcafb063ece361` |

## Check the proofs

The build script, `proofs/build.sh`, builds every proof and checks that `zdr` and `faithful` depend only on `propext`, `Quot.sound` and `Classical.choice`. The statement check, `proofs/check-statements.sh`, then runs Lean's comparator on an export of the proofs against the challenge `proofs/check/GateChallenge.lean`, which imports only `Statements.lean`:

```lean
theorem ProvableZdr.Gate.Proof.ZdrInstance.zdr : ProvableZdr.Spec.Gate.zdr := sorry
theorem ProvableZdr.Gate.Proof.FaithfulInstance.faithful : ProvableZdr.Spec.Gate.faithful := sorry
```

The comparator checks that both proved theorems state exactly the challenge's statements and that their proofs use only those three axioms, then replays the whole export in Lean's kernel. Both scripts need [elan](https://github.com/leanprover/elan), `git`, `bash` and `sha256sum`.

```sh
cd proofs
./build.sh --threads 30              # build every proof; check that both theorems use only the three axioms
./check-statements.sh --threads 30   # the statement check above, then the kernel replay
```

## Repository structure

```text
.
├── README.md
├── PINS.toml        commits and versions of dependencies
├── assets/          the diagram in this README
├── proofs/          the Lean proofs, the proved binaries and the scripts that check them
├── gateway/         the gateway (zdr-gate), its crypto images and its build script
├── engine-llama2c/  the engine's build recipe
├── third_party/     llama2.c source and tokenizer, musl notice, THIRD-PARTY.md
├── image/           kernel configs, build scripts and the PCR tool for the enclave image
├── host/            the relay and the scripts for the parent instance
├── client/          zdr-client
└── tests/           cpio, relay loopback and QEMU session tests
```

**Licences and notices.** llama2.c's licence is in `third_party/llama2.c/`, `gateway/crypto/THIRD-PARTY.md` lists crypto-image crates and licences, and [Third-party code in the committed binaries](third_party/THIRD-PARTY.md) says which third-party code is in which committed file. `runq.elf` contains musl 1.2.6 ([musl's licence](third_party/musl/COPYRIGHT)), and `zdr-gate.elf` contains Rust `core` and `compiler_builtins` (MIT OR Apache-2.0).
