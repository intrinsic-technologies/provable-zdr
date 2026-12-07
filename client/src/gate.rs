//! README.md sections 1 and 10. A session owns both directions' keys until END.
use crate::{hpke, http, verify};
use aes_gcm::{
    aead::{Aead, Payload},
    Aes128Gcm, KeyInit, Nonce,
};
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};
use zeroize::Zeroizing;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const INFO: &[u8] = b"zdr-gate/v1";
const REQ: &[u8] = b"zdr-gate/v1 req";
const REP: &[u8] = b"zdr-gate/v1 rep";
const END: &[u8] = b"zdr-gate/v1 end";
const READY: &[u8] = b"zdr-gate/v1 ready";

fn nonce(domain: u32, counter: u64) -> [u8; 12] {
    let mut n = [0; 12];
    n[..4].copy_from_slice(&domain.to_be_bytes());
    n[4..].copy_from_slice(&counter.to_be_bytes());
    n
}

fn random(buf: &mut [u8]) -> Result<()> {
    getrandom::getrandom(buf).map_err(|e| format!("getrandom: {e}").into())
}

fn private_file(path: &Path) -> io::Result<File> {
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)
}

fn seal_weights(src: &Path, store: &Path, key_path: &Path) -> Result<()> {
    let mut key = Zeroizing::new([0; 16]);
    random(&mut key[..])?;
    let cipher = Aes128Gcm::new((&*key).into());
    let mut identifier = [0; 16];
    random(&mut identifier)?;
    let id = verify::hex(&identifier);
    fs::create_dir_all(store)?;
    let stage = store.join(format!(".{id}.upload"));
    let mut input: Box<dyn Read> = if src == Path::new("-") {
        Box::new(io::stdin())
    } else {
        Box::new(File::open(src)?)
    };
    fs::create_dir(&stage)?;
    let write = (|| -> Result<()> {
        let mut buf = Zeroizing::new(vec![0; 1048576]);
        let (count, full, tail) = if cfg!(feature = "test-hooks") {
            (2, 512, 256)
        } else {
            (6829, 1048576, 672000)
        };
        for j in 0..count {
            let n = if j + 1 == count { tail } else { full };
            input.read_exact(&mut buf[..n])?;
            let chunk = cipher
                .encrypt(
                    &Nonce::from(nonce(0, j)),
                    Payload {
                        msg: &buf[..n],
                        aad: b"zdr-w/v1",
                    },
                )
                .map_err(|_| "weight seal")?;
            fs::write(stage.join(format!("{j:04}")), chunk)?;
        }
        if input.read(&mut [0])? != 0 {
            return Err("trailing weights data".into());
        }
        let mut file = private_file(key_path)?;
        let publish = (|| -> io::Result<()> {
            file.write_all(&identifier)?;
            file.write_all(&key[..])?;
            file.sync_all()?;
            fs::rename(&stage, store.join(&id))
        })();
        if publish.is_err() {
            let _ = fs::remove_file(key_path);
        }
        publish?;
        Ok(())
    })();
    if write.is_err() {
        let _ = fs::remove_dir_all(stage);
    }
    write?;
    println!("{id}");
    Ok(())
}

fn request(sys: &[u8], user: &[u8]) -> Result<[u8; 1024]> {
    let mut out = [0; 1024];
    for (field, line) in out.chunks_exact_mut(512).zip([sys, user]) {
        if line.len() > 510 {
            return Err("line exceeds 510 bytes".into());
        }
        field[..2].copy_from_slice(&(line.len() as u16).to_be_bytes());
        field[2..2 + line.len()].copy_from_slice(line);
    }
    Ok(out)
}

fn decrypt(key: &Aes128Gcm, n: [u8; 12], aad: &[u8], ct: &[u8]) -> Result<Vec<u8>> {
    key.decrypt(&Nonce::from(n), Payload { msg: ct, aad })
        .map_err(|_| "gate authentication failed".into())
}

fn envelope(key: &Aes128Gcm, domain: u32, i: u64, aad: &[u8], plaintext: &[u8]) -> Result<Vec<u8>> {
    let ct = key
        .encrypt(
            &Nonce::from(nonce(domain, i)),
            Payload {
                msg: plaintext,
                aad,
            },
        )
        .map_err(|_| "session seal")?;
    let mut body = i.to_be_bytes().to_vec();
    body.extend(ct);
    Ok(body)
}

fn decode_frame(frame: &[u8]) -> Result<(char, bool, usize)> {
    if frame.len() != 13857
        || &frame[..3] != b"ZR3"
        || !b"01NESK".contains(&frame[3])
        || frame[4] > 1
    {
        return Err("invalid ZR3 reply".into());
    }
    let n = u32::from_be_bytes(frame[5..9].try_into()?) as usize;
    // The gate builds N as "ZR3N" and zero bytes only (engine.rs, `Request::run`): the engine
    // never started, so the truncated flag and the length are 0. The padding check covers the rest.
    if frame[3] == b'N' && (frame[4] != 0 || n != 0) {
        return Err("invalid ZR3 N reply: the output is not empty".into());
    }
    if n > 13848 || (frame[4] == 1 && n != 13848) || frame[9 + n..].iter().any(|&v| v != 0) {
        return Err("invalid ZR3 output length or padding".into());
    }
    Ok((frame[3] as char, frame[4] == 1, n))
}

/// The endings of README.md section 1. `decode_frame` admits no other.
fn meaning(ending: char) -> &'static str {
    match ending {
        '0' => "exited successfully",
        '1' => "exited with status 1",
        'N' => "never started",
        'E' => "exited with a status other than 0 or 1",
        'S' => "terminated by a signal",
        'K' => "killed at the gate deadline",
        _ => unreachable!(),
    }
}

/// runq's prompts before the first answer: §5.1 gives it one system line and one user line on stdin,
/// and it does not echo them.
const CHAT_PREFIX: &[u8] = b"Enter system prompt (optional): User: Assistant: ";
/// runq's prompts that open every later turn.
const NEXT_TURN: &[u8] = b"User: Assistant: ";
/// The piece runq prints for the token Llama 2 Chat samples right after end of turn (BOS).
const BOS_PIECE: &[u8] = b"\n<s>\n";

/// The first assistant answer in runq's chat-mode output (display only; the frame stays complete).
///
/// runq never stops after one turn: at the end of an answer it prints a newline, then the piece of one
/// more token (BOS, "\n<s>\n", for Llama 2 Chat), then its next prompts. At end of stdin it asks the
/// last question again, so it keeps answering until its 512 positions run out. The first answer is the
/// text between the opening prompts and the next "User: Assistant: ", without that newline and piece.
/// Returns the answer and whether a next turn followed it. `false` means runq stopped first: the
/// 512-position budget, the deadline or the 13,848-byte output limit cut the answer off, or runq
/// ended in another way (`no_end_of_turn`). None when the output does not start with runq's chat
/// prompts (for example, the engine never started).
pub fn first_answer(out: &[u8]) -> Option<(String, bool)> {
    let rest = out.strip_prefix(CHAT_PREFIX)?;
    let (answer, ended) = match rest.windows(NEXT_TURN.len()).position(|w| w == NEXT_TURN) {
        Some(j) => {
            let turn = &rest[..j];
            (turn.strip_suffix(BOS_PIECE).unwrap_or(turn), true)
        }
        None => (rest, false),
    };
    Some((String::from_utf8_lossy(answer).trim().to_string(), ended))
}

/// Why a first answer has no end of turn (display only). The output limit comes first: whatever ended
/// the engine, the frame holds only the first 13,848 bytes of its output. Without truncation, an
/// engine that exited successfully ran out of its 512 positions, and one the gate killed ran out of
/// time. Any other ending is named as it is.
fn no_end_of_turn(ending: char, truncated: bool) -> String {
    if truncated {
        return "cut off by the 13,848-byte output limit".into();
    }
    match ending {
        '0' => "cut off by the 512-position budget".into(),
        'K' => "cut off by the gate deadline".into(),
        _ => format!("ending {ending}, {}", meaning(ending)),
    }
}

fn print_answer(label: &str, ending: char, truncated: bool, out: &[u8]) {
    match first_answer(out) {
        Some((answer, ended)) => {
            println!("{label}:");
            println!("{answer}");
            if !ended {
                println!("({label} has no end of turn: {})", no_end_of_turn(ending, truncated));
            }
        }
        None => println!("{label}: none (the output does not start with runq's chat prompts)"),
    }
}

/// Print the first answer in a saved reply frame.
fn answer(args: &[OsString]) -> Result<()> {
    let [frame] = args else {
        return Err("answer FRAME".into());
    };
    let frame = fs::read(frame)?;
    let (ending, truncated, n) = decode_frame(&frame)?;
    print_answer("answer", ending, truncated, &frame[9..9 + n]);
    Ok(())
}

fn session(args: &[OsString]) -> Result<()> {
    let [url, auditor, record, credential, prompts @ ..] = args else {
        return Err(
            "session URL AUDITOR_KEY SIGNED_RECORD CREDENTIAL [SYS_FILE USER_FILE NEW_FRAME]..."
                .into(),
        );
    };
    if prompts.len() % 3 != 0 {
        return Err("incomplete prompt triplet".into());
    }
    let url = url.to_str().ok_or("invalid URL")?;
    let auditor: [u8; 32] = fs::read(auditor)?.as_slice().try_into()?;
    let record = fs::read(record)?;
    let cred = Zeroizing::new(fs::read(credential)?);
    if cred.len() != 32 {
        return Err("invalid weights credential".into());
    }
    let id = verify::hex(&cred[..16]);
    let mut challenge = [0; 32];
    random(&mut challenge)?;
    let doc = http::gate_post(url, "session", None, &challenge)?;
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)?
        .as_millis()
        .try_into()?;
    let recipient = verify::gate_key(&doc, &challenge, now, &record, &auditor)?;
    let (enc, mut ctx) = hpke::setup_base_s(&recipient, INFO).map_err(|_| "HPKE setup")?;
    let mut load = enc.to_vec();
    load.extend(ctx.seal(&[], &cred[16..]).map_err(|_| "HPKE seal")?);
    drop(cred);
    let req = Aes128Gcm::new_from_slice(&ctx.export(REQ, 16)).unwrap();
    let rep = Aes128Gcm::new_from_slice(&ctx.export(REP, 16)).unwrap();
    drop(ctx);
    let ready = http::gate_post(url, "load", Some(&id), &load)?;
    if decrypt(&rep, [0xff; 12], READY, &ready)? != b"READY" {
        return Err("invalid READY".into());
    }
    for (i, paths) in prompts.chunks_exact(3).enumerate() {
        let i = i as u64;
        let msg = request(&fs::read(&paths[0])?, &fs::read(&paths[1])?)?;
        let reply = http::gate_post(url, "req", None, &envelope(&req, 0, i, REQ, &msg)?)?;
        if reply.len() != 13881 || reply[..8] != i.to_be_bytes() {
            return Err("invalid REP counter or length".into());
        }
        let frame = decrypt(&rep, nonce(0, i), REP, &reply[8..])?;
        let (ending, truncated, n) = decode_frame(&frame)?;
        private_file(Path::new(&paths[2]))?.write_all(&frame)?;
        let meaning = meaning(ending);
        println!("request {i} ending {ending} truncated {truncated} bytes {n} ({meaning})");
        print_answer(&format!("answer {i}"), ending, truncated, &frame[9..9 + n]);
    }
    let end = envelope(&req, 1, (prompts.len() / 3) as u64, END, b"END")?;
    if !http::gate_post(url, "end", None, &end)?.is_empty() {
        return Err("unexpected END reply".into());
    }
    Ok(())
}

/// Run with the same merged output pipe, input rendering, argv, environment and limits as §5.
/// A local failure to launch RUNQ is an error. It is never the ending `N`: that records a
/// failure in the enclave, which no local run reproduces.
fn replay(args: &[OsString]) -> Result<()> {
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::process::Command;
    use std::time::{Duration, Instant};

    let (cutoff_ms, args) = match args {
        [flag, ms, rest @ ..] if flag == "--cutoff-ms" => (
            Some(ms.to_str().ok_or("invalid cutoff")?.parse::<u64>()?),
            rest,
        ),
        _ => (None, args),
    };
    let [engine, model, tokenizer, sys, user, frame] = args else {
        return Err(
            "replay [--cutoff-ms N] RUNQ WEIGHTS TOKENIZER SYS_FILE USER_FILE FRAME".into(),
        );
    };
    // The gate executes one path. `Command` would search for a name without a slash.
    if !engine.as_encoded_bytes().contains(&b'/') {
        return Err("RUNQ must be a path that contains '/'".into());
    }
    let expected = fs::read(frame)?;
    let (ending, truncated, n) = decode_frame(&expected)?;
    if ending == 'N' {
        return Err(
            "FRAME has ending N: the engine never started in the enclave, so there is no run to replay"
                .into(),
        );
    }
    if ending == 'S' && n == 0 {
        // execve can kill the child before runq gets to write anything (§5.3).
        println!("empty reply is consistent with a loader death");
        return Ok(());
    }
    let fields = request(&fs::read(sys)?, &fs::read(user)?)?;
    let (input, mut writer) = io::pipe()?;
    for field in fields.chunks_exact(512) {
        let len = u16::from_be_bytes(field[..2].try_into()?) as usize;
        let mut line = field[2..2 + len].to_vec();
        for b in &mut line {
            if matches!(*b, 0 | b'\n') {
                *b = b' ';
            }
        }
        writer.write_all(&line)?;
        writer.write_all(b"\n")?;
    }
    drop(writer);

    let (mut output, merged) = io::pipe()?;
    let mut cmd = Command::new(engine);
    cmd.arg0("runq")
        .arg(model)
        .arg("-z")
        .arg(tokenizer)
        .args(["-m", "chat", "-t", "0", "-s", "1", "-n", "512"])
        .env_clear()
        .stdin(input)
        .stdout(merged.try_clone()?)
        .stderr(merged);
    // SAFETY: the hook calls only async-signal-safe setrlimit between fork and exec.
    unsafe {
        cmd.pre_exec(|| {
            for (resource, limit) in [
                (libc::RLIMIT_CORE, 0),
                (libc::RLIMIT_STACK, 16 << 20),
                (libc::RLIMIT_NOFILE, 5),
                (libc::RLIMIT_AS, 12 << 30),
                (libc::RLIMIT_DATA, 5 << 30),
            ] {
                let r = libc::rlimit {
                    rlim_cur: limit,
                    rlim_max: limit,
                };
                if libc::setrlimit(resource, &r) < 0 {
                    return Err(io::Error::last_os_error());
                }
            }
            Ok(())
        });
    }
    let deadline = cutoff_ms
        .map(|ms| {
            Instant::now()
                .checked_add(Duration::from_millis(ms))
                .ok_or("cutoff is too large")
        })
        .transpose()?;
    let mut child = cmd.spawn()?;
    drop(cmd);

    // Drain while runq runs, even if its output exceeds the host pipe capacity.
    // K only needs a prefix, including one more byte when truncation was recorded.
    let reader = std::thread::spawn(move || -> io::Result<Vec<u8>> {
        let mut out = Vec::new();
        if ending == 'K' {
            out.resize(n + usize::from(truncated), 0);
            output.read_exact(&mut out)?;
        } else {
            (&mut output).take(13849).read_to_end(&mut out)?;
            io::copy(&mut output, &mut io::sink())?;
        }
        Ok(out)
    });
    let mut timed_out = false;
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if (ending == 'K' && reader.is_finished()) || deadline.is_some_and(|d| Instant::now() >= d)
        {
            timed_out = ending != 'K';
            child.kill()?;
            break child.wait()?;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let mut out = reader.join().map_err(|_| "replay output reader failed")??;
    if ending == 'K' {
        if out[..n] != expected[9..9 + n] {
            return Err("native output differs within the recorded prefix".into());
        }
        println!("deadline reply matched {n} native prefix bytes");
        return Ok(());
    }
    if timed_out {
        return Err("local replay exceeded its cutoff".into());
    }
    let mut frame = vec![0; 13857];
    frame[..3].copy_from_slice(b"ZR3");
    frame[3] = match status.code() {
        Some(0) => b'0',
        Some(1) => b'1',
        Some(_) => b'E',
        None if status.signal() == Some(libc::SIGKILL) => b'K',
        None => b'S',
    };
    frame[4] = u8::from(out.len() > 13848);
    out.truncate(13848);
    frame[5..9].copy_from_slice(&(out.len() as u32).to_be_bytes());
    frame[9..9 + out.len()].copy_from_slice(&out);
    if frame != expected {
        return Err("replayed ZR3 frame differs".into());
    }
    println!("replay matched all 13857 bytes");
    Ok(())
}

pub fn cli(args: &[OsString]) -> Result<()> {
    match args[0].to_str() {
        Some("replay") => replay(&args[1..]),
        Some("session") => session(&args[1..]),
        Some("answer") => answer(&args[1..]),
        Some("seal-weights") if args.len() == 4 => {
            seal_weights(args[1].as_ref(), args[2].as_ref(), args[3].as_ref())
        }
        _ => Err("seal-weights FILE|- STORE NEW_PRIVATE_CREDENTIAL".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn first_answer_stops_at_the_next_turn() {
        // The shape of the 2026-12-01 AWS reply: two spaces before the first piece, a newline at end of
        // turn, BOS's piece, then the same question again.
        let out = b"Enter system prompt (optional): User: Assistant:   A TEE is a secure area.\n\nIt isolates code.\n\n<s>\nUser: Assistant:   A TEE is a secure area.\n\n<s>\nUser: Assistant:  A";
        assert_eq!(first_answer(out), Some(("A TEE is a secure area.\n\nIt isolates code.".into(), true)));
        // No next turn: the budget, deadline or output limit cut the answer off.
        assert_eq!(first_answer(b"Enter system prompt (optional): User: Assistant:   Paris is"), Some(("Paris is".into(), false)));
        // The synthetic weights print nothing after the prompts.
        assert_eq!(first_answer(b"Enter system prompt (optional): User: Assistant: \n"), Some((String::new(), false)));
        // Without the BOS piece, only the trailing whitespace goes.
        assert_eq!(first_answer(b"Enter system prompt (optional): User: Assistant:  Yes.\nUser: Assistant: "), Some(("Yes.".into(), true)));
        // Not runq's chat output (never started, or a loader death).
        assert_eq!(first_answer(b""), None);
        assert_eq!(first_answer(b"Assistant: hi"), None);
    }

    #[test]
    fn no_end_of_turn_names_what_ended_the_answer() {
        assert_eq!(no_end_of_turn('0', false), "cut off by the 512-position budget");
        assert_eq!(no_end_of_turn('K', false), "cut off by the gate deadline");
        assert_eq!(no_end_of_turn('1', false), "ending 1, exited with status 1");
        assert_eq!(no_end_of_turn('E', false), "ending E, exited with a status other than 0 or 1");
        assert_eq!(no_end_of_turn('S', false), "ending S, terminated by a signal");
        // The output limit wins over every ending.
        for ending in "01ESK".chars() {
            assert_eq!(no_end_of_turn(ending, true), "cut off by the 13,848-byte output limit");
        }
    }

    #[test]
    fn zr3_ending_truncation_and_padding() {
        let mut frame = vec![0; 13857];
        frame[..3].copy_from_slice(b"ZR3");
        for ending in b"01NESK" {
            frame[3] = *ending;
            assert_eq!(decode_frame(&frame).unwrap(), (*ending as char, false, 0));
        }
        frame[4] = 1;
        assert!(decode_frame(&frame).is_err());
        frame[5..9].copy_from_slice(&13848_u32.to_be_bytes());
        assert_eq!(decode_frame(&frame).unwrap(), ('K', true, 13848));
        frame[4] = 2;
        assert!(decode_frame(&frame).is_err());
        frame[4] = 0;
        frame[3] = b'X';
        assert!(decode_frame(&frame).is_err());
        frame[3] = b'0';
        frame[5..9].copy_from_slice(&13847_u32.to_be_bytes());
        frame[13856] = 1;
        assert!(decode_frame(&frame).is_err());
    }

    /// The gate's N frame (engine.rs, `Request::run`): "ZR3N" and 13,853 zero bytes.
    fn never_started() -> Vec<u8> {
        let mut frame = vec![0; 13857];
        frame[..4].copy_from_slice(b"ZR3N");
        frame
    }

    #[test]
    fn zr3_never_started() {
        assert_eq!(decode_frame(&never_started()).unwrap(), ('N', false, 0));
        assert_eq!(meaning('N'), "never started");
        assert_eq!(meaning('E'), "exited with a status other than 0 or 1");
    }

    #[test]
    fn zr3_never_started_has_no_output() {
        // A truncated flag, alone or with a full output.
        let mut frame = never_started();
        frame[4] = 1;
        assert!(decode_frame(&frame).is_err());
        frame[5..9].copy_from_slice(&13848_u32.to_be_bytes());
        assert!(decode_frame(&frame).is_err());
        // An output of one byte, zero or not.
        let mut frame = never_started();
        frame[5..9].copy_from_slice(&1_u32.to_be_bytes());
        assert!(decode_frame(&frame).is_err());
        frame[9] = b'x';
        assert!(decode_frame(&frame).is_err());
        // A length beyond the frame.
        let mut frame = never_started();
        frame[5..9].copy_from_slice(&u32::MAX.to_be_bytes());
        assert!(decode_frame(&frame).is_err());
        // Bytes after an empty output.
        let mut frame = never_started();
        frame[9] = b'x';
        assert!(decode_frame(&frame).is_err());
        let mut frame = never_started();
        frame[13856] = 1;
        assert!(decode_frame(&frame).is_err());
        // The same frames are valid for an ending that ran.
        let mut frame = never_started();
        frame[3] = b'E';
        frame[5..9].copy_from_slice(&1_u32.to_be_bytes());
        frame[9] = b'x';
        assert_eq!(decode_frame(&frame).unwrap(), ('E', false, 1));
    }

    /// `replay RUNQ` on new SYS_FILE, USER_FILE and FRAME files.
    fn replay_with(name: &str, engine: &str, frame: &[u8]) -> Result<()> {
        let dir = std::env::temp_dir().join(format!("zdr-client-{}-{name}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let mut args: Vec<OsString> = vec!["--cutoff-ms".into(), "1000".into(), engine.into()];
        args.extend(["model".into(), "tokenizer".into()]);
        for (file, bytes) in [("sys", &b"sys"[..]), ("user", b"user"), ("frame", frame)] {
            fs::write(dir.join(file), bytes).unwrap();
            args.push(dir.join(file).into());
        }
        let result = replay(&args);
        fs::remove_dir_all(dir).unwrap();
        result
    }

    const MISSING: &str = "/nonexistent/zdr-client-test/runq";

    #[test]
    fn replay_refuses_a_never_started_frame() {
        // The refusal comes before any launch: a RUNQ that cannot be launched does not change it.
        let manifest = concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml");
        for (i, engine) in [MISSING, manifest].into_iter().enumerate() {
            let error = replay_with(&format!("n{i}"), engine, &never_started()).unwrap_err();
            assert!(
                error.to_string().starts_with("FRAME has ending N"),
                "{error}"
            );
        }
        // A malformed N frame is still a malformed frame.
        let mut frame = never_started();
        frame[4] = 1;
        let error = replay_with("n-bad", MISSING, &frame).unwrap_err();
        assert!(error.to_string().starts_with("invalid ZR3"), "{error}");
    }

    #[test]
    fn replay_fails_when_the_launch_fails() {
        // exec fails with ENOENT, then with EACCES (a file that is not executable). Neither is N.
        let mut frame = never_started();
        frame[3] = b'0';
        let manifest = concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml");
        let kinds = [io::ErrorKind::NotFound, io::ErrorKind::PermissionDenied];
        for (i, (engine, kind)) in [MISSING, manifest].into_iter().zip(kinds).enumerate() {
            let error = replay_with(&format!("launch{i}"), engine, &frame).unwrap_err();
            assert_eq!(error.downcast_ref::<io::Error>().unwrap().kind(), kind);
        }
    }

    #[test]
    fn replay_requires_a_path_to_runq() {
        let mut frame = never_started();
        frame[3] = b'0';
        // `true` is found on the default search path, and the empty name nowhere.
        for (i, engine) in ["true", ""].into_iter().enumerate() {
            let error = replay_with(&format!("bare{i}"), engine, &frame).unwrap_err();
            assert_eq!(error.to_string(), "RUNQ must be a path that contains '/'");
        }
    }
}
