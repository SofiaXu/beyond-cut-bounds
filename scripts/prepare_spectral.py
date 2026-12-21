"""Assemble the pinned OAI sources used by the book certificate under .lake/."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory


REV = "d8a83e95f2784780115951f4e26343f0de305676"
URL = "https://github.com/openai/math.git"
VENDOR = Path("vendor/openai-math")
DEST = Path(".lake/openai-math")


def checksums(filename):
    for line in Path(filename).read_text().splitlines():
        digest, path = line.split("  ", 1)
        yield Path(path), digest


def verify(path, digest):
    if not path.is_file():
        raise SystemExit(f"Expected a regular file at {path}.")
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"SHA-256 mismatch: {path}. Preserved the existing file.")


def from_archive(archive, files, stage):
    """Read regular members directly. Never extract paths supplied by the archive."""
    names = {f"math-{REV}/lean/{p}": p for p in files}
    with tarfile.open(archive, "r|*") as src:
        for member in src:
            if member.isfile() and member.name in names:
                path = stage / names.pop(member.name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(src.extractfile(member).read())
                if not names:
                    return
    raise SystemExit(f"Missing archive member: {next(iter(names))}")


def from_git(files, stage):
    """Fetch the pinned tree and batch the missing blobs, without a full checkout."""
    repo = stage / "git"

    def git(*args, **kwargs):
        return subprocess.check_output(["git", "-C", str(repo), *args], **kwargs)

    repo.mkdir()
    git("init", "--quiet")
    git("remote", "add", "origin", URL)
    git("fetch", "--quiet", "--depth=1", "--no-tags", "--filter=blob:none", "origin", REV)
    ids = {}
    for entry in git("ls-tree", "-r", f"{REV}:lean", "--", "OAI").splitlines():
        meta, name = entry.split(b"\t", 1)
        if name.decode() in files:
            ids[name.decode()] = meta.split()[2]
    # Fetching a missing object one at a time is prohibitively expensive here.
    absent = files.keys() - ids.keys()
    if absent:
        raise SystemExit(f"Missing from {REV}: {min(absent)}")
    wanted = b"".join(ids[p] + b"\n" for p in files)
    git("fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--filter=blob:none",
        "origin", "--stdin", input=wanted)
    data = git("cat-file", "--batch", input=wanted)
    pos = 0
    for name in files:
        end = data.index(b"\n", pos)
        oid, kind, size = data[pos:end].split()
        if oid != ids[name] or kind != b"blob":
            raise SystemExit(f"Unexpected git object for {name}")
        path = stage / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data[end + 1:end + 1 + int(size)])
        pos = end + 2 + int(size)


def main():
    # Keep local vendored files authoritative. Check both trees before installing.
    links = {}
    for name, digest in checksums("vendor/SHA256SUMS"):
        src = Path("vendor") / name
        verify(src, digest)
        if src == VENDOR / "LICENSE" or src.is_relative_to(VENDOR / "OAI"):
            links[src.relative_to(VENDOR)] = src
    missing = {}
    for name, digest in checksums("vendor/SPECTRAL_SHA256SUMS"):
        path = DEST / name
        if path.exists() or path.is_symlink():
            verify(path, digest)
        else:
            missing[str(name)] = digest
    for name, src in links.items():
        path = DEST / name
        if (path.exists() or path.is_symlink()) and path.resolve() != src.resolve():
            raise SystemExit(f"Unexpected source at {path}. Preserved the existing file.")
    DEST.mkdir(parents=True, exist_ok=True)
    if missing:
        with TemporaryDirectory(dir=DEST.parent) as tmp:
            stage = Path(tmp)
            if archive := os.environ.get("NATG_MATH_ARCHIVE"):
                from_archive(archive, missing, stage)
            else:
                from_git(missing, stage)
            for name, digest in missing.items():
                verify(stage / name, digest)
            for name in missing:
                path = DEST / name
                path.parent.mkdir(parents=True, exist_ok=True)
                os.link(stage / name, path)
    for name, src in links.items():
        path = DEST / name
        if not path.is_symlink():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.symlink_to(os.path.relpath(src, path.parent))


if __name__ == "__main__":
    main()
