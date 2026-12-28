"""Check the SHA-256 manifest from an extracted review package, offline."""
from hashlib import sha256
from pathlib import Path, PureWindowsPath
import re
import sys

ROOT = Path(__file__).resolve().parent.parent


def check(root=ROOT):
    root=root.resolve()
    manifest=root/'SHA256SUMS.txt'
    paths=set()
    if manifest.resolve(strict=True)!=manifest:
        raise ValueError("The manifest must be a local regular file.")
    for n,line in enumerate(manifest.read_text(encoding='utf-8-sig').splitlines(),1):
        match=re.fullmatch(r'([a-f0-9]{64})  (.+)',line)
        if match is None:
            raise ValueError(f"Malformed checksum on line {n}")
        digest,name=match.groups()
        parts=name.split('/')
        if (name=='SHA256SUMS.txt' or name.casefold() in paths or
                ':' in name or '\\' in name or PureWindowsPath(name).anchor or
                any(x in ('','.','..') or x.rstrip(' .')!=x for x in parts)):
            raise ValueError(f"Unsafe or repeated path on line {n}")
        rel=root.joinpath(*parts)
        if rel.resolve(strict=True)!=rel or not rel.is_file():
            raise ValueError(f"Expected a regular file at {name}")
        paths.add(name.casefold())
        if sha256(rel.read_bytes()).hexdigest()!=digest:
            raise ValueError(f"Checksum mismatch at {name}")
    if not paths:
        raise ValueError("Empty manifest")
    return len(paths)


if __name__=='__main__':
    try:
        total=check()
    except (OSError,ValueError) as e:
        sys.exit(str(e))
    print(f"Verified SHA-256 for {total} listed files.")
