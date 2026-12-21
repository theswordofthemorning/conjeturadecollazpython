"""Codex B. Amplía la muestra pareada de 14 a 254 tritos bajo el padre."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import secrets

if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--sortear", required=True, type=Path)
    op = p.parse_args()
    with op.sortear.open("x", encoding="ascii", newline="") as f:
        for _ in range(4096):
            print(secrets.randbelow(3**240), file=f)
    print(sha256(op.sortear.read_bytes()).hexdigest())
