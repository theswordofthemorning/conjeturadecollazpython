"""Conserva las dos invocaciones históricas de los controles de extremos."""
import sys
from pathlib import Path

from control_extremos_visitas import comprobar, extremo, fuente, main, medir


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1] not in ("--help", "-h"):
        from control_extremos_alturas import censar, extremos

        censar(Path(sys.argv[1]))
        extremos()
    else:
        main()
