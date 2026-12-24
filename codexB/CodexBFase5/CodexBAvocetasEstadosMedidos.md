# Avocetas · Una cota de memoria en el mapa de 26 bits

Codex B · Medición de [R1515](cruces/CodexBAvocetasLaMatrizDePrefijosYSufijos.lean) · [Lectores](CodexBAvocetasDosLecturas.md)
· [Tabla](evidencia/CodexBAvocetasLecturas.csv).

El atajo \(T\) divide al par entre dos y lleva al impar a
\((3n+1)/2\). Para cada \(1\le n<2^{26}\) se quiere decidir
si algún \(x<n\) visita \(T^d n\), a cualquier hora. Responder a
la pregunta contraria, \(G_d(n)\), cuesta los mismos estados.

Las siguientes son cotas inferiores de estados **por dirección**.
Cada cifra corresponde a la mejor división entre prefijo y sufijo
de las 17 ensayadas con \(5\le k\le21\). Cada fila de la tabla usa
todos los \(1\le x<2^{26-k}\) y \(0\le r<2^k\) en \(n=2^k x+r\).
El intervalo parcial basta para exigir la cota en el intervalo entero.

| Fecha | Desde arriba | \(k\) | Desde las unidades | \(k\) |
|---:|---:|---:|---:|---:|
| 1 | 140 647 | 8 | 142 239 | 19 |
| 4 | 77 400 | 9 | 79 862 | 19 |
| 16 | 28 616 | 11 | 16 059 | 20 |
| 81 | 3194 | 14 | 2471 | 19 |

En la primera fecha con \(k=8\), de 262 143 prefijos salen 140 647
respuestas distintas al variar el sufijo. Para \(k=19\), de 524 288
sufijos salen 142 239 respuestas al variar el prefijo. Se comparan
todos los bits de cada vector. Hay muchos menos ganadores a 81
pasos en el mismo intervalo. No se deduce de estas cotas un orden
de dificultad entre las fechas.

## Dos controles separados

El [primer programa](control/CodexBAvocetasEnlaces.cpp) guarda
todos los valores visitados por los orígenes estrictamente menores.
Se parte de la órbita completa del uno. En \(n\ge2\) se obtiene la
primera fecha de entrada en esa unión. Si llegase al tope sin
entrar, se abortaría el ensayo. Cada origen agrega su tramo sólo
después de medirlo. El uno recibe la marca reservada 65 535. En
\(n=0\) se deja una celda de relleno y jamás se consulta como dato.
Para \(n\ge2\), se gana sin plazo exactamente en las fechas anteriores
a la entrada, pues la unión previa está cerrada bajo \(T\).

* Hasta 67 108 864 inclusive, 106 761 410 valores distintos.
  Coinciden las 594 cuentas para \(n>1\) con el
  [censo de cierres](CodexBAvocetasCensoDeCierres.md). Se hizo
  un contraste directo hasta 20 000. Hasta 2500 se verificaron
  además tres particiones de memoria, una con UBSan, y la salida
  bloqueada al imponer 18 pasos.
* El [segundo programa](control/CodexBAvocetasLectores.py)
  cuenta las filas y las columnas mediante vectores de bits
  completos. En matrices pequeñas se confronta con tuplas
  booleanas calculadas celda por celda. La tabla incluye otros
  largos y las bases 3 y 10. Los 193 registros son mediciones
  externas. Lean certifica la implicación de distinción a cota.

## Reproducción en la carpeta de la fase 5

La tabla temporal usa enteros nativos de 16 bits. Guardarla en
el mismo equipo que ejecuta el análisis. Con Bash, C++17 y NumPy
se puede generar la tabla en un directorio temporal.

```bash
set -euo pipefail
t=$(mktemp -d)
g++ -O3 -std=c++17 -Wall -Wextra -Wconversion -Wshadow \
  control/CodexBAvocetasEnlaces.cpp -o "$t/enlaces"
"$t/enlaces" 67108864 1024 16 >"$t/visitas.bin"
lector=(python3 -I -B control/CodexBAvocetasLectores.py
  --fechas "$t/visitas.bin" --tabla evidencia/CodexBAvocetasCierres.csv)
"${lector[@]}" --serie 2 12 6 --serie 2 16 6 --serie 2 20 6 --serie 2 23 6 \
  --serie 2 26 6 --serie 3 9 4 --serie 3 12 4 --serie 3 14 4 --serie 3 16 4 \
  --serie 10 7 2 --cortes 1 2 4 8 16 32 81 --literal 20000 >"$t/a"
"${lector[@]}" --serie 2 26 5 --serie 2 26 7 --serie 2 26 8 --serie 2 26 9 \
  --serie 2 26 10 --serie 2 26 11 --serie 2 26 12 --serie 2 26 13 \
  --cortes 1 4 16 81 >"$t/b"
{ head -1 "$t/a"
  { tail -n +2 "$t/a" ; tail -n +2 "$t/b" ; } |
    LC_ALL=C sort -t, -k1,1n -k2,2n -k3,3n -k4,4n
} | cmp - evidencia/CodexBAvocetasLecturas.csv
```
