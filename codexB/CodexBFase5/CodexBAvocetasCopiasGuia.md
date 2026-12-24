# Avocetas · Cuándo vuelve completo el principio de la guía

Codex B · R1729–1734 · [Los regresos de las fases](CodexBAvocetasRetornos.md)
· [Los representantes pequeños](CodexBAvocetasOrigenesPequenos.md)
· [Cómputo independiente](evidencia/CodexBAvocetasCopiasGuia.csv).

En el atajo, la guía de pesos mínimos tiene en la posición \(j\)
la paridad \(m_{j+1}-m_j\), donde \(m_j=\lceil j\log_3 2\rceil\).
Sea \(d\ge1\). Se pide que los \(d\) primeros dígitos se repitan
desde la posición \(i\), es decir, que
\(m_{i+j}=m_i+m_j\) para \(0\le j\le d\).
El índice cero también se cuenta.

**Un certificado de cuatro enteros da el menor plazo que
garantiza otra copia y los dos saltos posibles hasta ella.**
Tomar \(a,r,b,s\) con
\[
 0<b<a,\quad as=br+1,\quad P=2^a/3^r>1,\quad Q=3^s/2^b>1,\qquad
 a-b\le d<a.
\]
Para \(R_i=2^i/3^{m_i}\) la copia empieza en \(i\) si y sólo si
\(R_i>1/(PQ)\). Desde una copia se avanza \(a\) si \(P R_i\le1\)
y \(b\) en el otro caso. **El plazo óptimo es \(a\)**. Todo tramo
de \(a\) posiciones incluye un inicio válido y en ocasiones quedan
\(a-1\) posiciones sin inicio. Los dos saltos vuelven en ventanas
de largo acotado.

| Dígitos \(d\) del prefijo | \(a\) | \(r\) | \(b\) | \(s\) |
|---:|---:|---:|---:|---:|
| 1 | 2 | 1 | 1 | 1 |
| 2–4 | 5 | 3 | 3 | 2 |
| 27–45 | 46 | 29 | 19 | 12 |
| 46–64 | 65 | 41 | 19 | 12 |
| 485–1538 | 1539 | 971 | 1054 | 665 |

Para \(d=584\), entre 0 y 16 384 sólo se observan 16 copias y
los 15 saltos miden 1054. El mayor plazo de 1539 sólo aparece
más adelante. Tomar la mayor espera observada como techo habría
dado un resultado incorrecto.

## Por qué basta un solo corte

1. [R1729](cruces/CodexBAvocetasCuandoSeRepiteTodoElPrincipioDeLaPalabraMinima.lean) traduce la copia en \(R_{i+j}\le R_i\) para
   \(0\le j\le d\). Se usa la subaditividad de los pesos.
2. [R1730](cruces/CodexBAvocetasElSiguientePasoQueCambiaLaFraccionInferior.lean) parte de las [dos fracciones](CodexBAvocetasDosFracciones.md)
   de [R1415](cruces/CodexBAvocetasUnCertificadoCortoParaCadaAltura.lean) para la altura \(d\) y aplica la mediante hasta que
   cambie la fracción inferior. El proceso termina. Mientras sólo
   cambia la superior, \(P>1\) queda fijo y se divide \(Q\) por
   \(P\) cada vez. El denominador inferior anterior es \(a-b\).
3. Por [R1731](cruces/CodexBAvocetasLaFranjaParaCopiarUnPrefijo.lean), \(PQ\le3\) y la pareja certifica los regresos al
   intervalo \((1/(PQ),1]\). Si se parte dentro, un aumento antes
   de \(a\) pasos daría otra visita en sentido ascendente demasiado
   pronto por [R1703](cruces/CodexBAvocetasQuePuedePasarAntesDeDarLosDosPasos.lean).
4. Si se parte fuera, el paso \(a-b\) con peso \(r-s\) multiplica
   \(R_i\) por \(PQ\), todavía dentro de \((1/3,1]\). Como \(a-b\le d\),
   ya se ha visto un aumento, por [R1732](cruces/CodexBAvocetasUnSoloIndicePermiteDescartarLaCopia.lean).
5. [R1733](cruces/CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto.lean) demuestra la equivalencia, la optimalidad y la unicidad del
   mayor plazo. [R1734](cruces/CodexBAvocetasDosPlazosParaVolverACopiarTodaLaPalabra.lean) da el siguiente índice y la repetición de
   las dos esperas. El [criterio de retorno](CodexBAvocetasTechoDelRetorno.md)
   tiene la banda central vacía.

## Control

El [programa](control/CodexBAvocetasCopiasGuia.py) contrasta cada
posición con el largo de prefijo coincidente en el texto literal de
paridades, obtenido con el algoritmo Z. Revisa también por cortes
directos el inicio y el extremo final de la muestra. Las dos últimas
columnas dan tamaños de bloque para \(L=d-1\) en la aplicación al
precio de las excepciones.

```bash
set -euo pipefail
t=$(mktemp -d)
python3 -I -B control/CodexBAvocetasCopiasGuia.py --hasta 16384 \
  --largos 1 2 3 4 5 7 8 16 26 27 36 45 46 47 64 65 84 148 149 220 \
    584 665 1054 2456 4096 --salida "$t/copias.csv"
cmp "$t/copias.csv" evidencia/CodexBAvocetasCopiasGuia.csv
```
