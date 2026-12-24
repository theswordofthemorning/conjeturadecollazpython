# Avocetas · Cuáles de las ocho listas de seis vuelven

Codex B · [Censo de 26 bits](CodexBAvocetasCensoDeEsquinas.md)
· [Prueba de repetición](CodexBAvocetasPruebaDeRepeticion.md)
· [Bases y pasos enteros](evidencia/CodexBAvocetasRepeticion.csv).

Las ocho listas de seis esquinas se vieron una sola vez cada una en
\(2\le n\le67\,108\,864\). Se usó [R1566](cruces/CodexBAvocetasDosExtremosDeUnaListaQueSeRepite.lean) para descartar y [R1570](cruces/CodexBAvocetasLaPruebaFinitaDeCualquierOrigen.lean)
para certificar la repetición sobre toda una progresión. Son cálculos
exactos en Python que aplican las implicaciones formales. Las bases
numéricas grandes no se han verificado en el núcleo de Lean.

| Origen observado | Primera esquina | ¿Una progresión entera con esa lista? | ¿Puede empezar ahí? |
|---:|---:|---|---|
| 12 852 703 | (0,9) | Sí | Sí |
| 26 506 495 | (10,8) | Imposible | Imposible |
| 34 179 391 | (0,28) | Sí | Sí |
| 39 072 879 | (6,20) | Imposible | Imposible |
| 41 724 799 | (1,12) | Sí | No |
| 56 743 167 | (1,15) | Sí | Sí |
| 57 960 703 | (0,28) | Sí | Sí |
| 64 064 383 | (1,10) | Sí | No |

En las filas con fecha propia inicial 10 y 6 basta [R1556](cruces/CodexBAvocetasLaHoraComunDelSocioEnElPrimerPaso.lean) para
impedir la progresión infinita. El resultado no acota el número
de veces que pueden volver a aparecer. En las dos filas que
requieren cambiar de base, el origen observado es congruente con
1 módulo tres. Una progresión completa que empiece en fecha propia
1 necesita múltiplos de tres. El archivo guarda bases alternativas
y el paso suficiente \(6^H\). En las filas imposibles los ceros
son indicadores de ausencia de certificado.

## Cómo se calcularon los certificados

Para un destino positivo \(y\), sus preimágenes por el atajo son
\(2y\) y, cuando \(y\equiv2\bmod3\), \((2y-1)/3\). Se invierten
las ramas hasta el presupuesto vigente del socio. Si quedan
\(r\) pasos posibles y \(2^r(y+1)>3^r n\), ni siquiera la subida
máxima desde un menor puede alcanzar el valor actual. También se
detiene una rama al ver un múltiplo de tres mayor o igual al origen.

Cada nueva esquina obliga a disminuir estrictamente el presupuesto
del socio. Para las bases que cumplen los dos requisitos de extremos
basta calcular hasta \(D\) en el primer reloj y \(K\) en el segundo,
con \(D\) la fecha del descenso y \(K\) la hora del primer socio,
por [R1567](cruces/CodexBAvocetasReconocerUnaListaEntreDosExtremos.lean). Se repitió la lectura en los índices 0, 1, 2 y 31.
La garantía para todos procede de la prueba del período.

Para encontrar nuevas bases se ensayan restos binarios \(r<2^K\)
del socio, con \(w\) pasos impares y \(y=T^K r\). La igualdad
en la primera fecha propia de un origen impar requiere
\(3n+1\equiv2y\bmod 3^w\). Se eligen candidatos que conservan
los bits bajos del origen, imponiendo además \(3\mid n\).
Se comprueba por inversión el rectángulo entero en cada candidato
aceptado. Agotar ese buscador sin éxito dejaría la pregunta abierta.

## Control de la construcción de muchas esquinas

Se eligieron \(R=96,E=57,K=4\) y las alturas con presupuestos
\((e,k)=(54,4),(56,1),(57,0)\). Para los primeros 21 factores
\(b=19787838844967240833+11673330234144325632q\), se calculó en
\(n=2^{96}b-1\) el [rectángulo de 153 por 36](evidencia/CodexBAvocetasEjemplo153.txt).
Sus esquinas fueron siempre \((150,4),(152,1),(153,0)\). Una segunda
inversión sin la poda de altura dio las mismas respuestas. [R1552](cruces/CodexBAvocetasUnaEsquinaEnCadaBajadaElegida.lean)
garantiza las tres fechas propias para toda la progresión. Podría
haber más esquinas con presupuestos del socio superiores a 36.

## Reproducción desde la fase 5

El [programa](control/CodexBAvocetasRepeticion.py) contrasta además
los cuadrados de lado 36 por iteración directa de todos los socios
en \(2\le n\le4096\).

```bash
set -euo pipefail
t=$(mktemp -d)
python3 -I -B control/CodexBAvocetasRepeticion.py \
  --seis evidencia/CodexBAvocetasSeisEsquinas.csv --salida "$t/ocho.csv" \
  --control 4096 --cantidad 21 --reloj 36 >"$t/ejemplo.txt"
cmp "$t/ocho.csv" evidencia/CodexBAvocetasRepeticion.csv
cmp "$t/ejemplo.txt" evidencia/CodexBAvocetasEjemplo153.txt
```
