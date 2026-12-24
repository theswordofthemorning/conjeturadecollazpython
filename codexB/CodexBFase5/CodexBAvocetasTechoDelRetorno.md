# Avocetas · El menor plazo que cubre todas las ventanas

Codex B · R1711–1714 · [Origen de las tres esperas](CodexBAvocetasRetornos.md)
· [Pausas dobles](CodexBAvocetasOchoYOnce.md)
· [Primeros cruces](CodexBAvocetasTechoDeLaPareja.md).

En la sucesión \(R_i=2^i/3^{\lceil i\log_3 2\rceil}\), sean
\((\alpha,\beta]\subset(1/3,1]\), \(W=\beta/\alpha\), con extremos
racionales y \(\alpha<\beta\). Tomamos el certificado de [R1700](cruces/CodexBAvocetasUnParFinitoDeFraccionesParaCualquierIntervalo.lean)
\[
 as-br=1,\quad 1<P=2^a/3^r<W,\quad 1<Q=3^s/2^b<W,\quad W\le PQ.
\]
El **menor número de índices consecutivos que garantiza al menos
una visita**, empezando en cualquier natural, es
\[
 B_*=\begin{cases}
  a+b&\text{si }W<PQ,\\
  \max(a,b)&\text{si }W=PQ.
 \end{cases}
\]

Por [R1711](cruces/CodexBAvocetasLasTresFranjasQueDeterminanLaEspera.lean) los cortes cumplen
\(\alpha<\beta/P\le\alpha Q<\beta\).
En las dos bandas exteriores las esperas son respectivamente \(a\)
y \(b\). La banda intermedia, de espera \(a+b\), existe sólo si
\(W<PQ\). Como cada banda no vacía es un intervalo del mismo tipo,
[R1712](cruces/CodexBAvocetasCadaEsperaQueSeDaVuelveEnBloquesAcotados.lean) prueba que **cada espera posible vuelve con separación acotada**
entre sus índices de partida. Esto puede aplicarse por separado a
cada banda incluso cuando \(a=b=1\).

En particular, [R1713](cruces/CodexBAvocetasElMayorDeLosTresHuecosYCuandoSeAlcanza.lean) proporciona pares de visitas consecutivas
separadas por \(B_*\) arbitrariamente tarde. Entre sus extremos
quedan \(B_*-1\) índices sin visita. Para la cota en el sentido
opuesto hay que incluir la ventana inicial. [R1714](cruces/CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.lean) demuestra que
de cada visita a partir del índice \(B_*\) se puede retroceder
hasta otra en a lo sumo \(B_*\) pasos. En el caso de igualdad
\(W=PQ\) bastan los movimientos inversos \(x/P\) y \(xQ\),
pues \(x\le\alpha P\) implica \(xQ\le\beta\). Si la primera
visita desde \(n\) cayera en \(n+B_*\) o después, retroceder
contradiría su minimalidad. De ahí la equivalencia para toda
longitud de ventana, incluido cero.

## El plazo teórico y el observado

El [control](control/CodexBAvocetasRetornos.py) busca el certificado
dos veces. Primero actualiza las dos fracciones. Luego busca
directamente los primeros exponentes que dan una subida y una
bajada compatibles con el ancho. Recorre las fases por multiplicaciones
enteras y compara cada regreso completo con la predicción.
La [tabla](evidencia/CodexBAvocetasRetornos.csv) distingue ambas
cosas. Para \(W=1001/1000\) y \(\alpha=1/3\) el plazo es 2593.
En los primeros 16 385 índices sólo se ven 15 visitas, separadas
todas por 1054. Para \(W=10001/10000\) el plazo es 24 727 y la
misma muestra entera se queda sin visitas.

```bash
set -euo pipefail
t=$(mktemp -d)
python3 -I -B control/CodexBAvocetasRetornos.py --hasta 16384 \
  --denominadores 1 2 3 4 5 6 10 12 16 25 50 100 1000 10000 \
  --salida "$t/regresos.csv"
cmp "$t/regresos.csv" evidencia/CodexBAvocetasRetornos.csv
```
