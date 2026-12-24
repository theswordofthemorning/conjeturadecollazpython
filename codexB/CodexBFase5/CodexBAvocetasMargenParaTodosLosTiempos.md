# Avocetas · Una cota de error que sirve para todas las fechas

Codex B · R1516–1521 · [Ganadores sin plazo](CodexBAvocetasGanadoresSinPlazo.md).

Usamos el atajo \(T\). Para \(1\le n<N\), \(G_d(n)\) significa
que ningún \(x<n\) llega jamás a \(T^d n\). Fijamos \(H\ge0\) y
definimos dos preguntas finitas
\[
 E_{d,H}(n)=\big[\forall x<n,\ \forall k\le H,\ T^k x\ne T^d n\big],
 \qquad P_H(n,d)=[d<H]\land E_{d,H}(n).
\]
Ambos relojes empiezan en cero. La respuesta \(P_H\) vale falso
después de terminar la tabla. El conjunto \(X=T^H[0,N)\) es la
imagen de todos los naturales menores que \(N\), incluido el cero.

**Cota simultánea.** Para todo \(N,H\)
\[
 \boxed{\#\{1\le n<N:\exists d\ge0,\ P_H(n,d)\ne G_d(n)\}
       \ \le\ (2H+1)|X|.}
\]
Se compara de una vez la lista infinita de cada origen. El miembro
derecho se calcula en tiempo finito. Puede ser mayor que el tamaño
de la muestra para cortes pequeños.

## El truco para los socios que llegan tarde

Si \(d\le H\) y \(E_{d,H}(n)\) vale pero \(G_d(n)\) falla, un
\(x<n\) visita \(y=T^d n\) después de \(H\). Pasó por \(T^H x\in X\).
Esto coloca \(y\) en el futuro de \(X\) aunque nunca hayamos calculado
su hora de llegada. Además \(T^{H-d}y=T^H n\in X\). Estos destinos
son distintos para orígenes distintos, pues dos con el mismo destino
se servirían de socio en plazo. Por [R1486](cruces/CodexBAvocetasCuantoPuedeCubrirUnaFamilia.lean), con \(h=H-d\),
\[
  \#\{1\le n<N:E_{d,H}(n)\land\neg G_d(n)\}\le(H-d+1)|X|
\]
([R1516](cruces/CodexBAvocetasLaFechaDelSocioSePuedeCortar.lean) y [R1517](cruces/CodexBAvocetasLaCotaDeTodasLasLlegadasTardias.lean)).

## Cómo se evita sumar un error por fecha

Incluimos en el conjunto de riesgo cualquier origen con un falso
ganador \(E_{d,H}\) para \(d<H\) y también todos los que pasan
\(E_{H,H}\). Fuera de ese conjunto, los primeros \(H\) bits son
correctos. El de la fecha \(H\) y los posteriores son falsos porque
la derrota real persiste ([R1518](cruces/CodexBAvocetasLosOrigenesQueCambianAlgunaRespuesta.lean)).

De cada origen en riesgo tomamos **un** destino \(y=T^d n\) que
motive su inclusión, con \(d\le H\). Aunque las fechas difieran,
dos orígenes no aportan el mismo destino. El menor sería un socio
en plazo para el mayor. Cada destino procede de \(X\), por el
argumento anterior o por pertenecer ya a \(X\) si \(d=H\) ([R1519](cruces/CodexBAvocetasUnDestinoPorCadaPerfilEnRiesgo.lean)).
Para el conjunto \(Z\) de esos destinos
\[
 T^H Z\subseteq\bigcup_{j=0}^H T^j X,\qquad
 |Z|\le |T^H Z|+H|X|\le(2H+1)|X|.
\]
La primera inclusión usa \(T^H y=T^d(T^H n)\) y la segunda
desigualdad aplica [R1486](cruces/CodexBAvocetasCuantoPuedeCubrirUnaFamilia.lean) otra vez. Esto da [R1520](cruces/CodexBAvocetasUnSoloMargenParaElPerfilCompleto.lean).

## Margen elegido de antemano

Para \(B\ge0\) entero y \(H=64(2B+19)\), basta \(N\ge2^H\) para
que la caja no supere \(N/2^B\). En efecto, [R1493](cruces/CodexBAvocetasMenosDeLaMitadEnLaImagenPosterior.lean) da
\(2^{2B+11}2|X|\le N\), y \(2H+1\le2^{B+12}\) por inducción.
[R1521](cruces/CodexBAvocetasUnCorteExplicitoParaCualquierPrecision.lean) certifica la cota en Lean.

La constante prioriza una demostración sencilla. El teorema no
identifica todos los orígenes en riesgo. Una proporción tan pequeña
como se quiera sigue admitiendo una excepción fija para siempre.
