# Avocetas · Cuántos bits del primer rival hacen falta

Codex B · [La lista de doce pasos](CodexBAvocetasPrimerRival.md)
· [El exponente de R1191](cruces/CodexBAvocetasDiecinueveVeinteavos.lean).

Para el atajo \(T\) en naturales, \(n>0\), un destino \(y\) y
\(k>0\), sea \(r=\lfloor\min(n,k)/3\rfloor\). Todo primer rival
\(x<n\) a esa hora cumple

\[
 V-r\le x\le V,\qquad
 3\cdot 2^i < 4\cdot 3^{w_i(x)} \quad(1\le i\le\min(n,k)).
\]

Aquí \(V\) lo calcula [R1841](cruces/CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio.lean) y \(w_i\) cuenta impares en las primeras
\(i\) entradas, empezando en la fecha cero. La primera desigualdad
sale de la cota de [R1841](cruces/CodexBAvocetasUnIndicePorCadaDocePasosDelPrimerSocio.lean) para \(k\le n\) y del primer paso para
\(k>n\). La segunda sale de [R1843](cruces/CodexBAvocetasCadaPrefijoDelRivalLlegaPrimero.lean). Si alguien llega antes a
\(T^i x\), puede seguir por el resto del trayecto y llegar antes a
\(y\). El prefijo es por tanto primero, cumple \(T^i x\ge n\) y

\[
 3\cdot2^i n\le3\cdot2^i T^i x
 \le3^{w_i(x)}(3x+w_i(x))<3^{w_i(x)}4n.
\]

## Recuperar un origen sin recorrer todo el intervalo

Poner \(L=1+\lfloor\log_2 r\rfloor\), con \(L=1\) si \(r=0\).
Por [R1844](cruces/CodexBAvocetasUnaSolaPosicionPorCadaFirmaDelRival.lean) se tiene \(L\le\min(n,k)\) y
\(r<2^L\le 2\max(1,r)\).
Cada resto \(u=x\bmod2^L\) propone a lo sumo un origen

\[
 V-((V+2^L-u)\bmod 2^L).
\]

Basta usar los \(u\) impares con \(2^L<4\cdot3^{w_L(u)}\).
La condición depende sólo del resto por [R1237](cruces/CodexBAvocetasElErrorDeLosPrimerosBits.lean). Es precisamente la
lista de [R1189](cruces/CodexBAvocetasElPesoDeUnaFirmaDificil.lean). En Lean, al restar en naturales un resultado negativo
se trunca en cero. Cada propuesta se contrasta con la lista corta,
el umbral y la trayectoria real.

Si \(N\) es el tamaño de la intersección antes de comprobar las
trayectorias, [R1845](cruces/CodexBAvocetasElNumeroSublinealDeRivales.lean) da simultáneamente

\[
 N\le 1+\lfloor k/12\rfloor,\qquad
 N^{20}\le3^{20}(2\max(1,r))^{19}.
\]

Se puede preparar una sola tabla de restos para todos los destinos
de igual \(L\). [R1846](cruces/CodexBAvocetasLosDosRelojesConLosPrimerosBits.lean) conserva en cada rectángulo la existencia de
reunión y todas las esquinas. A la hora cero se conserva el único
candidato \(y\). El exponente \(19/20\) acota las **trayectorias
candidatas**. No mide el tiempo de construir las tablas, el número
de bits de los enteros ni la hora de la primera reunión.
