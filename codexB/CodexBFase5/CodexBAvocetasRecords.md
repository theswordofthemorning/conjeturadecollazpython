# Avocetas · Hay exponencialmente muchos récords

Codex B · R1285–1292 · [El máximo](CodexBAvocetasPico.md)
· [La lista reducida](CodexBAvocetasAntecesores.md).

Sea \(D=2^d\). Aplicamos \(T(x)=x/2\) en pares y \((3x+1)/2\)
en impares. Una firma es el par \((w,y)\) de número de entradas
impares y salida \(y=T^di\) con \(0\le i<D\), sin detenerse en 1.
Se cuenta una firma una sola vez, aunque aparezca en varias alturas
o tenga varias copias.

Hasta altura \(d\), escribamos \(R_d\) para el número de firmas
de peso positivo cuyo máximo \(P\) en la primera altura es \(3^w\),
\(N_d\) para el número de preguntas de la lista reducida y \(Q_d\)
para el de la lista original. Para todo \(d\ge4\),
\[
 2^{\lfloor d/4\rfloor}\le R_d\le N_d\le Q_d\le3\cdot2^{19d/20}.
\]
Se certifican los conjuntos e inclusiones en [R1288](cruces/CodexBAvocetasLasListasQueSeCuentan.lean), el extremo
inferior en [R1292](cruces/CodexBAvocetasUnaCotaExponencialParaLosRecords.lean) y el superior en [la lista original](CodexBAvocetasNuevas.md).
No se supone Collatz. Los récords son preguntas que sobreviven a los
filtros, incluso si sus reuniones se producen enseguida.

## Cada firma reaparece dentro de récords

1. Podemos anteponer un paso impar conservando los \(w\) tritos
   bajos. Entre \(i,i+D,i+2D\) elegimos el único \(v\) tal que
   \(2v\equiv1\bmod3\). Su preimagen impar \((2v-1)/3\) cae por
   debajo de \(2D\). La nueva salida es \(y+b3^w\), para algún
   \(b\in\{0,1,2\}\). Se puede iterar \(r\) veces ([R1285](cruces/CodexBAvocetasAnadirUnTritoSinCambiarLosAnteriores.lean)).
2. En la firma ampliada, el nivel de peso \(u<w\) es a lo sumo
   \(3^u2^{d+r-u}<3^w2^{d+r-w}\). Si \(2^{d-w+r}\le3^r\),
   ni siquiera alcanza el nivel del peso final \(w+r\), que vale
   al menos \(3^{w+r}\) ([R1286](cruces/CodexBAvocetasCuantoCuestaBorrarUnPrefijoDePesos.lean)).
3. El máximo lo da un peso \(u\ge w\). Al tomar el resto de su
   salida módulo \(3^u\) y su primera altura obtenemos un récord
   por [R1271](CodexBAvocetasPico.md). Los \(w\) tritos bajos
   siguen siendo \(y\). Basta \(r=2(d-w)\) porque \(8\le9\).
   Antes de aplicar el argumento podemos anteponer cuantos pasos
   impares queramos. Por tanto se obtienen pesos y alturas sin cota
   ([R1287](cruces/CodexBAvocetasTodoRestoAlcanzaUnRecord.lean)).

Esto da una proyección de los récords hasta \(d+2(d-w)\) que cubre
todas las salidas de peso fijo \(w>0\) en \(d\) ([R1289](cruces/CodexBAvocetasLasSalidasSeInyectanEnLosRecords.lean)). No se ha
demostrado una transferencia de la **reunión** al recortar tritos.

## Dos letras por impar

Escribamos \(S(d,w)\) para el conjunto de salidas de peso \(w\)
en altura \(d\). Una salida se conserva al duplicar el origen y
anteponer un paso par. Por otra parte, a cada palabra se le puede
añadir al final un paso impar o un paso impar seguido de uno par.
Se elige en cada paso el bit alto del origen para realizar la
paridad deseada. El primer resultado es \(2\bmod3\) y el segundo
\(1\bmod3\). Las dos operaciones son inyectivas en la salida previa
para un peso dado, por las ecuaciones afines y \(0\le y<3^w\)
([R1290](cruces/CodexBAvocetasDosLetrasQueSePuedenLeer.lean) y [R1291](cruces/CodexBAvocetasLasDosImagenesNoSeMezclan.lean)). Así,
\[
 |S(d+2,w+1)|\ge |S(d+1,w)|+|S(d,w)|\ge2|S(d,w)|.
\]
Partiendo de \((0,0)\), resulta \(|S(2n,n)|\ge2^n\). La proyección
anterior da \(R_{4n}\ge2^n\) para \(n\ge1\). Tomar \(n=\lfloor d/4\rfloor\)
concluye.

**Límite.** Una tabla de todas las firmas pendientes, con una entrada
por par literal, crece sin cota. La prueba deja abierta una lista
finita de reglas que resuelva familias enteras a la vez.
