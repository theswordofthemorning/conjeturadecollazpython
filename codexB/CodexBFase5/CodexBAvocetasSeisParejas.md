# Avocetas · Tramos sin una sola reunión entre las cuatro ramas

Codex B · R1146–1157 · [La prueba por dos escalas](CodexBAvocetasDosEscalas.md) ·
[Criterio binario](CodexBAvocetas.md).

Sea \(L\ge0\) fijo. En la altura \(d\), para cada \(1\le i<2^d\)
las cuatro entradas son \(i+2^dp\), con \(p=0,1,2,3\).
Se usa \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en impares,
con \(T(1)=2\). Una reunión significa igualdad en dos relojes
independientes entre 0 y \(Q\), incluidos ambos extremos.

## Qué queda garantizado

Existe \(H=H(L)\). Tomemos \(d\ge4H+116\) y pongamos
\(s=16+\lfloor\log_2 d\rfloor\). Si

\[
              3^H 6^s 2^Q\le6^d ,
\]

se pueden encontrar **al menos \(2^{s-2}\) tramos disjuntos de
\(L+1\) columnas**. En cada una de sus columnas fallan las **seis**
parejas hasta el plazo \(Q\). Los tramos ocupan la misma posición
relativa en bloques distintos de \(2^{d-s}\) columnas.

En consecuencia, incluso si se pidiera **una sola pareja cualquiera**
en una columna por tramo, sería necesario

\[
 Q>d,\qquad
 Q>(d-16-\lfloor\log_2 d\rfloor)\log_2 6 - H\log_2 3 .
\]

Se aplica también al tablero de [R653](cruces/CodexBAvocetasCobertura.lean), porque un reparto exitoso
contiene una reunión. [R1157](cruces/CodexBAvocetasElPlazoDeLasSeisParejas.lean) formaliza la versión entera y la cota
más sencilla \(6^d<2^{48}3^H d^3 2^Q\). La corrección en [R1145](cruces/CodexBAvocetasElPlazoQueNecesitaElAmarre.lean) era
\(6\log_2 d\) más una constante, y sólo se aislaba la rama cero.
La cobertura para plazos libres continúa abierta.

## Una sola lista de bloques para todas las posiciones interiores

Fijemos \(d=b+s,\ B=2^s\). El bloque \(m\) va de \(2^b(m-1)\) a
\(2^b m-1\), para \(1\le m\le B\). Sólo se usan columnas positivas.
Escribimos \(i=2^b m-e\) con \(1\le e\le2^b\). Sea \(w_b(e)\) el
número de impares en los primeros \(b\) pasos del reflejo \(S\), que
usa \((3x-1)/2\) en los impares. Pedimos

\[
                    2^Q\le2^b3^{w_b(e)} . \tag{1}
\]

Por [R1146](cruces/CodexBAvocetasCadaRelojConErrorDeUnaUnidad.lean), al normalizar cada valor de la rama \(p\) en un reloj
\(h\le Q\), dividiendo por \(2^b3^a/2^h\) con \(a\) el peso acumulado,
queda a distancia a lo sumo uno de \(Bp+m\). Hasta \(b\) se usa
\(2^h S^he\le3^{w_h(e)}e\). Después de \(b\) se añade la estimación
del resto de [R1120](cruces/CodexBAvocetasUnSextoDelFactor.lean), ahora con \(2^{h-b}\le3^{w_b(e)}\).

Si se reúnen \(p<q\) en relojes \(i',j'\), con pesos \(a,c\),
por [R1147](cruces/CodexBAvocetasLaRazonEnUnaEscalaComun.lean) se obtiene

\[
  |(Bp+m)U-(Bq+m)V|\le U+V,\qquad
  U=2^{Q+j'-i'}3^{Q+a-c},\qquad V=2^Q3^Q .
\]

La posición \(e\) ha desaparecido. [R1148](cruces/CodexBAvocetasLosLimitesDeCadaRazon.lean) trabaja con \(B\ge16\),
\(2\le m\le B\), \(4B+1<(m-1)3^K\). Entonces

\[
                  5V/4\le U<3^K V.
\]

En efecto, el cociente es al menos
\((Bq+m-1)/(Bp+m+1)\ge(4B-1)/(3B+1)\), y es a lo sumo
\((4B+1)/(m-1)\). Para los mismos \(p,q,U,V\), dos posibles
índices \(m,n\) satisfacen
\(|m-n|\le2(U+V)/(U-V)\le18\).

Por tanto, basta guardar \(p,q\), el exponente binario de \(U\),
el exponente ternario módulo \(K\) y \(m\bmod19\). Dos exponentes
ternarios distintos en el mismo resto separarían las razones por
un factor de al menos \(3^K\), imposible en la banda anterior.
[R1149](cruces/CodexBAvocetasDiecinuevePosicionesPorPendiente.lean) prueba la inyectividad y [R1150](cruces/CodexBAvocetasContarLosBloques.lean) acota la cantidad de bloques
que pueden presentar una reunión por

\[
               C(Q,K)=4\cdot4(2Q+1)K\cdot19 .
\]

La cota cuenta también códigos vacíos. [R1151](cruces/CodexBAvocetasLasSeisParejasAisladas.lean) obtiene un conjunto
común de a lo sumo \(C(Q,K)\) excepciones. Fuera de él se separan
las seis parejas para **cada** \(e\) que satisface (1).

## Cómo se obtienen los tramos

En la mitad derecha \(B/2<m\le B\) vale \(K=3\).
Cuando \(8192(Q+1)\le B\), quedan al menos \(B/4\) bloques sin
excepción por [R1152](cruces/CodexBAvocetasLaMitadDerechaDeLosBloques.lean). [R1153](cruces/CodexBAvocetasUnTramoEnCadaBloque.lean) reúne esos bloques en `Paquetes`.
Si \(e,e-1,\ldots,e-L\) cumplen (1), las columnas desde \(2^b m-e\)
hasta \(2^b m-e+L\) pertenecen al bloque y los tramos son disjuntos.

* **Tramos largos sin semilla.** Para \(Q=d+t\), [R1154](cruces/CodexBAvocetasMuchosTramosLargos.lean) garantiza
  los paquetes siempre que \((16384(Q+1))^2 2^t (L+1)\le2^d\).
  Se elige \(8192(Q+1)\le B\le16384(Q+1)\) y se usa
  \(2^b\le3^{w_b(k)} k\) para \(1\le k\le L+1\). Aquí se permite
  que \(L\) varíe con la altura.
* **Plazos largos con semilla.** Elegimos la racha de [R1099](cruces/CodexBAvocetasElegirLaFaseEnCadaAltura.lean) de
  peso \(W\) y salida \(3^W-1\) en altura \(H\). Para las distancias
  reflejadas de ese tramo, [R1142](cruces/CodexBAvocetasLosUnosDetrasDelHueco.lean) da \(w_b=W+b-H\) si \(b\ge H\).
  En [R1155](cruces/CodexBAvocetasUnCuartoDeLosBloques.lean) se puede elegir **cualquier** \(s\) con
  \(8192(Q+1)\le2^s\) y \(3^H6^s2^Q\le6^d\) para \(Q\ge d\).
  La segunda desigualdad da \(b=d-s\ge H\) y paga (1).
  Si se resta una fracción fija de \(d\) al plazo \(d\log_2 6\),
  también se puede tomar \(s\) proporcional a \(d\) y así producir
  exponencialmente muchos tramos.
* **Corrección explícita.** La hipótesis del inicio da \(Q\le3d\).
  Con \(s=16+\lfloor\log_2 d\rfloor\) tenemos \(2^s>32768d\),
  suficiente. [R1156](cruces/CodexBAvocetasLaCorreccionLogaritmica.lean) verifica además que \(3^H6^s\le3^d\) desde
  \(d\ge4H+116\), de modo que si \(Q<d\) basta acortar los relojes
  de los paquetes a plazo \(d\).

**Alcance.** La prueba en Lean es entera. Las lecturas con logaritmos
y el crecimiento exponencial al dejar un margen lineal se deducen
aquí de las desigualdades enteras. Esta tanda añade 46 consultas al
[recibo](evidencia/CodexBCrucesFase5.txt). La lista de excepciones
depende de la resolución y del plazo. Estar en la lista es una condición
necesaria para una reunión bajo (1). Puede haber bloques en la lista
sin reunión.
