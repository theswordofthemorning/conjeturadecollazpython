# Avocetas · Un solo adelanto en la guía

Codex B · [La rama inversa](CodexBAvocetasRamaInversa.md)
· [La comparación de relojes](CodexBAvocetasPrimerRival.md).

Usamos \(T(n)=n/2\) en pares y \(T(n)=(3n+1)/2\) en impares.
El peso \(w_i\) cuenta entradas impares antes del paso \(i\).
Una guía de largo \(d\) tiene \(w_i=m_i=\lceil i\log_3 2\rceil\)
para cada \(0\le i\le d\). El rival gana por comparación si llega al
mismo destino con pendiente \(3^{w_k}/2^k\) mayor, o si empata esa
pendiente desde un origen menor. Su reloj \(k\) puede ser distinto.

## Dos preguntas equivalentes

* ¿Existe un atajo de la rama inversa en algún horizonte?
* ¿Alguna guía admite un rival que gane por comparación en su
  destino de fecha \(d\), con reloj \(k<d\)?

[R1894](cruces/CodexBAvocetasElAtajoEquivaleAGanarAntesEnLaGuia.lean) demuestra la equivalencia. De la primera a la segunda, se
toma una fecha de fase récord por encima del horizonte más uno.
La guía realiza el extremo inverso y la ventaja de pendiente de
[R1887](cruces/CodexBAvocetasUnAtajoDeLaRamaInversaObligaAUnEncuentro.lean) es estricta.

Para la vuelta, [R1893](cruces/CodexBAvocetasUnAdelantoDeLaGuiaValeParaTodasSusCopias.lean) traslada el adelanto a cualquier otra guía
de largo suficiente, pues coinciden los restos binarios hasta \(d\).
Al tomar el rival más temprano se tiene \(0<k\le d-2\) por el
[calendario de diferencias](CodexBAvocetasHorasActivas.md).
Por [R1892](cruces/CodexBAvocetasLlevarUnaReunionHastaLaProximaFaseRecord.lean) hay una fecha \(D>d\) de fase mayor que todas las fases
positivas anteriores. Se elige desde el principio una copia de largo
\(D\) y se añaden \(D-d\) pasos comunes. La ventaja de los relojes
se conserva. El destino es un extremo de largo \(D-1\) donde gana
un rival en a lo sumo \(D-2\) pasos con pendiente superior a uno.

## El empate y las reuniones reales

[R1895](cruces/CodexBAvocetasUnPrimerRivalDeLaGuiaNoPuedeEmpatarElReloj.lean) excluye al primer rival que gane en \(k=d\). Sus prefijos
deben tener pendiente al menos uno, pues quitar un prefijo más débil
produciría un rival anterior. Por tanto sus pesos dominan los de la
guía y el peso final es el mismo. Por [R1612](cruces/CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.lean) su coste en unidades de
entrada es a lo sumo el de la guía. Llegar al mismo destino desde un
origen menor exigiría un coste estrictamente mayor.

Así [R1896](cruces/CodexBAvocetasTodaLaGuiaOUnSoloAtajo.lean) permite sustituir \(k<d\) por \(k\le d\) en la segunda
pregunta. Para las reuniones efectivas desde un menor también se
tiene la equivalencia sobre copias por encima de `borde d`, usando el
acuerdo local. El destino propio en esta afirmación es **el de
fecha \(d\)**. Un rival con reloj mayor sigue fuera de la exclusión.

[R1891](cruces/CodexBAvocetasDosConsecuenciasDeUnaSolaPreguntaInfinita.lean) recoge las consecuencias. Si ningún horizonte admite un atajo,
la [fórmula del período](CodexBAvocetasTercerBit.md) vale sin cota
sobre los relojes. Si hay uno, un solo reloj rival basta para todas
las pérdidas acotadas, con el plazo propio y el largo mínimo ajustados
a la pérdida. Las hipótesis se excluyen. No se afirma que sus
consecuencias se excluyan ni que alguna de ellas resuelva el amarre.
