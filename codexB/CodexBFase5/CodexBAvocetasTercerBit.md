# Avocetas · El tercer bit y la fórmula completa

Codex B · [Necesidad de los bits y los tritos](CodexBAvocetasPeriodoMinimoComun.md)
· [Certificado de las horas](CodexBAvocetasDestinoSinRival.md).

Fijados \(D,K\in\mathbb N\), se quiere conservar para todo \(d\le D\)
y \(k\le K\) si algún menor se reúne con el origen en esos plazos
del atajo. El período es un incremento común de los orígenes que
preserva todas las respuestas desde algún umbral. Se distingue este
período del que podría bastar para la pregunta aislada \((D,K)\).

## Fórmula de R1881

Sean \(m_i=\lceil i\log_3 2\rceil\) y \(a(K)\) la última posición
activa hasta \(K\), contando el cero. Para hallar \(a(K)\) se
retrocede desde \(K\) hasta que \(2\cdot3^{m_i}\le3\cdot2^i\).
Por [R1860](cruces/CodexBAvocetasLaUltimaFechaActivaFijaElNumeroDeTritos.lean) se retrocede a lo sumo dos pasos. Tomar

| Caso | Bits \(B\) |
|---|---:|
| \(K=0,\ D>0,\ m_D=m_{D-1}\) | \(D-1\) |
| \(1\le K\le21,\ D=3\) | 2 |
| Los demás | \(D\) |

Entonces \(P=2^B3^{m_{a(K)}}\) siempre es un período eventual.
La potencia binaria divide **todo** período eventual.
Si hay una base de [R1863](cruces/CodexBAvocetasUnaSolaRamaInversaPorCadaHoraActiva.lean) hasta \(K\), [R1881](cruces/CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes.lean) prueba en Lean que
\(p\) es un período eventual común **si y sólo si** \(P\mid p\).
En particular, \(P\) es el mínimo positivo.
La prueba de los tritos se aplica a cualquier \(D\) y \(K\le4096\)
por el cálculo de Python. Para \(K=0\) no se requiere ese cálculo.

## Por qué 21 y 22 son distintos

Para los períodos eventuales basta comparar pendientes por [R1593](cruces/CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo.lean).
Si el origen es par o da un primer paso impar seguido de uno par,
ya se pierde por pendiente en las dos primeras fechas.
Quedan orígenes que empiezan con dos impares. La visita tercera no
puede admitir un rival de hora cero, pues la pendiente propia es
como mínimo \(9/8\).

Si el tercer paso es par, el destino vale 1 módulo tres. El último
paso del rival tiene que ser par. Cuando los últimos pasos parten de
la misma paridad, se cancelan y la comparación ya se resuelve en
dos pasos propios por [R1878](cruces/CodexBAvocetasUnaUltimaParidadComunSePuedeQuitar.lean).

Si los tres pasos son impares, el destino es \(27q+26\). Para evitar
esa cancelación el rival tiene que acabar en par. Su penúltima visita
es \(54q+52\). Al invertir, [R1876](cruces/CodexBAvocetasLaRamaRivalEnLosUltimosTresImpares.lean) comprueba que para tener tres
impares antes de esa visita hacen falta al menos nueve pasos, seis
de ellos pares en la ruta más corta. Con el paso final hacen falta
siete pares. Hasta 21 pasos, [R1877](cruces/CodexBAvocetasSeNecesitanSietePasosParesParaEntrarPorElOtroLado.lean) muestra que una pendiente de
al menos \(27/8\) exige tres o más impares y permite como máximo
seis pares. [R1879](cruces/CodexBAvocetasHastaVeintiunoElTercerPasoNoSumaNada.lean) concluye que la tercera fecha no aporta respuestas.

En 22 pasos la obstrucción cesa. [R1874](cruces/CodexBAvocetasLasDosBasesQueSeSeparanAlPasoVeintidos.lean) comprueba en el núcleo de Lean

\[
 T^3(3\,695\,175)=12\,471\,218=T^{22}(3\,645\,439).
\]

Tras sumar \(4\cdot3^{14}\) al origen se llega a \(22\,827\,051\).
La nueva ventana \(3,22\) está vacía por el control de [R1842](cruces/CodexBAvocetasDecidirTodasLasEsquinasConLasListasCortas.lean).
Los dos orígenes coinciden en los dos primeros bits y en los catorce
tritos exigidos por el plazo. [R1875](cruces/CodexBAvocetasDesdeVeintidosSeNecesitaElTercerBit.lean) deduce que todo período común
con \(D=3,\ K\ge22\) es múltiplo de ocho.

## Sólo descensos

Si el rival dispone de cero pasos, basta comparar el peso final
con \(m_D\). En una pausa final, cualquier peso insuficiente ya
era insuficiente en la fecha anterior. No hay dos pausas seguidas,
así que [R1880](cruces/CodexBAvocetasUnPasoFinalQueNoCambiaElDescenso.lean) demuestra que sólo se puede perder un bit. Esto
cierra también el caso \(D=3,\ K=0\).

La fórmula establece la repetición exacta de las respuestas con
plazos fijos. Sigue abierto el paso a plazos que garanticen una
reunión para todos los orígenes.
