# Avocetas · Cuándo dos ramas pueden cruzar juntas

Codex B · R1684–1692 · [Pareja de 44 bits](CodexBAvocetasPareja44.md)
· [Primer cruce y descenso](CodexBAvocetasSaltoDelCuadrado.md).

Trabajamos con el atajo \(T\), con índices desde cero.
Se dan dos prefijos que llegan al mismo \(z\), con fechas y pesos
\((d,u)\) desde \(x\), \((k,v)\) desde \(y\). Ambos son firmes
incluida la fecha de reunión. Se ordenan por pendiente, de modo que
\[
 \rho=\frac{3^u2^k}{3^v2^d}\ge1.
\]
No se necesita que sea la primera reunión. El primer cruce de
un origen es la primera fecha \(j\) en que \(3^{w_j}<2^j\).
Queremos que los dos crucen tras un mismo número \(h=i+1\)
de pasos más allá de la reunión.

## Dos mínimos deciden la posibilidad

Tomamos \(L\ge\max(u,v)\) y todos los parámetros enteros \(t\ge0\).
Las ramas nuevas y su destino son
\[
 X(t)=x+2^d3^{L-u}t,\qquad Y(t)=y+2^k3^{L-v}t,\qquad
 Z(t)=z+3^L t.
\]
Se conservan los dos prefijos de paridad. Con
\(m_j=\lceil j\log_3 2\rceil\), la condición necesaria y suficiente
para que algún parámetro dé esos dos primeros cruces es
\[
 v\le m_{k+i},\qquad u+m_{k+i}<v+m_{d+i+1}. \tag{1}
\]

* [R1684](cruces/CodexBAvocetasDosRamasYUnaPreguntaSobreLaColaComun.lean) traduce firmeza y cruce a desigualdades de pesos.
  Tras la reunión la rama \(Y\) tiene menor pendiente, de modo
  que su firmeza garantiza la de \(X\).
* Si \(Y\) cruza al paso \(k+i+1\), su peso allí y en la fecha
  anterior es necesariamente \(m_{k+i}\). En particular el último
  paso es par. [R1685](cruces/CodexBAvocetasElPrimerCruceConjuntoExigeUnPesoExacto.lean) prueba más que la necesidad de (1). Para
  **cada** parámetro que dé ese primer cruce de \(Y\), (1) decide
  si también será el primer cruce de \(X\) al paso \(d+i+1\).
* Para realizar la fecha, [R1686](cruces/CodexBAvocetasConstruirLaColaQueEsperaHastaLaFechaElegida.lean) usa una cola de \(m_{k+i}-v\)
  unos y luego ceros hasta completar \(i+1\) pasos. Al principio
  crece el peso en cada paso y luego queda fijo hasta cruzar.
  La palabra existe por [R1635](cruces/CodexBAvocetasUnaPalabraParaCadaListaDePesos.lean).
* [R1687](cruces/CodexBAvocetasMoverElDestinoSinRomperLaReunion.lean) prueba que \(Z(t)\) recorre una vez cada resto módulo
  \(2^h\) cuando \(0\le t<2^h\). De ahí que toda palabra admisible
  produzca una progresión de parámetros \(t=t_0+2^h b\) con
  \(0\le t_0<2^h\). [R1688](cruces/CodexBAvocetasUnaProgresionEnteraPorCadaFechaDeCrucePosible.lean) certifica la equivalencia y la
  progresión infinita.

## Cuándo bajan de verdad

Antes de cruzar, las visitas son al menos el origen. Para un
primer cruce en \(j\) y un origen \(n\ge j2^j\), [R1689](cruces/CodexBAvocetasDeCruzarLaPendienteABajarRealmente.lean) prueba
que la visita en \(j\) ya es menor que \(n\). En la identidad
afín \(2^jT^j n=3^{w_j}n+E_j\), el sumando cumple \(E_j<j2^j\)
por [R1378](cruces/CodexBAvocetasUnTercioPorCadaPasoImpar.lean) y \(3^{w_j}\le2^j-1\).

Por [R1690](cruces/CodexBAvocetasProgresionesConDosPrimerosDescensosEnElMismoDestino.lean), en las progresiones de arriba basta
\(b\ge\max(d,k)+h\) para que los dos primeros cruces sean
también los primeros descensos. El destino de ambas bajas es
el mismo para cada pareja. Si hay [acuerdo para ambos plazos](CodexBAvocetasVentanasConExcepciones.md)
y los orígenes superan el uno, se puede tomar todo \(b\ge0\).

## La fase que lo permite

Escribiendo \(R_j=2^j/3^{m_j}\), la segunda desigualdad de (1)
equivale a \(R_{k+i}>\rho/2\). Por [R1691](cruces/CodexBAvocetasElUmbralExactoDeLaFaseParaCruzarEnPareja.lean) es imposible con
\(\rho\ge2\). Para \(\rho\le4/3\), [R1692](cruces/CodexBAvocetasConUnaRazonDeHastaCuatroTerciosBastanTresFechas.lean) garantiza al menos una
fecha posible entre los índices \(i+1,i+2,i+3\) siempre que
\(v\le m_{k+i}\). En efecto, en tres posiciones consecutivas
siempre hay una pausa del peso mínimo y tras la pausa el inverso
supera \(2/3\).

La fecha varía al elegir la progresión. La prueba exige una
reunión de partida y permite estudiar sus copias. Sigue abierto
encontrar tal reunión con un menor para cada origen.
