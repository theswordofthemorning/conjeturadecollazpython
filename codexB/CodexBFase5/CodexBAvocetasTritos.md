# Avocetas · Reunir los restos y contar los cambios de respuesta

Codex B · R896–910 · [Índice](CodexBAvocetasIndice.md) ·
[Cuántos fallos hacen falta](CodexBAvocetasTolerancia.md).

En los positivos, \(T(x)=x/2\) en pares, \(T(x)=(3x+1)/2\) en
impares. Una fila \(f\) es un bit constante entre trayectorias que se
reúnen a dos tiempos propios. La unidad significa \(3\nmid x\).
Se retoma la [paridad de las cuatro ramas](CodexBAvocetasNiveles.md).

## Repetir una operación en dos puntos añade un dígito de acuerdo

Pónganse \(D=3^{w+1}\), \(w\ge0\), y
\(U=\{x<D:x\equiv1\bmod3\}\). Se cuentan los cambios de respuesta
\[
 A=\#\{0<x<3D:3\nmid x,\ f(x)\ne f(x+D)\}.
\]
Para algún bit \(b\), a lo sumo **\(13wA\)** elementos de \(U\)
tienen respuesta distinta de \(b\). La afirmación incluye \(w=0\),
cuando \(U=\{1\}\). Es determinista y no usa una ley aleatoria.

Se elige en cada paso una de tres operaciones, la misma en toda la fila,
\[
 L_e(x)=4^e(3x+1)\bmod D,\qquad e=0,1,2.
\]
Conservan \(U\). Si dos argumentos son iguales módulo \(3^k\), sus
imágenes lo son módulo \(3^{k+1}\) mientras \(k+1\le w+1\). Por tanto
toda palabra de \(w\) letras envía \(U\) a un punto.

## Precio de cada operación

[R896](cruces/CodexBAvocetasElPrecioDeCambiarUnBit.lean) cuenta diferencias entre dos lecturas y acota las de una
composición por suma. [R897](cruces/CodexBAvocetasUnaVueltaEnLosRestosUno.lean) toma \(a\) igual a \(x\) si es impar o
\(x+D\) si es par, y \(q=(3a+1)/2<3D\). Ahora
\(2q\equiv3x+1\bmod D\). Cada salida de \(2^j q\bmod D\) tiene como máximo
tres entradas en \(U\). Dos entradas con igual salida son congruentes
módulo \(D/3\).

* [R898](cruces/CodexBAvocetasLosCuatroCostesDeEntrada.lean) pasa de \(x\) a \(q\bmod D\) con a lo sumo \(4A\) diferencias.
  La elección de \(a\) cuesta a lo sumo \(A\). Si reducir \(q\) cambia
  el bit, alguno de los saltos fallidos tiene ese mismo resto. La
  multiplicidad tres da las otras \(3A\).
* [R899](cruces/CodexBAvocetasElPrecioDeLasDuplicaciones.lean) añade a lo sumo \(3A\) por duplicación con reducción. Hacen falta
  \(1+2e\) duplicaciones. Los tres costes quedan en \(7A,13A,19A\).

Para \(w>0\), las tres imágenes caen en los restos \(4,7,1\bmod9\).
Cada destino tiene a lo sumo tres antecedentes entre las tres
operaciones juntas. Hay \(3|U|\) entradas, por lo que cada destino
recibe tres exactamente. [R900](cruces/CodexBAvocetasCadaDestinoRecibeTresEntradas.lean) y [R901](cruces/CodexBAvocetasUnaLetraConCosteMedio.lean) prueban esto para todo subconjunto
de destinos. Si una palabra ya cuesta \(C\), al anteponerle una letra
la suma de los tres nuevos costes es a lo sumo \(39A+3C\). Se puede
elegir una letra con coste total a lo sumo \(13A+C\). [R902](cruces/CodexBAvocetasUnaPalabraQueReuneLosRestos.lean) y [R903](cruces/CodexBAvocetasLaRespuestaMinoritaria.lean)
eligen \(w\) letras y toman como \(b\) el bit del destino común.

Estos encuentros son de restos. Las operaciones \(L_e\) no constituyen
una sucesión de pasos del atajo. Por eso hay que pagar cada cambio de
respuesta.

## Cuántas columnas impares sostienen los cambios

Sea \(E_j\) el conjunto de posiciones unidad \(y<3^j\) en que
\(\bigoplus_{i=0}^3 f(3^j i+y)=1\). Cada una impide las dos parejas
para cualquier plazo. [R904](cruces/CodexBAvocetasLosAntecedentesDeUnConjunto.lean) y [R905](cruces/CodexBAvocetasLasColumnasQueNingunRelojReune.lean) acotan la multiplicidad de una
proyección. A distancia de cero a \(k\) pasos una salida admite a lo
sumo \(2^{k+1}-1\) antecedentes. Reducir \(2^j x\) módulo una potencia
de tres es inyectivo en un piso y pierde a lo sumo un factor tres en
tres pisos.

**Una altura con la incidencia externa.** [R906](cruces/CodexBAvocetasUnaParidadImparSostienePocosCambios.lean) usa únicamente la
primera de las [dos familias](CodexBAvocetasNivelUnico.md). Un cambio
en \(x\) obliga a que \(8x\bmod D\) sea el resto de un antecedente de
una posición de \(E_{w+6}\) a no más de nueve pasos. Así
\(A\le3069|E_{w+6}|\) y la minoría es a lo sumo
\(39897w|E_{w+6}|\).

**Dos alturas íntegramente en Lean.** Escribamos \(j=w+1\) y
\(B=|E_{j+1}\cup E_{j+2}|\). La unión cuenta una posición una vez
aunque aparezca en ambas alturas. Por [R907](cruces/CodexBAvocetasDosAlturasSostienenLaAnterior.lean), \(|E_j|\le63B\).
Las listas de cuatro bits de [R908](cruces/CodexBAvocetasElPrimerPisoYLasTresAlturas.lean) muestran que el número \(A_0\) de
cambios en \(x<D\) satisface \(A_0\le31\cdot64B\).

Fijada una unidad \(y<D\), supóngase que la columna es par y que el
salto bajo vale en \(y\) y en \(z\), donde \(2z\equiv y\bmod D\),
\(0<z<D\). Las dos entradas bajas tienen la misma respuesta y por
paridad también las dos altas entre sí. La alta par es \(2(D+z)\).
Tiene el bit de \(D+z\), luego el de \(z\), y éste es el de la baja
par \(2z\). Así coinciden las cuatro respuestas. [R909](cruces/CodexBAvocetasUnaSolaColumnaYLaMitadPar.lean) y [R910](cruces/CodexBAvocetasCuantosCambiosExplicanDosAlturas.lean) dan
\[
 A\le3(2A_0+|E_j|)\le12093 B,\qquad
 \min_b\#\{x\in U:f(x)\ne b\}\le157209wB.
\]
El [peso de la clase en un intervalo](CodexBAvocetasBorde.md)
da la desigualdad en el sentido que falta para forzar muchos fallos.
