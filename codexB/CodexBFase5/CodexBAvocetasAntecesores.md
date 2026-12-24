# Avocetas · Una familia que se repite y se puede retirar entera

Codex B · R1250–1259 · [Las firmas nuevas](CodexBAvocetasNuevas.md)
· [La lectura de la bajada](CodexBAvocetasDatos.md).

**Resultado.** Se pueden retirar de la lista anterior todas las
preguntas cuyas dos salidas sean alcanzables, en a lo sumo \(d\)
pasos, desde positivos menores que \(2^d\). Hay infinitas retiradas
probadas. El criterio de Collatz se conserva a plazo libre, y también
la cota anterior para llegar a uno a partir del plazo de la nueva lista.

## Una misma columna en dos alturas

Sea \(T(x)=x/2\) en pares, \(T(x)=(3x+1)/2\) en impares, incluso en 1.
Para cada entero \(n\ge0\) ponemos
\[
 a=4^n,\quad i=(64a-13)/3,\quad d=5+2n,\quad D=2^d=32a .
\]
Las primeras cinco paridades son \(10100\). Si \(3x+13=32C\),
la quinta salida es \(3C-1\) y es mínima entre las fechas cero y
cinco. [R1250](cruces/CodexBAvocetasUnaColumnaParaDosAlturas.lean) verifica las cinco cuentas.

Con \(x=i\) queda \(6a-1\) y se siguen al menos \(2n+1\) pasos impares.
Por [R1251](cruces/CodexBAvocetasLaColaComunDeLaColumna.lean), en altura \(d\) la firma de \(i\) es
\((2n+2,6\cdot3^{2n}-1)\) y en altura \(d+1\) es
\((2n+3,9\cdot3^{2n}-1)\). Ambas tienen tres pasos pares.
La palabra de los impares leída desde el final consta de \(h\)
copias de 3 y luego \(1,0\), con \(h=2n\) o \(2n+1\).
En el [perfil](CodexBAvocetasPerfilesDeCopias.md), cada 3 conserva
los únicos estados posibles \((3,0),(1,2)\). Al consumir \(1,0\)
sólo puede quedar \((0,0)\). Por tanto cada firma es nueva y tiene
una sola copia en su primer piso. Véase [R1252](cruces/CodexBAvocetasElUnicoIndiceDeLaFamilia.lean).

* A altura \(d\), la rama \(3D+i\) pasa por \(33a-1\ge D\)
  en el quinto paso y luego crece hasta el corte. La pregunta entra
  en la lista original.
* A altura \(d+1\), la rama \(6D+i\) pasa por \(60a-1<2D\).
  La pregunta queda fuera en ese piso.

[R1253](cruces/CodexBAvocetasLaBajadaAlternaEnCadaPiso.lean) lo prueba para todo \(n\). En particular, \(n=8\) da
\(i=1398097\) en los pisos 21 y 22. Truncar las rachas de la
palabra a 16 como en R1234 identifica las dos palabras. La respuesta
de la bajada cambia. Por eso el lector de R1249 conservó además
datos binarios.

## Sacar también la pregunta del piso impar

A la salida de las ramas \(2D+i,3D+i\) en la fecha \(d\) se llega
respectivamente a
\[
 X=8\cdot3^{2n+1}-1,\qquad Y=11\cdot3^{2n+1}-1 .
\]
Los mismos valores se obtienen en \(2n+1\) pasos impares desde
\(16a-1\) y \(22a-1\), ambos positivos menores que \(32a\).
En el primer ejemplo, \(n=0\), son 15 y 21 y conducen a 23 y 32.
Con este par de certificados se elimina una pregunta distinta
en cada piso impar desde el quinto. [R1254](cruces/CodexBAvocetasDosAntecesoresDelPisoInferior.lean) y [R1255](cruces/CodexBAvocetasLasExcepcionesQueSeRetiranSiempre.lean) dan la exclusión
y el testigo en la lista anterior para todo \(n\).

## Regla general e inducción

En altura \(m\), llamamos interior a \(z\) cuando \(z=T^k b\)
para algún \(0<b<2^m\) y algún \(0\le k\le m\). Sea \(w\) el número
de impares hasta el corte e \(y\) el valor al corte del índice.
La nueva lista conserva la firma en su primera altura si \(w>0\)
y al menos una de \(y+2\cdot3^w,y+3\cdot3^w\) carece de testigo
interior. Se puede omitir la comprobación de resistencia de las
copias. Si una rama 3 baja, la rama 2 de la misma copia es menor
todavía en esa fecha. Para las dos sirve el resto de su recorrido
hasta el corte. Es la equivalencia de [R1256](cruces/CodexBAvocetasLaBajadaEsUnAntecesor.lean).

Si ambas salidas son interiores, por inducción sus dos antecesores
ya entran en el ciclo del 1. Los testigos pueden ser distintos.
Ser interior conserva la cota de entrada al ciclo, pues se avanza
en una órbita que ya tiene esa cota. [R1257](cruces/CodexBAvocetasInduccionDesdeLasDosSalidas.lean) y [R1258](cruces/CodexBAvocetasElMismoPlazoConMenosPreguntas.lean) recuperan
la duplicación del intervalo. Si toda pregunta conservada hasta
\(d\) se reúne con relojes independientes a lo sumo \(q\) desde
las salidas, todo \(0<b<2^{d+1}\) llega a 1 en alguna fecha \(j\) con
\[
 2j\le162+\max(d-7,0)\big(32q+17(d+8)\big).
\]

[R1259](cruces/CodexBAvocetasLaListaDeAntecesores.lean) recupera la lista original en la misma altura con posible
aumento del plazo. En particular, Collatz equivale a que en alturas
sin cota se puedan reunir todas las preguntas conservadas hasta
esa altura. **Queda abierto** resolverlas de manera general.
