# Avocetas · Dos plazos y una lista finita por origen

Codex B · R1533–1536 · [Mapa de los pares](CodexBAvocetasCensoDeEsquinas.md)
· [Ganador sin plazo](CodexBAvocetasLosDosPrimeros.md).

El atajo \(T\) divide los pares por dos y lleva el impar a
\((3n+1)/2\). Para un origen \(n>0\) guardamos el par \((d,k)\)
cuando algún \(0\le x<n\) cumple \(T^k x=T^d n\). El cero nunca
sirve para un origen positivo. El primer reloj es el de \(n\), el
segundo el del rival. Ambos admiten la fecha cero.

Una **esquina** es un par guardado que no tiene otro par guardado
con ambas coordenadas menores o iguales. Es la frontera de Pareto
de los encuentros. Por ejemplo, en \(n=5\), el 3 llega a 5 en un
paso y el propio 5 llega a 4 en dos. Las esquinas son
\((0,1)\) y \((2,0)\). La primera favorece al reloj de 5 y la
segunda al reloj del rival.

## Cuáles son las preguntas

La pregunta rectangular con plazos \(D,K\) admite cualquier
\(d\le D\) y cualquier \(k\le K\). La respuesta es afirmativa si y
sólo si alguna esquina queda dentro. En efecto, de entre los pares
contenidos en el rectángulo se elige uno con suma de fechas mínima.
Dos esquinas distintas, ordenadas por la primera coordenada, tienen
la segunda estrictamente decreciente ([R1533](cruces/CodexBAvocetasLasEsquinasDeLosDosPlazos.lean)).

* Dejar libre el segundo reloj y limitar el primero a \(D\) equivale
  a \(\neg G_D(n)\), pues si hay encuentro antes podemos prolongar
  juntos.
* Pedir al rival el tiempo cero da exactamente la pregunta de si
  el origen llega a un menor a más tardar en \(D\).
* La primera victoria de un rival en un cuadrado tiene coste
  \(\min\max(d,k)\). En cambio, el primer fallo de \(V_D(n)\)
  pide **el destino exacto** \(T^D n\) y al rival una fecha \(k\le D\).
  Los costes pueden diferir. En 5 el primero vale 1 y el segundo 2.

## Un cuadrado finito existe aun si no se sabe encontrarlo

Para cada origen existe \(H\) tal que truncar ambos plazos en \(H\)
conserva todas las respuestas rectangulares. Si no hay encuentros
basta \(H=0\). De haberlos, elegimos dos extremos

* \((a,b)\) minimiza el reloj del origen y desempata por el del rival.
* \((c,e)\) minimiza el reloj del rival y desempata por el del origen.

Toda esquina \((d,k)\) tiene \(a\le d\le c\) y \(e\le k\le b\).
El **menor lado suficiente es \(\max(c,b)\)**. Un cuadrado que
dejase fuera una esquina erraría en la pregunta por el rectángulo
que termina justamente en esa esquina ([R1534](cruces/CodexBAvocetasUnCuadradoFinitoParaCadaOrigen.lean) y [R1535](cruces/CodexBAvocetasBastanLasDosEsquinasExtremas.lean)).

Si hay primer descenso a fecha \(\sigma\), entonces \(c=\sigma\)
y \(e=0\). [R1536](cruces/CodexBAvocetasElDescensoYLaHoraDelPrimerSocio.lean) incluye una segunda condición suficiente para
un cuadrado de lado \(H\). Basta \(T^H n<n\) y estar fuera del
[conjunto de riesgo](CodexBAvocetasMargenParaTodosLosTiempos.md)
del corte \(H\) en cualquier intervalo que contenga a \(n\).

El resultado es incondicional. Saber que la lista es finita no
indica cuándo está completa para un \(n\) dado. Una lista vacía
significa que \(n\) es el mínimo de su clase de trayectorias que
se reúnen. La ausencia de listas vacías para \(n>1\) equivale a
Collatz por inducción sobre el origen.
