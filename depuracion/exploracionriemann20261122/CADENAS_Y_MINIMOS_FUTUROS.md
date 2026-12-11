# Perdices. Cuántos mínimos futuros caben en una trayectoria

Un mínimo futuro es un valor que está por debajo de todos los que vienen después. Los mínimos futuros de una fuga positiva inyectiva forman una sucesión estrictamente creciente. Puede haber otros pasos entre dos de ellos. El [reloj de los retornos](RELOJ_RETORNOS_PRECISOS.md) permite acotar cuántos mínimos caben en un bloque, contando también las salidas de su franja.

Sea x₀,…,x_M un tramo inyectivo del atajo y Q≥3 denominador convergente de log₃2. Elija L fechas en orden temporal cuyos valores suban estrictamente, o cuyos valores bajen estrictamente. Sea V el logaritmo en base tres del mayor valor elegido dividido por el menor, y C la suma de log₃(1+1/(3x_t)) en las salidas impares del tramo. Para L≥1 se cumple

    L ≤ 1 + M/Q + 2Q(V+C).

**Prueba.** Entre dos fechas elegidas consecutivas con separación h≥Q se gasta al menos Q de tiempo. Para una separación h<Q, sean s el número de impares y c el coste de esas salidas. La separación de los convergentes y la identidad de la trayectoria dan

    1/(2Q) < |s−h log₃2| ≤ |log₃(y/x)| + c.

Al sumar, los tiempos ocupan a lo sumo M y los costes a lo sumo C, pues los intervalos de pasos son disjuntos. Gracias a la monotonía, los cambios absolutos de logaritmo suman exactamente V. Esto prueba la desigualdad de las dos direcciones.

**Consecuencia para la fuga.** Si todos los valores escogidos caen en [X,3X], V≤1, aunque la órbita entremedia se aleje. Pandas da C<log₃(19/16) en una fuga positiva inyectiva. En cualquier bloque de M=Q² pasos hay, por tanto, **menos de 1+(3+2 log₃(19/16))Q mínimos futuros en esa franja**, para todo X>0. El coeficiente de Q es menor que 3,32. La cota vale también para cualquier subsecuencia monótona del bloque en esa franja. No necesita envolvente cuadrática. Además, si x es un mínimo futuro, un retorno con 4Q(y−x)≤x en h<Q pasos requiere x<4Qh/(3 ln 3), por el impar bajo que impone el reloj. En particular es imposible si 4Q²≤3x ln 3.

**Las dos direcciones bajo altura polinómica.** Sea ahora M=Q² y U=max xⱼ≤M^{κ+o(1)} para κ fijo. La inyectividad da C≤(1+ln M)/(3 ln 3) y V≤log₃ U. Las longitudes máximas A y D de las subsecuencias crecientes y decrecientes son ambas O(Q ln Q). Se cumple también A·D≥M+1. Para verlo, asigne a cada fecha las longitudes máximas de las subsecuencias creciente y decreciente que terminan en ella. Para dos fechas distintas, una de las dos coordenadas aumenta estrictamente entre la primera y la segunda según el orden de sus valores. Hay a lo sumo A·D pares posibles. Por tanto ambas longitudes son al menos (M+1)/O(Q ln Q), y

    log A / log M → 1/2,       log D / log M → 1/2.

Ésta es una cuenta de subsecuencias con pasos intermedios permitidos. Una subsecuencia creciente puede contener valores que más tarde caen por debajo del primero. El límite no es una cota inferior para el número de mínimos futuros. Queda abierto si esos mínimos se acumulan con suficiente rapidez para contradecir su cota superior.

Existe literatura sobre subsecuencias monótonas de la rotación pura jα mod 1. Aquí se usan los valores enteros de una órbita con una corrección acumulada y un rango real V. [Liechty y Petersen, 2022](https://arxiv.org/abs/2107.11515). El lema de suma de los presupuestos se comprobó en Lean. El cotejo finito encuentra ambas longitudes máximas en trayectos reales y verifica la desigualdad antes de tomar límites. [Lean](RelojRetornosPrecisos.lean) · [Verificador](cotejar_reloj_retornos.py) · [Evidencia](evidencia_reloj_retornos.txt).

Al contar las [alturas de última salida](UMBRALES_PUROS.md), el mínimo físico seleccionado es puro salvo en un conjunto de densidad cero.
