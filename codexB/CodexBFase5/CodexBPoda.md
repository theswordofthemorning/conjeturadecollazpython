# Qué queda de un árbol al copiar la cima

[Inicio](README.md) · [La vuelta del 27](CodexBVeintisiete.md) · [Copias sin pérdidas](CodexBCopias.md) · [Dos órdenes](CodexBCentro.md)

## Resultado para cualquier cima

Sea \(P=b+1>0\). Su árbol tiene una entrada por cada positivo x que
alcanza P en i pasos del atajo T sin haber alcanzado ni superado P
antes de esa fecha. Incluimos la raíz P a fecha cero. Etiquetamos
cada entrada con su palabra de paridades en orden directo,
su longitud i y su peso \(w=w_i(x)\), la cantidad de impares.

La fecha de una entrada es única. Los i sitios anteriores están entre
1 y b y son distintos, por lo que \(i\le b\). Sea W cualquier cota
superior de los pesos de **este árbol**, por ejemplo b. Eligiendo el
máximo real se ahorran tritos.

**Demostrado en Lean.** Fije \(K>W\) y copie la cima a \(P_t=P+3^Kt\)
con \(t\in\mathbb N\).

1. Cada entrada de la copia procede de una entrada original única
   por la fórmula
   \[
      x_t=x+2^i 3^{K-w}t .
   \]
   Tiene la misma fecha y palabra, y la arista hacia el siguiente
   sitio también se copia. No pueden aparecer ramas nuevas.
2. Si una entrada sigue presente en t, también está presente en
   cada \(0\le u\le t\). Al aumentar el parámetro el árbol solo puede
   perder ramas. Esto compara palabras, pues los enteros cambian.
3. Una entrada está presente para **todo t** si y solo si para cada
   sufijo no vacío de longitud d y peso h se cumple \(2^d<3^h\).
   Equivale a que la última pendiente
   \(\lambda_i(x)=3^w/2^i\) supere todas las anteriores. El criterio
   incluye por convención a la raíz.
4. En cuanto \(3^{K-W}t\ge P\), solo quedan esas entradas. El orden
   habitual de sus copias es exactamente el orden lexicográfico de
   \[
       \left(2^i/3^{w_i(x)},\ x\right).
   \]
   Este es el orden que usa `Mejora` para comparar los dos precios
   al llegar al mismo sitio. La segunda coordenada resuelve el empate.

La primera cota se expresa en tritos de la **cima**, independientemente
de dónde esté el origen en el árbol de padres. Si se quiere conservar
también la paridad de la cima, se puede tomar t par. Al copiar una
entrada de un padre con \(i\ge16,\ K-w\ge2\), se fija una subfamilia a
\(i-16\) bits y \(K-w-2\) tritos por debajo del padre. Se suman los
factores adicionales fijos de 2 y 3 del parámetro.

## Prueba

**Proyección.** Al levantar una entrada de peso \(w\le K\) se
incrementa el sitio final en \(3^Kt\) y se conserva el peso. Cada paso
anterior al último conserva la paridad porque el incremento es par.
Así lo prueban `avance` y `un_paso` en
[PesoArbol](lean/CodexBPesoArbol.lean), donde también se acota la fecha.
En el sentido inverso, si una entrada de la copia tiene peso a lo sumo
K, [la resta de F4](lean/CodexBLlegadaAcotada.lean) produce un
antecedente positivo a la cima vieja, con el mismo peso.

Falta saber si ese antecedente ya había rebasado P. Para cada sufijo
de longitud d, peso h y sitio inicial z se tiene
\(3^h z\le 2^d P\). Si \(z\ge P\), entonces \(2^d\ge 3^h\) y
\(z+2^d3^{K-h}t\ge P_t\). Esto está prohibido en la copia para todo
sufijo no vacío. La llegada original respeta el techo.

Finalmente la restricción de peso se elimina por inducción sobre la
longitud. Quitando el primer paso de una llegada nueva, su cola ya se
proyecta y pesa como máximo W. El paso que falta cuesta cero o uno.
Así se puede restar también la llegada completa porque \(W+1\le K\).
[Proyección y herencia de W](lean/CodexBProyectaArbol.lean).

**Pérdidas.** Cada sufijo impone la desigualdad
\[
    z+2^d3^{K-h}t < P+3^Kt .
\]
Vale al comienzo y, si vale en t, vale en cualquier entero intermedio.
Si \(2^d<3^h\), sigue valiendo siempre. La igualdad es imposible por
paridad para \(d>0\). Si \(2^d>3^h\), el exceso de pendiente es al
menos \(3^{K-W}\), suficiente para eliminar la entrada al alcanzar el
umbral dado. [Criterio y monotonicidad](lean/CodexBPoda.lean).
La condición de cada sufijo compara justo la pendiente final con la
de su inicio. Un récord de precio implica además un récord físico.
[Equivalencia con los récords](lean/CodexBPodaRecord.lean).

**Orden.** Las pendientes \(2^i3^{K-w}\) son múltiplos de
\(3^{K-W}\). Cualquier diferencia positiva, multiplicada por t,
supera la distancia entre dos entradas viejas de \([1,P]\).
En igualdad persiste el orden de los enteros iniciales.
[Comparación exacta](lean/CodexBOrdenPoda.lean).

## Alcance

La fórmula solo requiere recorrer un árbol finito para saber qué
entradas sobrevivirán. La [ley de las copias completas](CodexBCopias.md)
usaba una condición suficiente de tamaño para copiar **sin cambiar**
el árbol ordenado. Ahora cabe medir exactamente qué se pierde cuando
esa condición no se cumple. Una cima sola no determina todas las
flechas de L. Al abrirla importa también el recorrido que sale de ella.

