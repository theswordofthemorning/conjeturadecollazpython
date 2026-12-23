# R122–124 · Un centro posible o infinitos en cada clase

**Codex B · Fase 5 · 22 de diciembre de 2026.**
[Idea de Omar](CodexBDeLoInfinitoALoFinito.md) ·
[Qué observa la red](CodexBCuantoMapa.md) ·
[Cómo leer los dos brazos](CodexBLeerElMapa.md).

**Demostrado en Lean.** Dado un viajero x de los 6800 padres, se
ocultan los números de todos los puntos de su bola de radio R en
la red de 45. Quedan las etiquetas de [Vista](cruces/CodexBBolaDeLaCarta.lean#L18)
y el orden. Sólo hay dos resultados posibles.

* **Un único centro.** Las rutas asignan un orden incompatible con el
  de los puntos. La misma discrepancia identifica el entero x.
* **Infinitos centros en cada clase de reunión.** Todos los órdenes
  son compatibles. Se producen bloques de centros en la misma
  subfamilia a \(45(R+1)\) bits y otros tantos tritos bajo el padre
  de x. Se puede pedir cualquier longitud de bloque y una clase de
  destino prefijada. El tiempo y el peso de sincronización de los
  centros del bloque pueden ser comunes.

[Teorema de la alternativa](cruces/CodexBUnoOInfinitos.lean#L38).
Dos realizaciones distintas ya obligan a la segunda posibilidad.
La clase de un entero positivo incluye todos los que se encuentran
con él, incluso a fechas distintas. Hablar de todas las clases
no presupone que haya dos.

## Lo que se compara

Para \(T^i a=T^j b\), el vector orientado de a a b es
\((i-j,p_i(a)-p_j(b))\). En una ruta se suman los vectores.
A \(u=(d,p)\) se le asigna la pendiente \(2^d/3^p\).
El logaritmo de la pendiente es \(\lambda(u)\). Todas las
comparaciones admiten cálculo por enteros.

Cada vértice a puede ir al centro en R enlaces o menos. Se cuentan
todas esas rutas. Se permite además empezar por cualquier arista
entre puntos de la bola y seguir una de esas rutas desde el segundo
punto. Esta comprobación incluye conexiones dentro de la última
capa. [Definición de lectura y de compatibilidad](cruces/CodexBOrdenDeLaBola.lean#L17).

Para cualesquiera dos lecturas desde \(a\le b\) se exige
\(\lambda(u_a)\le\lambda(u_b)\). Si los sitios son el mismo,
todas sus lecturas deben dar el mismo valor. La prueba requiere
tanto las comparaciones entre sitios distintos como los empates.

En la práctica se escoge una ruta corta por sitio. Se comprueba la
diferencia de sus vectores en cada arista y se ordenan los sitios.
Si los valores son consistentes, basta comparar vecinos de esa
lista. El telescopaje por las aristas justifica el procedimiento.

## R122 · Construcción de todas las copias necesarias

Pon \(N=45(R+1)\) y \(M=589824\). A cada y de la bola asígnale
\(d_y=6^N 2^{u_1}3^{-u_2}\) usando el vector u de una ruta corta
de y a x. La compatibilidad evita ambigüedad incluso al cerrar
una arista entre dos puntos del borde.
[Son enteros positivos divisibles por \(6^{45}\)](cruces/CodexBEscalaDeLaBola.lean#L61).
Además \(d_x=6^N\) y el orden de los d respeta el de los sitios.

Se mueve y a \(y+d_y M n\). La ley afín de T por fecha transporta
los pesos y los contactos. El orden y los padres se conservan.
Una nueva cita de puntos ya trasladados implicaría una igualdad
módulo n de sus iterados originales. Basta tomar
\(n>2^{45+90R}x\) para que todos esos iterados sean menores que n.
[Control de la frontera](cruces/CodexBTrasladaLaBola.lean#L24).

Falta comprobar que tampoco entran viajeros nuevos. Se recorre la
ruta al revés desde el centro trasladado. Para cada arista entrante
la [biyección de citas](cruces/CodexBBiyectaCita.lean#L34) da una
preimagen en el mismo padre y con el mismo peso. La fórmula del
desplazamiento identifica esa preimagen con el vecino prescrito.
[Inducción sobre la ruta](cruces/CodexBRetiraElTraslado.lean#L48) y
[prueba de toda la bola](cruces/CodexBCopiaLaBola.lean#L37).

La repetición vale así en toda una cola de la progresión
\(x+6^N M n\). Por [las filas](cruces/CodexBDicotomiaDeLaBola.lean#L30)
esa cola contiene bloques de cualquier longitud en cada clase.
Al fallar la compatibilidad [sólo quedan finitos centros](cruces/CodexBOrdenDeLaBola.lean#L87),
todos por debajo de \(L_N=6^N(3^N+2^N)\).

## R123 · Por qué una discrepancia identifica dos números

Una inversión entre dos brazos, contando también el caso en que
parten del mismo número, cumple
\[
 a\le b,\quad T^i a=T^j b=z,\quad 2^i3^q>2^j3^p,
 \qquad p=p_i(a),\quad q=p_j(b).
\]
Toma \(w=\max(p,q)\). Entonces **\(z<3^w\)**.
En efecto, si \(z\ge3^w\) se pueden retirar los dos brazos una
fila hasta \(z-3^w\). Al subirlos una fila, [el orden de R41](cruces/CodexBOrdenTotalAfin.lean#L38)
debería ser estricto a favor de la menor pendiente, contradiciendo
\(a\le b\). [Prueba de la fila cero](cruces/CodexBInversionEnFilaCero.lean#L28).
La [estimación necesaria de potencias](CodexBSeparacionSinHipotesis.md)
se verificó en Lean para todo w.

Si \(p=w\), la desigualdad \(3^p a\le2^i z\) obliga a \(a<2^i\).
Su palabra de paridades hasta i identifica a directamente. El otro
brazo se reconstruye por su propia palabra y el valor de z. Si
\(q=w\), se empieza por b. No se necesitan pasos del brazo corto
después de la cita. [Unicidad con dos plazos propios](cruces/CodexBInversionEnFilaCero.lean#L57).

## R124 · Triangulación y radio exacto

Se comparan dos realizaciones del mapa. Al empalmar dos contactos
por una rama común, una cita de ésta puede quedar antes que la otra.
Los pasos que faltan en el primer brazo se leen del tramo de la
rama común comprendido entre ambas fechas. Se conservan todas las
paridades de cada brazo hasta su fecha propia, en ambas realizaciones.
[Esta es la parte de la triangulación que transporta información](cruces/CodexBTriangulaDosMapas.lean#L22).

Se juntan dos rutas de orden incompatible por el centro. La prueba
anterior fija exactamente sus dos orígenes. Desde cualquiera de ellos
la cita y la palabra del otro brazo fijan el centro. De ahí
[la equivalencia exacta](cruces/CodexBUnoOInfinitos.lean#L30)
entre incompatibilidad y unicidad.

Por [R119](CodexBInversiones.md), todo viajero encuentra una inversión
a algún radio finito. Llamamos \(\rho(x)\) al primer radio en que
se puede recuperar x. La estimación inicial de R120 podía exigir
leer hasta \(188R\) si ya se tenía una inversión a radio R.
[Ahora basta el mismo R](cruces/CodexBUnoOInfinitos.lean#L60).

Si x no llega al 1, [su primer radio sin imitadores que llegan al 1](cruces/CodexBUnoOInfinitos.lean#L63)
es exactamente \(\rho(x)\). El dato que se obtiene al romperse
el orden es el número. Aún se necesita justificar qué pasa con
su clase. [De los viajeros individuales a los representantes](CodexBDeLoInfinitoALoFinito.md).
