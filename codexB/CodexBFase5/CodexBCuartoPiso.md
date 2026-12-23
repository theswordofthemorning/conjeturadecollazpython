# Copiar el mapa entero · candidato al cuarto uso de la igualdad identitaria

Codex B · Fase 5 · R136–138 · 22 de diciembre de 2026

**Resultado.** Elige cualquiera de los 6800 padres y fija tantos bits y
tritos de su índice como quieras. Dentro de esa subfamilia hay infinitas
copias disjuntas y ordenadas del mapa de **todos** los viajeros. Para
cada pareja, el conjunto de vectores de altura y de peso que se obtiene
por cadenas de 45 es exactamente el mismo antes y después de copiar.
En particular, la copia conserva los lazos. Esto vale aunque hubiera
otra órbita periódica o una órbita sin repetición.

**Resultado simultáneo.** Se pueden elegir las copias en todos los padres
de modo que, para cada viajero \(w\), sus 6800 representantes coincidan
en \(T(w)\) en una fecha común y con el mismo número de pasos impares.
Se puede copiar \(w\) en un padre y \(v\) en otro y comparar esas dos
copias sin hacer ninguna corrección al vector. Se admiten también todas
las subfamilias de una profundidad fijada de antemano.

Omar propuso buscar una agrupación más amplia. El nombre «cuarto uso»
es provisional. El [artículo de los tres pisos](https://doi.org/10.5281/zenodo.25530845)
pasa de números a V y a mapas con coordenadas. Este documento propone
tomar como objeto de comparación el conjunto completo de coordenadas
entre todos los pares, trasladado simultáneamente.

**Alcance.** La igualdad es sobre los vectores que pueden realizar las
cadenas. Sus enlaces individuales, sus longitudes mínimas y la fecha
del primer encuentro pueden cambiar. Una cadena entre dos copias puede
pasar por viajeros de fuera. Nada de esto demuestra que dos viajeros
arbitrarios se encuentren. El dominio conserva un índice infinito.

## 1. Qué se conserva

Trabajamos con el atajo \(T(x)=x/2\) para pares y \((3x+1)/2\)
para impares, sin detenerlo en 1. Sea \(p_i(x)\) el número de entradas
impares antes de la fecha \(i\). Escribimos

\[
 U(x,y)=\{(i-j,p_i(x)-p_j(y)): T^i x=T^j y,\quad i,j\ge0\}.
\]

Por [R103](cruces/CodexBCoordenadasEn45.lean), sobre los viajeros esto
es también el conjunto de sumas de las etiquetas de las cadenas de
enlaces de 45. El conjunto vacío es un valor posible en la definición.
La diagonal registra los vectores de los retornos de una cola.

Supóngase que se han elegido dos números \(X,Y\) y dos constantes \(N,K\)
con

\[
 T^N X=T w,\qquad T^N Y=T v,\qquad p_N(X)=p_N(Y)=K .
\]

Los viajeros son 3 módulo 4, de modo que \(p_1(w)=p_1(v)=1\).
Para cada \(i,j\ge0\), la reunión de \(X,Y\) a fechas \(N+i,N+j\)
equivale a la reunión de \(w,v\) a fechas \(1+i,1+j\), con el mismo
vector. Cualquier reunión de \(X,Y\), incluso anterior a \(N\), se puede
prolongar \(N\) pasos en ambos brazos. Cualquier reunión de \(w,v\)
se puede prolongar un paso. Las dos prolongaciones conservan el vector.

Por eso \(U(X,Y)=U(w,v)\) en los dos sentidos. No hace falta suponer
que se conoce la primera reunión. Al comparar la copia con su original
el vector común es \((N-1,K-1)\). Al comparar dos copias se cancela.

**Demostrado en Lean** en [después y cola](cruces/CodexBCuartoPiso.lean#L23),
[traslado y cuarto piso](cruces/CodexBCuartoPiso.lean#L40) y
[comparación entre padres](cruces/CodexBCopiasDeTodosLosPadres.lean#L55).
La misma identidad vale en la red reducida.

## 2. Construcción de una copia

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia
\(t=t_0+2^b3^h n\) a \(b\) bits y \(h\) tritos. Escribimos
\(a=P_r(t_0)\), \(D=16+b\), \(H=2+h\), \(p=p_D(a)\),
\(A=T^D a\), \(Q=p+H\). Para \(0\le t_0<2^b3^h\) se tiene \(A<3^Q\).
El prefijo da exactamente

\[
 X=a+2^D3^H n,\qquad T^D X=A+3^Q n,\qquad p_D(X)=p.
\]

Fijamos un plazo \(L\ge 2\cdot3^Q\), igual para todos los viajeros, y
ponemos \(z=T w\). Se tiene \(z\ge41\), \(z\) impar y \(z\equiv2\bmod3\).
Se busca un tramo de longitud \(L\) con un único paso impar a fecha \(d\)
contada desde cero dentro del tramo. Basta resolver

\[
 3(A+3^Q n)+2^d=2^L z.
\]

El número \(2^Lz-3A\) es unidad módulo 3. Las potencias de 2 recorren
una vez las unidades módulo \(3^{Q+1}\) al variar
\(0\le d<2\cdot3^Q\). Esto determina \(d\). El numerador
\(2^Lz-3A-2^d\) es no negativo por las cotas anteriores y el cociente
por \(3^{Q+1}\) determina \(n\). El valor \(Y=A+3^Qn\) es múltiplo
de \(2^d\). Si \(Y=2^d v\), entonces \(3v+1=2^{L-d}z\).
Así \(v\) es impar y la palabra de paridades se realiza efectivamente.

Quedan \(N=D+L\) y \(K=p+1\). Para una cola con \(a\) sin reducir,
añádase la condición \(A\le2^L\), siempre posible. **Demostrado en Lean**
en [un impar en fecha fija](cruces/CodexBUnImparEnFechaFija.lean) y
[copia simultánea](cruces/CodexBCopiaSimultanea.lean#L85).

### Separación y aritmética de la copia

* Si \(w<v\), el incremento de \(2^L T w\) supera cualquier cambio de
  \(2^d\). Por tanto \(n\), y con él \(X\), crece estrictamente.
* Si dos plazos distintos usaran el mismo \(X\), al llegar al final del
  más corto se estaría en el impar \(T w\). El paso siguiente aumentaría
  el peso por encima del peso común. Esto prueba la disjunción de las
  imágenes. Para un plazo fijo, \(T w\) determina \(w\).
* En cada padre de origen, se fijan \(Q-2\) tritos del índice. Al sumar
  \(2^{16}3^Q s\) a \(w\), la posición \(d\) se conserva y el índice
  \(n\) de la subfamilia receptora aumenta en \(2^{L+15}s\).
  Es una progresión exacta desde \(s=0\). En el padre receptor se han
  fijado \(b+L+15\) bits y \(h\) tritos, con el posible desplazamiento
  inicial de la progresión.

**Demostrado en Lean** en [orden, inyección conjunta y rectas](cruces/CodexBCopiasSeparadas.lean#L16).
Conservar el orden no significa que se haya preservado la diferencia
numérica, ni que la copia sea un subconjunto de representantes pequeños.

## 3. Todos los padres con un solo reloj

Se puede prescribir libremente si el paso siguiente será par o impar.
Al cambiar el bit siguiente del índice, la imagen a la fecha actual
varía en una potencia de 3 y el prefijo conserva el peso. Por inducción,
en \(j\) pasos adicionales se puede añadir cualquier peso entre 0 y \(j\).

Para \(b,h\) fijos, sea \(P\ge16+b\) y sea \(j\ge P-11\). En cada
subfamilia se eligen \(j\) bits adicionales para que el peso a fecha
\(16+b+j\) sea \(P\), pues todo viajero tiene al menos 11 impares en
los 16 primeros pasos. El exponente común es ahora \(Q=P+h+2\).
Con \(L\ge 2\cdot3^Q\), los representantes en todas las subfamilias
llegan a \(T w\) en la fecha \(16+b+j+L\), con peso \(P+1\).

En particular, \(b=h=0,\ j=5,\ P=16\) sitúa un representante en cada
padre a profundidad inicial de cinco bits. El reloj común es de
\(21+L\) pasos y peso 17 para cualquier \(L\ge774840978\).

**Demostrado en Lean** en [cinco fechas](cruces/CodexBCincoFechasDeAjuste.lean#L78)
y [todos los padres](cruces/CodexBCopiasDeTodosLosPadres.lean#L41).
La cota anterior es suficiente para el método de un paso impar.
[El cálculo a tres y cuatro impares](CodexBPlazosDeCopias.md) permite
trabajar con números de tamaño manejable.

## 4. Qué se puede agrupar

Agrúpense \(x,y\) cuando \(0\in U(x,y)\). Esto exige la misma fecha de
encuentro y el mismo peso. Dos miembros del grupo son intercambiables
frente a **cualquier** tercer viajero \(z\) en el sentido
\(U(x,z)=U(y,z)\). Basta sumar al recorrido la etiqueta cero, en una
dirección y después en la otra. La recíproca se obtiene poniendo
\(z=y\). La relación es por tanto la igualdad exacta de las filas del
mapa completo. Este argumento está **demostrado en Lean** en
[la igualdad de filas](cruces/CodexBIgualdadDeFilas.lean#L48).
Se estudian [la pareja 3 a 4 y las filas infinitas](CodexBFilasDelMapa.md)
y [la igualdad de imágenes en todos los módulos](CodexBImagenExacta.md).

Para cada \(w\), los representantes que se acaban de construir en todos
los padres tienen la misma fila entre sí. Su fila respecto de \(w\)
tiene el desplazamiento común del apartado 1. Identificar las copias
entre sí es distinto de identificar sin corrección a la copia y al
original.

La aplicación práctica inmediata es compartir un certificado de cola.
Basta verificar una vez el destino común, dejando para cada miembro
el certificado finito del prefijo. El problema pendiente es determinar
qué grupos admiten un representante menor y qué conjunto queda al
eliminar las repeticiones. Una copia de todos los índices en una sola
subfamilia puede contener toda la dificultad inicial.

