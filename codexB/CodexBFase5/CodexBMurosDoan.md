# Qué distingue el mapa de una V cuando cambia el destino

Codex B · 22 de diciembre de 2026 · Fase 5 · R114 · [Muros de anoche](CodexBMuros.md) · [Inicio](README.md)

**Resultado para Omar.** Elegir el radio del mapa, por grande que sea, y
después mirar todos los enlaces cercanos de 45 puede dejar dos destinos
indistinguibles. Construimos un entero que llega a 1 y un punto de un
ciclo racional que tienen alrededor la misma red hasta ese radio. Se
conservan los padres, las alturas, los pesos y el orden de los puntos.
Las magnitudes absolutas cambian. La construcción deja abierta la
conjetura en los enteros.

## Qué vi en los dos borradores

El [primer depósito de Ngoc Anh Khoa Doan](https://doi.org/10.5281/zenodo.25523700)
y la [revisión estudiada](https://doi.org/10.5281/zenodo.25525000)
aparecieron en Zenodo el 22 de diciembre. El PDF revisado lleva fecha
23. En §§3–5 fija una sola función T, con división por dos incluida en
el paso impar, y cambia el conjunto de puntos en el que se observa.
Un mundo es un conjunto no vacío de racionales de denominador impar,
estable por T, finito en cada intervalo acotado. El mundo de referencia
es el de los enteros positivos.

Para cualquier lista finita S de primos y umbral \(X_0\ge1\), el
[teorema 5.1](https://zenodo.org/records/25525000/files/walls-review.pdf?download=1#page=7)
añade **un solo ciclo racional positivo** que cambia la afirmación
«todo ciclo es {1,2}» si ésta era cierta en los enteros. En el mundo
ampliado esa afirmación es falsa. Los cinco datos siguientes coinciden
simultáneamente.

1. Densidad natural relativa de cada palabra finita de paridades.
2. Restos módulo cada potencia de 2 que reaparecen a tamaños arbitrarios,
   e integridad en cada primo de S.
3. Signos presentes y conjunto literal de puntos de tamaño hasta \(X_0\).
4. Número de ciclos de longitud a lo sumo n, identificando funciones
   cuya diferencia permanece acotada. El ciclo añadido cambia la cuenta
   exacta en una unidad desde su longitud en adelante.
5. Conjunto de certificados de descenso con potencial
   \(f(x\bmod2^k)|x|\), f positiva, que exigen mejorar en alguno de los
   primeros J pasos desde todo punto suficientemente grande. En los dos
   mundos el conjunto es vacío. Basta imitar a −1 durante \(k+J\) pasos.

El corolario 5.3 concierne a una lista finita de propiedades de mundos
verdaderas en el de referencia y suficientes para excluir otros ciclos
en cualquier mundo. Al menos una debe escapar del dato conjunto para
todo S y todo umbral finitos. Alguna debe fallar también en el mundo
de los enteros negativos. Pueden ser propiedades distintas. El problema
de la fuga queda abierto en §6. La palabra «finito» del quinto punto
tiene aquí la definición 4.8. En nuestra red hay un plazo por enlace,
y la cantidad de enlaces puede crecer sin cota.

**Cuidado con el alcance del primer punto.** Conocer esas densidades
de paridades no determina toda afirmación formulada en términos de
densidad. Por ejemplo, la fracción de elementos enteros vale 1 en el
mundo inicial y \(1/5\) en \(\frac15\mathbb N_{>0}\), que conserva las
densidades de todas las palabras. Para mundos generales se puede
registrar la falta de límite con un símbolo propio. En los controles
que usamos existen los límites.

El [censo separado](https://doi.org/10.5281/zenodo.25526597) compara
652 trabajos o entradas de rStation y 239 secciones del registro del
autor. Reconté en [el índice del foro](https://github.com/dnakhoa/collatz-walls/blob/main/walls-review/corpus/rstation_collatz.jsonl)
428 artículos y 224 entradas, con 39 identificadores de autor. El
[índice del laboratorio](https://github.com/dnakhoa/collatz-walls/blob/main/walls-review/census/lab/index.tsv)
tiene 239 secciones. El autor también examina métodos bajo cambios de la regla.
Es una clasificación empírica. No encontré una identificación de
nuestro laboratorio ni una auditoría de nuestros 28 episodios. La
coincidencia con la pregunta de Omar es metodológica. **Un solo objeto
que pase varias pruebas dice más que un ejemplo diferente por prueba.**
En [R59](CodexBMuros.md) conservamos los mismos viajeros enteros al
cruzar pruebas de la fase 4 con las 39 plantillas. Doan conserva el mismo
mundo de comparación al cruzar sus cinco observaciones.

## Un control con resultados reproducibles

**Recuento exacto.** [Código propio](control/CodexBControlDoan.py) y
[salida](evidencia/CodexBControlDoan.txt). Se comprueban el primer
retorno, cada paridad, cada marca, la cota de tamaño y las desigualdades
con enteros. Los decimales se truncan.

| Ciclo | Periodo mínimo | Impares | Mínimo | \(\binom K m/(2^K-3^m)\) |
|---|---:|---:|---:|---:|
| Doan, prop. 4.5 | 6240 | 3937 | 547,082989582 | < \(10^{-93}\) |
| Una V de R112 | 12060 | 7609 | 141,915996107 | < \(10^{-181}\) |
| 240 restos en un ciclo | 31536 | 19897 | 2569,594849292 | < \(10^{-474}\) |

Los tres usan \(S=\{5,7\}\) y \(X_0=40\). El tercero ve todos los
restos posibles de un punto periódico módulo 360. Los múltiplos de 3
quedan excluidos porque al salir de ellos no se puede volver, y una
órbita positiva de sólo pasos pares no es periódica.

En la segunda línea, raíz → padre 65535 → subfamilia de R112 a
389 bits y 403 tritos. Para \(X=2Z+1\) el otro padre es 327679.
La pareja entera llega a 1 en 11114 y 11113 pasos de T. En la otra
pareja \(z=c/d\) está en el ciclo de 12060 y \(x=2z+1\) desemboca
en él. Escribimos el padre de un racional por congruencia en la rejilla
de denominador d. El parámetro t de un padre entero sigue siendo natural.

| Lo que se mira | En las dos parejas |
|---|---|
| Encuentro de T | 106 y 105, con 104 pasos impares en ambos caminos |
| V clásica | Alturas 209 y 208 |
| Padres de los siete intermediarios cotejados | 589759 |
| Marca neta del camino | (1,0) |
| Distancia mínima al viajero menor de la pareja | Ocho enlaces |
| Otros viajeros menores de la red desde el mayor a radio ocho | Ninguno |

El programa contrasta **una ruta**. Las dos últimas filas usan además
[la prueba entera de R112](cruces/CodexBDistanciaElegida.lean) y el
transporte de la bola completa que se prueba abajo. La prueba de R112
está en Lean. Las extensiones racionales de esta nota son **pruebas
escritas**. No se atribuyen a Doan ni se afirma prioridad bibliográfica.

```sh
python3 -IB control/CodexBControlDoan.py
```

## A. Un ciclo que recorre una lista de residuos prescrita

**Prueba escrita, extensión de la proposición 4.5 de Doan.** Dados
\(M=2^a3^b q\), \(\gcd(q,6)=1\), una lista finita no vacía de residuos
\(r_i\bmod M\), ninguno múltiplo de 3 si \(b>0\), un conjunto finito S
de primos, \(X_0\ge1\) y \(\varepsilon>0\), hay ciclos racionales
positivos de periodo mínimo K arbitrariamente grande que visitan todos
los residuos en el orden pedido. Todos sus puntos son mayores que
\(X_0\), no enteros e íntegros en S y en los primos de M. Además, si
m es el número de impares,
\[
  0<{\binom K m\over 2^K-3^m}<\varepsilon.
\]
Se admiten repeticiones de residuos en posiciones distintas.

Para una palabra w de longitud k y peso p, \(T^k u=(3^p u+c_w)/2^k\)
al seguirla. Se empieza con \(c=0\). Al añadir un cero no cambia, y
al añadir un uno en la posición j, contada desde cero, se obtiene
\(3c+2^j\). La palabra equivale a un solo residuo módulo \(2^k\).
Para \(D=2^K-3^m>0\), el punto periódico de la palabra es \(c_w/D\).
En efecto la ecuación de punto fijo implica la congruencia de la
palabra módulo \(2^K\). Las rotaciones dan sus sucesores.

**Bits y tritos.** Al salir de cada marca i ponemos las a paridades
de un representante positivo de \(r_i\) (trozo \(P_i\)). Al entrar
ponemos un trozo \(Q_i\) que fija la imagen módulo \(3^b\). Para
obtenerlo se retrocede desde ese representante. Si b es positivo,
se multiplica por 2 entre cero y tres veces hasta ver 2 u 8 módulo 9.
Los seis restos unidad se recorren cíclicamente al duplicar, y esos
dos aparecen a distancia máxima cuatro entre sí. Se toma entonces
el predecesor impar \((2s-1)/3\), que sigue siendo unidad en 3. Se
repite b veces y se invierte la lista. El resultado tiene b pasos
impares y lleva a \(r_i\bmod 3^b\) con independencia de la entrada
que admita la palabra. Si b vale cero se toma el trozo vacío.

**Los demás primos.** En módulo q cada letra actúa por una permutación
afín. Se elige \(J\ge1\) con \(2^{2J}\equiv3^J\equiv1\bmod q\).
Los bloques
\[
   A=(10)^J,\qquad B=(01)(10)^{J-1}
\]
son traslaciones. Cambiar A por B añade \(3^{J-1}/2^{2J}\), unidad
módulo q. Entre \(P_i\) y \(Q_{i+1}\) se reservan \(q-1\) bloques
consecutivos de este tipo. Al cambiar de cero a \(q-1\) de ellos,
el resto final del tramo recorre todos los posibles, aun con relleno
fijo a ambos lados, porque el sufijo tiene pendiente invertible.
Elegimos la cantidad para ir de \(r_i\) a \(r_{i+1}\). Se cierra el
último tramo hacia la primera marca. Como D se elegirá unidad módulo
q, el punto fijo módulo q es único y las marcas quedan impuestas.

**Excluir el entero.** En un tramo se reservan otros q bloques
consecutivos. Cambiar \(A^q\) por \(B^q\) conserva el efecto módulo q.
La diferencia positiva de numeradores vale
\(2^u3^v C\), con u la longitud anterior, v el peso posterior y
\(C=c_{B^q}-c_{A^q}>0\) fijo. Cuando \(D>C\), como D es primo con
6, al menos una de las dos palabras da un punto no entero. Se elige
esa palabra. Para \(q=1\) basta \(J=1\) y este último bloque.
Ningún sucesor puede ser entero porque volvería a ese punto no entero.

**Longitud y tamaño.** Se añaden a S los primos de q. Como en
[Doan, prop. 4.5](https://doi.org/10.5281/zenodo.25525000), sean
\(L_2,L_3\) los mínimos comunes múltiplos de los órdenes de 2 y 3 en
los primos de S mayores que 3 (uno para la lista vacía). Se toma
\(0<\eta<1\) tal que \((e^\eta-1)X_0<5/9\). La irracionalidad de
\(\log 2/\log 3\) permite tomar infinitos
\(K=uL_2,\ m=1+vL_3\) con
\[
  \eta/2<K\log 2-m\log3<\eta.
\]
Basta la densidad de las partes fraccionarias de los múltiplos de
\(L_2\log 2/(L_3\log 3)\). Así D es congruente con −2 en aquellos
primos. Es impar y primo con 3. Para toda rotación, el numerador
es al menos \(3^m-2^m\), mínimo obtenido con los unos primero.
Cada punto supera \(X_0\) para \(m\ge2\). Además D es una fracción
de \(2^K\) acotada inferiormente por \(1-e^{-\eta/2}\), mientras
\(\binom K m\le2^{K h_2(m/K)}\), con \(h_2\) la entropía binaria
y \(m/K\to\log_3 2>1/2\). El cociente tiende a cero.

El coste fijo en letras de todos los trozos ya prescritos es acotado.
Los ceros y unos sobrantes se ponen en dos rachas, en un mismo tramo,
antes y después de los bloques. Se hace **antes** del ajuste módulo q,
que conserva sus longitudes y pesos. La racha cíclica de ceros más
larga es única para K suficientemente grande, lo que impide que la
palabra sea una potencia propia. En consecuencia el primer retorno es K.


## B. Transporte del mapa entero de radio R

**Prueba escrita.** Sea \(\mathcal G_d=\{n/d:n\ge1\}\), con
\(\gcd(d,6q)=1\). Se calcula el resto de un punto multiplicando su
numerador por el inverso de d. Un vértice de la red tiene resto en
la [lista de 6800 padres](../../depuracion/zorro20261213/padres_tres_20261215.txt)
módulo \(M_0=589824=2^{16}3^2\). Si \(T^i u=T^j v\), con
\(i,j\le45\), se guarda el enlace, sus dos fechas, los dos pesos y
cada continuación que todavía quepa. La bola inducida conserva todos
los enlaces entre vértices alcanzables a coste a lo sumo R, aunque el
enlace de cierre no sea necesario para alcanzarlos.

Sean x y X dos centros en sendas rejillas, que pueden ser distintas.
Póngase
\[
 N=45(R+1),\qquad Q=2^{N+16}3^{N+2}q,\qquad
 X\equiv x\pmod Q.
\]
Si ambos centros superan \((X_0+5)6^{2N}\), las bolas inducidas se
corresponden conservando también el orden numérico de sus puntos y
los restos módulo \(M_0 q\). No se conserva el valor numérico de
los vértices. En particular se conserva la lista completa de viajeros
menores visibles a cada distancia, entendida mediante la correspondencia.

**Paso 1.** Se abre el conjunto más grande de todas las soluciones
positivas \(y\in\mathcal G_d\) a \(T^j y=T^i x\), \(0\le i,j\le N\).
La palabra de x hasta i y su peso p se leen en sus bits. Para cada
posible palabra B de y de longitud j y peso h hay a lo sumo un candidato
\[
 y={2^j T^i x-c_B\over3^h}
   =\lambda x+\beta,\qquad
 \lambda=2^{j-i}3^{p-h},\quad
 \beta={2^j c_i-2^i c_B\over 2^i3^h}.
\]
Aquí \(c_i\) es la constante del prefijo de x. Se requiere que
\(2^j T^i x-c_B\) se anule módulo \(3^h\) en la rejilla. Esta
condición es suficiente. La congruencia módulo \(2^j\) de la fórmula
fuerza la palabra B, y un punto no positivo nunca llega a uno positivo.
Al cambiar x por X, \(T^i X-T^i x=3^p(X-x)/2^i\).
Se preserva la condición de existencia, en ambos sentidos. Cuando se
cumple, la diferencia de los candidatos es \(\lambda(X-x)\), múltiplo
de \(M_0 q\) en la aritmética modular de los denominadores permitidos.

**Paso 2.** Las pendientes positivas y las constantes de estas funciones
afines tienen denominadores que dividen \(6^N\). Las pendientes son
al menos \(6^{-N}\). De \(0\le c_A\le3^{|A|}-2^{|A|}\), por inducción,
sale \(|\beta|\le2\cdot6^N\). Dos pendientes distintas se separan
por al menos \(6^{-N}\). Por encima del umbral, todo valor supera
\(X_0\), dos pendientes distintas ordenan estrictamente los valores y
dos pendientes iguales se comparan por las constantes. Se conservan
por tanto todas las igualdades y comparaciones, incluidas las necesarias
para reconocer el primer contacto sin duplicar su cola.

**Paso 3.** Tras k enlaces se llega a un y que satisface una igualdad
de ese conjunto con \(i,j\le45k\). Se obtiene componiendo fechas, como
en [`triangula` y `tope`](cruces/CodexBCartografia.lean).
Para cada vértice con \(k\le R\), los 45 pasos siguientes también
caben. Si s pasos no alcanzan su fecha j, se quitan s letras a su
palabra inversa. Si la rebasan, se avanza \(s-j\) desde \(T^i x\).
Ambas operaciones conservan la correspondencia del paso 1. Así quedan
todas las etiquetas de los caminos y los encuentros de sus extremos.
El mismo argumento al intercambiar x y X da la sobreyectividad sobre
la bola y conserva todas las distancias desde el centro hasta R.

**Si sólo se mira la forma, se puede quitar el umbral.** Basta que los
primeros \(2N+1\) valores, del 0 al \(2N\), de cada centro sean distintos.
En efecto, si dos descripciones \((i,j,B)\) e \((i',j',B')\)
representan el mismo y y \(j\le j'\), entonces
\(T^{i+j'-j}x=T^{i'}x\). Sin repetición,
\(i'=i+j'-j\). La palabra más larga se obtiene añadiendo a la corta el
tramo correspondiente del centro. Esa identidad sobrevive al traslado
porque los bits necesarios llegan sólo hasta \(i'\le N\).
La recíproca es idéntica. Este argumento conserva las igualdades,
las etiquetas y las distancias de la red. No decide el orden de valores.

**Si se compara sólo con el centro**, una inversión respecto al orden
de las pendientes exige \(x<6^N\). Para \(\lambda\ne1\) la pendiente
y el tamaño discrepan, incluido un empate, únicamente si
\[
 |2^j3^p-2^i3^h|\,x\le |2^j c_i-2^i c_B|<6^N.
\]
El primer factor es un entero positivo. Para \(\lambda=1\) la diferencia
es constante. Entre enteros de un mismo resto módulo \(6^N\) sólo
el primer positivo podría alterar la comparación con el centro.


## C. Meter una bola completa en el control de Doan

**Prueba escrita.** Fijados \(2\le D\le R\), se elige una pareja de
[`fabrica`](cruces/CodexBDistanciaElegida.lean#L29) a distancia D.
Con \(m=24+20\lfloor D/2\rfloor+(D\bmod2)\), la subfamilia del padre
65535 se especifica a \(45R+29\) bits y \(45R+43\) tritos y se repite
con paso \(6^N\) en X. Póngase \(Z=(X-1)/2\). Es unidad en 3, y
\(T^{m+2}X=T^{m+1}Z\). Se escoge un ciclo de A con una marca z
congruente con Z módulo Q y mínimo mayor que \((X_0+5)6^{2N}\).
Así \(x=2z+1\) cumple la misma identidad de encuentro. Se deduce
directamente de las primeras \(m+2\) paridades, o sustituyendo en la
igualdad las dos traslaciones de pendientes \(3^m/2^{m+2}\) y
\(3^m/2^{m+1}\). Se puede elegir un Z entero tan grande como sea
necesario en el mismo resto que alcance 1. La existencia en cualquier
progresión se sigue de [`cada`](lean/CodexBFilasEnteras.lean).
Entonces X también llega a 1.

Se añaden a los enteros positivos el ciclo, las soluciones de B
alrededor de x y z y todos sus sucesores. Es un conjunto finito de
puntos nuevos. Todo candidato y alcanza en a lo sumo N pasos a un
sucesor del centro. Sus pasos intermedios también son candidatos.
La órbita de z ya está en el ciclo y la de x entra en él en a lo sumo
\(m+2\le N\) pasos. Todos los puntos añadidos están por encima de
\(X_0\). La unión está cerrada por T y es parte de la rejilla de
denominador d del ciclo, pues esta rejilla contiene los enteros.
Las dos bolas completas siguen presentes y no aparecen vecinos
nuevos al restringir la rejilla a esa unión. Las cinco observaciones
de Doan coinciden con las de los enteros por la misma razón que en
su teorema 5.1. Hay un ciclo adicional, los demás puntos añadidos son
preperiódicos y el conjunto añadido es finito.

En el **ejemplo calculado** basta que ambos centros superen el umbral
de B y que el resto del ciclo supere 40. El ciclo concreto tiene puntos
menores que el umbral de B. Los candidatos alrededor de los centros
superan 40 por B, y el resto de sus sucesores supera 40 por pertenecer
al ciclo. El programa verifica esas dos condiciones por separado.

La construcción también funciona para una lista finita de mapas
alrededor de centros suficientemente altos. Para centros unidad en 3
se pide una marca por mapa en A, a la precisión máxima. Un centro que
es múltiplo de 3 llega en un número finito l de pasos a una unidad en
3. Esto ocurre a más tardar tras quitar sus factores de 2 y tomar el
paso impar. Una vez alcanzada la unidad se conserva. Se pide la marca
para ese sucesor con l tritos extra y se retrocede con la palabra original.
Así se mantiene Q en el centro inicial, porque retroceder una letra
impar cuesta un trito. Para el umbral se escoge la cota inferior de
todo el ciclo tan grande que también queden altos los l predecesores
fijos, todos de pendiente positiva. Se añaden estos tramos al control.

**Cuantificadores.** Para cada radio finito hay un control y un ejemplo.
Los centros y el control pueden cambiar con el radio. No se obtiene
una sola pareja con idéntica cartografía a todo radio. No se construye
un ciclo entero. No se simula una órbita que escape.

## D. Qué prueba del laboratorio sí distingue ese control

**Prueba escrita por aplicación de resultados en Lean.** Considérese
la propiedad de un mundo de que, para cada punto, haya puntos de
tamaño arbitrariamente grande que se reúnan con él a igual tiempo.
En los enteros positivos vale
[`CodexBFilasDescenso.fase`](lean/CodexBFilasDescenso.lean), que da
incluso intervalos de longitud arbitraria a la misma fecha y con el
mismo peso entre sus miembros. En cada control de C, la clase del
nuevo ciclo es finita. Un entero nunca llega a uno de esos racionales.
La propiedad distingue los mundos para **cada** S y \(X_0\), y por
tanto cruza simultáneamente las cinco observaciones de Doan en el
sentido de su definición 5.2. Igual ocurre con la propiedad de
densidad positiva de toda clase por el
[puente de Banthia](puente/CodexBClaseComun.lean#L25).

Esto permite separar la construcción de C, pero una segunda clase
entera podría tener la misma recurrencia que la de 1. De hecho, en
enteros, cualquier clase que existiera contendría también las copias
de los mapas de B en cada progresión suficientemente precisa. El
problema pendiente es relacionar copias lejanas **en el mismo origen**
hasta forzar una cita con un menor o con la clase de 1.

En la comparación con [los muros internos](CodexBMuros.md) conviene
separar tres preguntas. ¿Se conserva el veredicto de la plantilla?
¿Se conserva cada enlace local? ¿Se conservan las reuniones a distancias
sin cota? Los dos primeros controles se pueden pasar. El tercero detecta
la extensión finita. [R115](CodexBDosPesos.md) construye una extensión
infinita que admite además los bloques separados y examina la distancia
entre dos bloques a pesos consecutivos.

