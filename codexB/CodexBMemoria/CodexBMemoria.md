# Codex B · Alternar bits y tritos con memoria finita

20 de diciembre de 2026 · HP · [Árbol común de Astra](../../depuracion/fase4_20261218/ARBOL_COMUN.md) · [Espera en los enteros](../../depuracion/fase4_20261218/RELOJ_NATURAL.md) · [Cotas por padre](../CodexBNatural/CodexBNatural.md)

**Resultado.** Una regla puede elegir después de cada consulta si
lee el siguiente bit del parámetro o su siguiente trito. Los lee de
menor a mayor posición en cada base. Al detenerse ha de certificar
todo el prefijo leído. Si cada certificado garantiza un plazo del
origen o alguna de las esperas cortas de la sección 1, **ninguna
regla determinista de estados finitos termina para todos los
naturales en las casillas indicadas más abajo**. Puede escoger un
certificado distinto en cada prefijo terminal. La restricción de
memoria se refiere a decidir la parada y la lectura siguiente.

Con memoria arbitraria también hay una limitación. Para cada k
hay un prefijo alcanzable en el que **todas** las respuestas posibles
durante k consultas más mantienen abierta la prueba de ese tipo,
incluso si se alternan las bases según cada respuesta. Cada una de
esas historias finitas se realiza con enteros positivos.

Esto refuerza la obstrucción de [F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
para ciertos algoritmos de búsqueda sin fecha final prefijada.
No excluye una prueba con memoria creciente o con una regla de
reunión cuya espera sea de orden máximo. Tampoco produce un entero
que espere para siempre.

## 1. Qué se exige al detenerse

Usar \(T(x)=x/2\) en par y \((3x+1)/2\) en impar, aun después de
1. Poner \(H(x)=\min\{j:\exists\,0<y<x,\ \exists d\ge0,\ T^dy=T^jx\}\),
con mínimo vacío infinito. Definir
\[
  \alpha=\log_3 2,\qquad
  \beta=-\alpha\log_2\alpha-(1-\alpha)\log_2(1-\alpha),\qquad
  F(n)=2^{-(1-\beta)n}(1+n)^{-3/2}.
\]
Para una progresión P, sea \(D_P(n)\) la densidad relativa en P
con \(H>n\). Existe por [F4-288](../../depuracion/fase4_20261218/RELOJ_NATURAL.md).

Un terminal aquí garantiza socio positivo menor a todos los
miembros y \(D_P(n)=o(F(n))\). Incluye, por ejemplo,

* cualquier cota finita del reloj del origen en ese terminal,
  aunque varíe entre terminales y el reloj del socio quede libre,
* los dos auxiliares de [F4-236](../../depuracion/fase4_20261218/UN_SIGNO.md)
  desde cualquier fecha fija J en una progresión con esas paridades.
  La espera es a lo sumo \(J+2+\nu_2(T^Jx+1)\) y la cola es
  \(O_P(2^{-n})\), por la pendiente impar después de quitar una
  potencia fija de dos. [F4-296](../../depuracion/fase4_20261218/FECHA_DOBLE.md)
  distingue esta espera de una cota común,
* una partición finita adicional en progresiones con garantías
  de esos tipos. También vale al restringir un certificado a
  una subprogresión de índice finito.

La condición se impone en cada terminal por separado. No se
presupone una constante uniforme ni un algoritmo para demostrar
la cota de densidad. Se leen los ceros superiores de un natural
igual que los otros dígitos. Una marca externa que indique el fin
de la escritura cambiaría el problema, pues un prefijo con tal
marca podría especificar un único entero.

## 2. Un producto de prefijos que impide esos terminales

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia
\(t=t_0+2^K3^b v,\ v\ge0\). Sea \(J=16+K\), con peso W según las
primeras J paridades. Supóngase \(3^W>2^J\) y medida ternaria
positiva de v con S a toda precisión. S es la ausencia de
pases a todas las bandas de [F4-261](../../depuracion/fase4_20261218/CEROS_AISLADOS.md).
También basta contener una subprogresión de este tipo.

Hay un árbol de prefijos binarios A de v y un conjunto cerrado C
de sus tritos, de medida positiva, con estas dos propiedades.

1. Desde cada nodo de A se alcanza, para cualquier k, algún
   descendiente con las \(2^k\) continuaciones en A.
2. Para cada prefijo de A y cada prefijo ternario en el que C
   tenga medida positiva, la progresión P de la pareja satisface
   \(D_P(n)\gg_P F(n)\). Por tanto ese par no puede ser terminal.

En efecto, aplicar el lema de [F4-265 y la iteración de F4-266](../../depuracion/fase4_20261218/ARBOL_COMUN.md),
asignando a las exclusiones una suma inferior a la masa de S inicial.
Se conserva un mismo conjunto de tritos de medida positiva para
todos los extremos construidos. Se puede tomar una parte compacta
de medida positiva. Pasar de paridades a bits del parámetro conserva
los prefijos y los bloques completos, pues la pendiente binaria tras
el corte es impar. Todo prefijo binario se prolonga hasta un extremo
con S en los tritos conservados. Al pasar a esa subprogresión el
cambio de coordenada ternario tiene pendiente unidad. Así se aplica
[F4-288, subclase con bandas libres](../../depuracion/fase4_20261218/RELOJ_NATURAL.md#una-subclase-con-bandas-libres)
en el extremo con la restricción ternaria. Volviendo a la progresión
anterior sólo se pierde un factor fijo del índice.

A cada prefijo ternario y asignar su masa condicional \(d(y)\)
en C. Está entre 0 y 1 y es la media de los tres hijos. Desde
\(d(y)>0\) se puede alcanzar una masa condicional mayor que
cualquier \(r<1\) siguiendo masas positivas. Para verlo, aproximar
el compacto dentro del prefijo por la unión decreciente de los
cilindros de cada nivel que lo tocan. Si todas sus masas condicionales
fueran a lo sumo r, al pasar al límite resultaría
\(0<\mu(C\cap y)\le r\mu(C\cap y)\).

## 3. El argumento adaptativo

Decir que un par \((x,y)\) de prefijos está protegido cuando
\(x\in A,\ d(y)>0\). En esta sección x e y son prefijos.
Seguir el orden de lectura elegido por la regla, fijando un orden
arbitrario después de cualquier parada. Cada par alcanzado admite
todos los hijos de la base consultada. El teorema chino del resto
realiza cualquier pareja de prefijos en una progresión de naturales.
Salir del producto protegido es definitivo.

Supongamos que desde cada par alcanzado hay **algún** camino de a
lo sumo k lecturas que sale del producto. Poner \(r=1-3^{-k}\).

* Si x tiene un bloque binario completo de k niveles,
  \(d(y)\le r\) para cada pareja alcanzada con x. En efecto,
  una salida corta necesita un prefijo ternario de masa cero.
  Su coste relativo es al menos \(3^{-k}\).
* Para un x fijo de A, supóngase \(d(y)\le r\) en todos sus
  pares alcanzados que piden bit. Lo mismo vale en todos sus
  pares alcanzados. Si hay alguno, tomar U como supremo de las
  masas en los pares alcanzados con ese x. Seguir una salida
  corta hasta el primer pedido de bit o hasta masa cero. En ese
  punto \(d\le r\). En cada consulta ternaria el déficit
  \(U-d\) de un hijo es a lo sumo tres veces el del padre,
  porque los déficits son no negativos y se promedian.
  Si \(U>r\) se obtiene \(U-d(y)\ge (U-r)3^{-k}\) en todos
  los pares alcanzados con x, contradiciendo el supremo.
* Si un hijo binario de x tiene la cota en todos sus pares,
  la tiene x al pedir bit, pues se puede responder con ese hijo
  y conservar el prefijo ternario. Por el punto anterior la cota
  pasa a todos los pares con x. Retrocediendo por un camino a un
  bloque binario completo, vale en cada x de A.
* Desde cualquier par protegido se puede conseguir una consulta
  ternaria sin salir antes del producto. Elegir el camino binario
  a un bloque completo mientras se pidan bits. Si se llega al
  bloque, seguir una salida corta hasta la primera consulta ternaria.
  Tiene que haberla, pues el bloque sólo con bits no permite salir.
  Se puede responder con cualquier trito que conserve masa positiva.

El último punto permite alcanzar una masa superior a r siguiendo
el camino ternario de la sección 2. Contradicción. Por tanto para
cada k existe un par alcanzado que no permite salir en k consultas.
Este paso sólo usa la propiedad de los bloques y la media de los
tres hijos. No supone que la regla tenga que leer ambas bases
infinitas veces ni que las consultas sean independientes.

[CodexBMemoria.lean](CodexBMemoria.lean) demuestra este argumento
en el núcleo, en particular propaga, limite, pideTrito y
bloquesAdaptativos. Se separan los supuestos sobre A y C de la
aplicación escrita a Collatz.

## 4. Por qué los estados deben crecer

Si una máquina de estados finitos terminara en todo natural,
cada estado alcanzado permitiría alguna continuación finita hasta
un terminal. En efecto, basta tomar un entero de la progresión que
realiza el prefijo. Copiar los dígitos consultados desde ese estado
conserva las decisiones futuras. Desde cada estado alcanzado elegir
un camino corto y tomar el máximo de sus longitudes. Todos los
prefijos alcanzados tendrían entonces una salida del producto
protegido a esa distancia como máximo. Esto contradice la sección 3.
[CodexBEstados.imposible](CodexBEstados.lean) verifica el argumento,
incluso con la condición más débil de alguna continuación terminal
desde cada estado alcanzado.

El resultado se conserva si la máquina se diseñó para el parámetro
original t y se restringe a una subprogresión \(t=c+mv\). En cada
base \(a=2,3\) basta un acarreo independiente, iniciado en c.
Al leer un dígito i de v se emite \((s+mi)\bmod a\) y el nuevo
acarreo es \(\lfloor(s+mi)/a\rfloor\), acotado por \(\max(c,m)\).
El valor de cada prefijo de v determina los dígitos emitidos.
Se puede usar una máquina distinta en cada casilla.

**Otra lectura.** Incluso con una sola base entera fija \(a\ge2\)
en lugar de las dos cintas, hay bloques completos de cualquier
longitud en prefijos protegidos. Factorizar \(a=2^i3^j c\) con
\(\gcd(c,6)=1\). Para un bloque de k dígitos y \(i>0\), elegir un
bloque binario de al menos \(ik+i\) bits a una profundidad tan
grande como se quiera y ajustar su inicio a un múltiplo \(im\).
Si \(j>0\), a profundidad \(jm\) elegir un prefijo ternario con
masa mayor que \(1-3^{-jk}\). Se consigue a toda profundidad grande
por la media. Si algún exponente es cero, se conserva el prefijo vacío
en la base correspondiente. La parte de módulo \(c^m\) se elige
libremente. Las progresiones adicionales módulo \(c^{m+k}\) conservan
la misma densidad relativa para \(H>n\). En efecto, los ensayos
periódicos de precio de [F4-283 a F4-288](../../depuracion/fase4_20261218/RELOJ_NATURAL.md)
sólo usan factores 2 y 3, y sus densidades pasan al límite.
Así se realiza un bloque de \(a^k\) extensiones, todas incompatibles
con un terminal de la sección 1. Por la misma razón cualquier prueba
con esa clase de terminales que lee una sola base exige memoria sin
cota. Se sigue leyendo de menor a mayor posición.

## 5. Dónde se aplica

* En los 6800 padres, por las subprogresiones del árbol común.
* En cada uno de los cinco padres de peso inicial 16, en más de
  100 casillas por mil millones para 373 bits y cualquier b fijo
  de tritos. Sirven las cotas de [F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
  o la columna central de [la ventana explícita](../CodexBNatural/CodexBNatural.md).
  Cada una de las casillas seleccionadas contiene una parte de
  medida ternaria positiva con S a toda precisión.
* En las casillas de los [102000 primeros huecos](../CodexBPlazo/CodexBPlazo.md)
  a 373 bits y b de 0 a 14, por sus subprogresiones con reserva.
  Se usa el mismo testigo de 287983 a fecha 687 de esa ficha.

Las cifras de los padres y la existencia del producto en cada
aplicación son externas al argumento formal. Una prueba por fórmulas
que mira el tamaño completo del entero, o mantiene un contador sin
cota, no está incluida en el modelo de estados finitos.

[Versión y axiomas](CodexBLean.txt). Reproducción desde el HP con
el proyecto local ya instalado de Lean 4.35.0-rc2 y Mathlib.

```bash
python3 -I -B "$HOME/lab_A/codexB/CodexBMemoria/CodexBFormal.py" \
    --mathlib "$HOME/trabajoB/mathlib" --temporal "$HOME/trabajoB"
```
