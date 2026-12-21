# Vicuñas y Hormigas · Dos intervalos con los mismos primeros encuentros

[El primer reloj](RELOJ_NATURAL.md) · [La ley conjunta](CLASE_Y_RELOJ.md) ·
[El cambio de escala](PUENTE_ESCALA.md) · [Controles](control/comprobarGemelos.sh)

**Si un padre o una casilla contiene un mínimo de clase mayor que 1,
hay intervalos arbitrariamente largos de dos tipos.** En uno, todos
los enteros pertenecen a una misma clase cuyo mínimo está en la
casilla. En el otro todos pertenecen a una misma clase cuyo mínimo
está fuera. Se pueden exigir a la vez las siguientes condiciones.

1. Sólo una distancia \(D_s\) entre los comienzos en la escala \(2^s\).
   Se puede elegir el mismo \(D_s\) para todas las casillas.
2. Los dos intervalos tienen **la misma lista de primeras fechas
   de encuentro con menores**, posición por posición, con el reloj
   del menor libre. Coinciden también los plazos mínimos del visitante
   para todas las fechas del origen hasta \(64t\), con \(t\) definido
   abajo. La ausencia de visitante cuenta como infinito.
3. Cada intervalo reproduce, en toda casilla fija de orden máximo,
   el número asintótico de esperas largas de F4-355. Entre ellas
   están las casillas resistentes de [F4-295](LIMITE_RELOJ.md).
4. En infinitas escalas hay \(2^{s-O(t^2)}\) o más parejas de
   intervalos así. Sus comienzos están entre \(2^s\) y \(3\cdot2^s\).

También funciona para otras marcas estables bajo el atajo desde un
umbral, siempre que las dos respuestas tengan densidad positiva común
en las progresiones. En ese caso se pide una sola **marca** en
cada intervalo. La prueba produce además una sola clase de reunión
en cada uno, que podría ser la misma si la marca sólo es estable
por encima de un umbral. Esta variante permite controles en los
naturales sin suponer un contraejemplo.

Se usa \(Tz=z/2\) en pares y \((3z+1)/2\) en impares, incluso desde 1.
El primer reloj \(H(x)\) es la menor \(j\ge0\) para la que
\(T^j x=T^d y\), con \(0<y<x,\ d\ge0\), y vale infinito si no existe.
Todo es entero salvo las probabilidades y las cotas reales.
Dos enteros son de la misma clase si sus caminos se encuentran con
relojes libres. El menor de la clase de \(x\) se denota por \(m(x)\).

## Escalas admitidas

Tomar \(t=t_s\) entero, no decreciente, con \(t_{s+1}\le2t_s\) y
\[
 \lceil\log_2(s+2)\rceil\le t_s\le s^{1/25000}
\]
para \(s\) suficientemente grande. La longitud de los intervalos será
\(L=2^t\), y \(L\le D_s\le2^{O(t^2)}\).
En particular, \(t_s=\lceil\log_2(s+2)\rceil\) sirve. Los tamaños
a partir de los cuales se aplican las cotas pueden ser enormes.
En toda la prueba se fija de antemano una lista **finita**
de progresiones de paso \(2^a3^b\). Se pueden incluir los 6800
padres y todas las casillas de los dos cortes. La elección
de una casilla del mínimo para marcar las clases puede ser otra.

## F4-353. Control por primera entrada

En los [seis ejemplos](evidencia/gemelos/controles.csv) se usa la
primera entrada de \(T\) en \([1,100]\). Por ejemplo, los intervalos
de ocho desde 296592 y 591504 se reúnen internamente en 15 pasos
con peso 6, en 6599 y 13160 respectivamente. En cada uno la lista de
\(H\) es \(1,2,0,4,1,0,1,0\). Entran por 64 y 62, y ambos llegan
a 1. La marca cambia y la clase real no cambia.
[Un cálculo](control/intervalosGemelos.py) reúne todos los sitios
vistos hasta procesar el origen anterior. El otro identifica el
menor visitante a los destinos consultados, deteniéndose en cada
camino al caer bajo su inicio. La continuación ya la recorrió un
menor o es la cola de un recorrido tratado. Se incluye el ciclo de 1.
Hay 84 orígenes en los doce intervalos. No se infiere nada asintótico
de este control.

## F4-354. Elegir un cambio sin conocer las clases

Para una lista de comienzos \(z_i=A+D(q+i),\ 0\le i\le N\),
considerar a la fecha \(k\) los estados
\[
                 E_i=(w_k(z_i),T^k z_i).
\]
El peso cuenta impares antes de \(k\). Seleccionar el **primer**
\(i<N\) con \(E_i\ne E_{i+1}\), con centinela \(N\) si no existe.
Si hay a lo sumo dos estados y no es constante la marca de los
comienzos, cualquier par de estados diferentes representa dos
marcas distintas. Se exige que estados iguales den igual marca.
Para las clases esto es automático. Para una marca estable desde
un umbral habrá que mantener los sitios por encima de él.

El índice elegido sólo depende de \(q\bmod 2^k\). Al sumar
\(2^k h\) a \(q\), cada peso se conserva y cada destino aumenta en
\(3^{w_k}D h\). Se conservan las igualdades de los estados completos
en ambos sentidos. En cualquiera de las dos posiciones elegidas,
el índice de la progresión avanza entonces en \(2^k h\).
Módulo \(3^v\) se obtiene cada resto una vez al tomar
\(0\le h<3^v\). La misma fórmula vale con el centinela.
[PrimerCorte](lean/PrimerCorte.lean) y [TritosCorte](lean/TritosCorte.lean)
lo verifican en Lean. No se reclama independencia entre los dos
índices.

## F4-355. Preparar una lista de relojes

Poner \(K=64t,\ U=128t,\ M=2^K3^U\).
Para \(0\le j\le K\) usar \(A_{j,U}\) de [F4-284](RELOJ_NATURAL.md)
y la aproximación de [F4-347](CLASE_Y_RELOJ.md). Para el representante
\(a\) módulo \(M\), cada \(0\le r<L\) tiene una lista prevista de
respuestas a \(H(a+r)>j\), a saber \(A_{j,U}(a+r)\).
En las afirmaciones sobre densidades se dejan crecer los múltiplos de
\(M\). Definir el error condicional
\[
  e(a)=\sum_{r<L}\sum_{0\le j\le K}
   \Pr_{z\equiv a\ (M)}
        \big({\bf1}_{H(z+r)>j}\ne{\bf1}_{A_{j,U}(a+r)}\big).
\]
Las densidades existen por F4-288. Si \(a\) es uniforme en un
período completo,
\[
 \mathbb E e(a)\ll L(K+1)F(\lfloor U\log_2 3\rfloor)
 \ll 2^{-8t},\qquad
 F(n)=2^{-(1-\beta)n}(1+n)^{-3/2},\quad \beta=H_2(\log_3 2).
\]
Aquí \(1-\beta>1/20\). También hay probabilidad
\(O(L F(K)+2^{-8t})=o(1)\) de que en algún lugar esté prevista
la respuesta \(H>K\). Se puede pedir \(e(a)\le 2^{-6t}\),
que toda fecha prevista sea finita y que las respuestas por posición
sean decrecientes en \(j\). Esto último es automático cuando
\(e(a)<1\), pues existe una realización de todas las respuestas.

**Cuántas esperas prescribe la lista.** Simultáneamente para cada
progresión fija \(P\) de las elegidas y \(0\le n\le t-\lceil\sqrt t\rceil\)
se puede exigir
\[
 \#\{r<L:a+r\in P,\ A_{n,U}(a+r)\}
      =L\rho_n(P)+o(LF(n)),                                    \tag{1}
\]
donde \(\rho_n(P)\) es la densidad absoluta de \(P\cap\{H>n\}\).
La pertenencia a \(P\) aquí y en lo sucesivo se lee por su resto,
omitiendo el arranque finito de cada progresión. Se refiere a
\(a+r\) trasladado por el período si fuera necesario. El paso de
\(P\) divide \(M\) para \(s\) grande.

Para verlo sea \(b=t-n\) y \(u=\lfloor b/4\rfloor\). Con
\(A_{n,u}\) en vez de \(A_{n,U}\), la densidad de período difiere
de \(\rho_n(P)\) en \(O(F(\lfloor n+u\log_2 3\rfloor))\).
En el intervalo de longitud \(L\) la fracción de error respecto al
total esperado por período es a lo sumo
\({\rm paso}(P)\,2^n3^u/L\) si éste es positivo, por el período
incompleto. Si es cero, la cuenta es cero. Los dos errores en
unidades de \(LF(n)\) son \(O_P(2^{-c b})\) para algún \(c>0\).
Al pasar a \(U\), el número esperado de posiciones afectadas, con
\(a\) uniforme, es \(O(L F(\lfloor n+u\log_2 3\rfloor))\) por (2)
de F4-347 en los dos cortes. Sumar los errores normalizados sobre
\(b\ge\lceil\sqrt t\rceil\) cuesta \(o(1)\). Por Markov se puede
tomar una cota común que tienda a cero, con probabilidad tendiente
a uno. Esto permite la elección junto con las exigencias anteriores.

En todo \(P\) de orden máximo, (1) da el equivalente
\(L\rho_n(P)\) al crecer \(n\) en ese rango. En los padres se
obtiene también el equivalente para \(H=n\), restando dos fechas y
usando [F4-169](ATOMOS.md). En cada intervalo habrá por tanto
esperas que crecen sin límite a lo largo de las escalas.

### Preservar los dos plazos y reunir el intervalo

Fijado un buen \(a\), tomar \(V=4(K+U)\) y refinar sólo los tritos,
a paso \(2^K3^V\). Hay una subprogresión cuyo error condicional
respecto a las respuestas ya fijadas es a lo sumo \(e(a)\), por
promedio. Elegir su primer representante \(a'\ge1\).

Para todo par \(j\le K,\ d\le k_j=\lfloor\log_2(2^j3^U)\rfloor\),
la existencia de una visita a \(T^j(z+r)\) con reloj **exactamente**
\(d\) es constante en la progresión refinada para todos los comienzos
\(z\ge2^s\), si \(s\) es grande. En efecto, para palabras de pesos
\(w,p\) se busca \(0<y<x\), \(x=z+r\), con
\[
 2^j3^p y=2^d3^w x+2^d B_x-2^j B_y,
 \quad 2^j T^j x=3^w x+B_x,\quad 2^d T^d y=3^p y+B_y .
\]
Cada constante es no negativa y menor que tres elevado a la longitud
de su palabra, por la fórmula afín. Al trasladar \(x\) por el paso,
el cambio correspondiente de \(y\) es \(2^{K-j+d}3^{V+w-p}\),
múltiplo entero de \(2^d\). Por tanto la integridad y las paridades
se conservan. Las comparaciones con cero y con \(x\) tampoco cambian.
Tras quitar denominadores, el término constante tiene valor absoluto
a lo sumo \(2\cdot6^V\), menor que \(2^s\). Un coeficiente lineal
no nulo tiene módulo al menos uno. Cuando es nulo decide sólo la
constante. El argumento admite traslados en ambos sentidos.
Si las respuestas previstas son correctas, para \(H\le j\)
hay visita hasta \(k_j\) por F4-284, y para \(H>j\) no hay ninguna.
Así queda fijado el menor reloj del visitante a **cada** fecha
\(j\le K\).

Por último, para \(z=a'+2^K3^V q\) las imágenes del bloque en
la fecha \(K\) son formas \(3^w v+B\), con \(v=3^V q\) y
\(B=T^K(a'+r)\). Todas caben en la
[lista creciente de fase 3](../zorro20261213/cruce20261218/LISTAS.md)
\(\mathcal A_h=\{(w,B):0\le w\le h,\ 0\le B<2^h\}\) para un
\(h=O(t)\), pues \(Tz\le2z\). Por su cota
\(\sqrt l\,\mu_1(\mathcal A_h,l)\le C h\), existe una palabra de
\(l=O(t^2)\) bits que las deja en un solo estado. Elegir el resto
de \(q\) que la realiza, posible porque \(3^V\) es impar.
Se obtiene una progresión de comienzos
\[
 A_s+D_s q,\quad 1\le A_s\le D_s,\quad D_s=2^{K+l}3^V,
                      \qquad \log_2 D_s=O(t^2).                \tag{2}
\]
Cada intervalo de longitud \(L\) que empieza en ella se reúne en
un sitio común con un solo peso tras \(K+l\) pasos.

**Por qué el último ajuste conserva el error condicional.**
Para \(v\ge V\) las respuestas \(A_{j,v}\) usan sólo los primeros
\(j\) bits y \(v\) tritos. En la subprogresión (2) las proporciones
de desacuerdo con las previsiones son las mismas que antes de
ajustar los bits, pues se recorren todos los tritos restantes.
También son válidas al pasar al límite por (2) de F4-347 con la
escala fijada. Más precisamente, los desacuerdos en \(A_{j,v}\)
con \(A_{j,U}\) son sólo retiradas por un reloj más largo.
Todo desacuerdo así persiste al pasar al reloj libre, como se ve
tomando representantes grandes. Por tanto su suma de proporciones
en (2) ya es a lo sumo \(2^{-6t}\) para cada \(v\ge V\).

## F4-356. Un cambio observado con ambos relojes correctos

Tomar \(u\) uniforme en \([1,2)\), \(x_s=\lfloor2^s u\rfloor\).
En cada escala usar la lista de comienzos
\[
 z_i=A_s+D_s(q_s+i),\quad q_s=\lfloor x_s/D_s\rfloor+1,\qquad
                            0\le i\le N_s .                     \tag{3}
\]
Se admite cualquier \(N_s\ge1\) prefijado con
\(\log_2 N_s=O(t_s^2)\). En particular todas las distancias a
\(x_s\) son positivas y menores que \(R_s=D_s(N_s+5)=2^{O(t_s^2)}\),
incluyendo un intervalo adicional después del último comienzo.

**Afirmación.** Para casi todo \(u\), desde cierta escala, si los
comienzos de (3) tienen distintas marcas, el par adyacente elegido
en F4-354 con \(k=\lfloor s/2\rfloor\) tiene distintas marcas y
sus dos intervalos cumplen todas las previsiones de F4-355.

*Dos estados.* El [teorema de la lista creciente](../zorro20261213/cruce20261218/LISTAS.md)
para divisor de plazo 2 se aplica a todos los desplazamientos
\(0\le b<R_s\) de \(x_s\), porque
\(\log_2 R_s=O(s^{2/25000})=o(s^{1/10000})\). Para las formas
\(x_s+b\), la igualdad de estados del lector es exactamente la
igualdad de los pares de F4-354. A igual peso el término debido
a los bits altos del parámetro es común. Las excepciones tienen
suma de recíprocos finita, así que por F4-349 desaparecen finalmente
en casi todo recorrido. Si la marca se conserva sólo desde un
umbral, en los primeros \(k\) pasos todavía se está por encima
de él, ya que \(Tz\ge z/2\). Lo mismo vale para la reunión interna
de cada bloque, de plazo \(O(t^2)\).

*Error al elegir las posiciones.* Poner \(v=\lfloor s/20\rfloor\),
mayor que \(V\) para \(s\) grande. Mantener fijos los restos de
\(x_s\) módulo \(P_s=D_s2^k\). Al sumar \(P_s\) a \(x_s\),
\(q_s\) aumenta en \(2^k\), por lo que la posición elegida en
la lista es la misma. En un período de \(3^{v-V}\) incrementos
los tritos restantes del índice de cada comienzo se recorren
exactamente una vez, por F4-354. Esto da para cada extremo,
incluido el caso del centinela, la proporción completa de cada
desacuerdo con \(A_{j,v}\) en la progresión (2).
El coste total de alguna discrepancia para cualquier \(r<L\) y
\(j\le K\), en cualquiera de los dos intervalos, es a lo sumo
\[
              2\cdot 2^{-6t}+O(P_s3^{v-V}/2^s).
\]
En el último período incompleto por resto de \(P_s\) se puede
perder todo el período. El segundo término decrece exponencialmente
en \(s\), y el primero es sumable por la cota inferior para \(t\).
El centro \(x_s\) es uniforme en su octava. **No se ha pagado una
unión sobre las \(N_s\) posiciones** en este paso.

*De \(v\) al reloj libre.* En los enteros entre \(2^s\) y
\(2^{s+2}\), para cada \(j\le K\), la fracción con respuesta
\(A_{j,v}\) distinta de \(H>j\) es \(O(2^{-c s})\) con algún
\(c>0\) absoluto. Usar (2) de F4-347, la periodicidad de
\(A_{j,v}\), su inclusión del suceso verdadero para esos tamaños
y el error de F4-288 en las dos octavas, como en F4-348.
El período es a lo sumo \(2^K3^v\). Aquí sí se puede sumar
sobre todo desplazamiento inferior a \(R_s\) y todo \(j\le K\),
pues \((K+1)R_s=2^{o(s)}\). Resulta otra serie convergente.
La suma de todas las probabilidades de fallo es finita, que
prueba la afirmación sin independencia entre escalas.

## F4-357. Cuántos intervalos obliga a tener una clase nueva

Elegir una marca de dos valores, ambos con densidad positiva común
en las progresiones. Para una casilla que tenga un mínimo mayor
que 1 se usa la pertenencia de \(m(z)\) a la casilla. Si se incluye
el 1 por convención, separarlo. La
[ley del mínimo](../zorro20261213/cruce20261218/LEY.md) da las
dos masas positivas.

**Ver ambas marcas.** El primer comienzo de (3) lleva cada marca
infinitas veces para casi todo \(u\). En efecto, en cualquier
intervalo fijo de \(u\) cada comienzo de la progresión tiene
preimagen de longitud \(D_s/2^s\), salvo los extremos. El error
por esos extremos tiende a cero. En la cuenta entre los dos
extremos de índices se restan dos tramos iniciales, de longitud
comparable con \(2^s/D_s\) para cada intervalo fijo de longitud
positiva. Como \(D_s=2^{o(s)}\), se aplica el
[teorema de progresiones variables](../zorro20261213/cruce20261218/PROGRESIONES.md).
La integral de la marca en el intervalo tiende a su masa por la
longitud. La aproximación por intervalos de F4-349 da el resultado.

**Pasar de una escala a otra.** Aplicar [F4-351](PUENTE_ESCALA.md)
a las dos progresiones (2) en \(s,s+1\), usando módulo
\(D_sD_{s+1}\), con paso resultante \(S_s=2^{O(t_s^2)}\).
Tomar \(N_s=8(S_s+S_{s-1}+1)\) en (3) para las escalas grandes.
En el enlace elegir el primer miembro en
\((x_s+2S_s,x_s+3S_s]\). El segundo difiere de su doble en
menos de \(2S_s\). Como \(x_{s+1}=2x_s+e,\ e=0,1\), ambos son
miembros de las respectivas listas, incluyendo la restricción
inferior sobre \(q_s\). En efecto \(S_s\) es múltiplo de ambos
pasos, y los comienzos elegidos superan el centro en más de un
paso de su lista. Sus marcas coinciden por el encuentro.
Los plazos del enlace son \(O(t_s^2)\), suficientes también
para marcas estables sólo por encima de un umbral.

Si todas las listas fuesen finalmente constantes en marca, los
enlaces darían una sola marca desde cierto punto, en contradicción
con la recurrencia de ambas. Así hay infinitas listas con cambio.
Por F4-356 se ven infinitas parejas de bloques con las condiciones
anunciadas.

**Recuento.** Sea \(C_s\) el número de pares que cumplen esas
condiciones, con comienzos \(z,z+D_s\) de (2) dentro de
\([2^s,3\cdot2^s]\). Cada par elegido en (3) tiene a lo sumo
\(R_s\) centros posibles. Por tanto
\[
                   \sum_s C_s R_s 2^{-s}=\infty .
\]
De otro modo casi todo \(u\) sólo vería finitos pares. En infinitas
escalas \(C_s\ge2^s/(s^2 R_s)=2^{s-O(t_s^2)}\).
Esto termina la prueba. Para una partición finita en más de dos
grupos, el grafo **no orientado** de los pares cuya serie diverge
es conexo por el mismo razonamiento aplicado a cada corte.

### Consecuencia para el objetivo y límite

El retiro de una casilla que no contiene 1 equivale a que la serie
anterior converja para las parejas con un mínimo de dentro y otro
de fuera. Si está retirada, todos los sumandos son cero. Si no lo
está, la prueba exige cambios aun después de imponer los acuerdos
de fechas y los recuentos. Los inicios de los intervalos son
observadores, no se ha demostrado que sean los propios mínimos. La
condición que queda por controlar exige conocer **qué clase** se
alcanza después de todos los acuerdos locales. El ensayo por primera
entrada muestra que las hipótesis válidas también para una marca
estable sólo desde un umbral no bastan por sí solas.

F4-353 es un control externo. F4-354 tiene
[evidencia de núcleo y axiomas](evidencia/gemelos/axiomas.txt).
F4-355 a F4-357 son pruebas escritas, con (1) y (2) asintóticos
sin umbral numérico evaluado. No se ha retirado una casilla por
este criterio.

```bash
bash control/comprobarGemelos.sh
```
