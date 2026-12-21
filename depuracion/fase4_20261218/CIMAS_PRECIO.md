# Perdices y Leonas · La espera alrededor de un origen fijo

[Estado](ESTADO.md) · [Espera en los naturales](RELOJ_NATURAL.md) ·
[Regresos](REGRESOS.md) · [Control](control/comprobarCimas.sh)

**Una órbita sin repetición existe si y sólo si hay un natural
\(x>1\) alrededor del cual toda progresión conserva el orden
máximo de las esperas.** El origen es el mismo para todos los
módulos, incluso si se piden a la vez más bits y más tritos.
Bastan esperas finitas, excluyendo al propio \(x\).
La equivalencia deja pendiente decidir cuál de las dos situaciones
se da y permite ciclos no triviales en ausencia de fugas.

En un par usamos \(Tz=z/2\), en un impar \(Tz=(3z+1)/2\),
también en 1. Los sitios, relojes y pesos son enteros.
\(w_j(x)\) cuenta los impares en las primeras \(j\) entradas.
El reloj del origen se define por
\[
 H(x)=\min\{j\ge0:\exists\,0<y<x,\ d\ge0,\ T^d y=T^j x\},
 \qquad \min\varnothing=\infty .
\]
Para \(P=x+m\mathbb N,\ m\ge1\), sea \(D_P(n)\) la densidad
relativa de \(H>n\) en el parámetro de esa progresión. La
existencia y la cota superior \(D_P(n)\ll_P F(n)\) vienen de
[F4-288](RELOJ_NATURAL.md), donde
\[
 \alpha=\log_3 2,\qquad \beta=H_2(\alpha),\qquad
 F(n)=2^{-(1-\beta)n}(1+n)^{-3/2}.
\]
\(H_2\) es la entropía binaria en bits. Llamaremos orden máximo
a la estimación bilateral \(D_P(n)\asymp_P F(n)\). Las constantes
pueden depender de la progresión.

## F4-312 y F4-313. Elegir por coste

Entre todas las parejas \((x,j)\) con \(x\ge1,\ j\ge0\) y
\(Z=T^j x\ge U\) para \(U\ge1\), minimizar en orden lexicográfico
\[
   (A_j(x),x),\qquad A_j(x)=2^j(Z+1)/3^{w_j(x)}.
\]
Sea \(R(U)\) el primer componente mínimo. El precio de un camino
es \(G_j(x)=3^{w_j(x)}/2^j\). El coste \(A\) arranca en \(x+1\),
se mantiene en cada paso impar y aumenta en \(1/G_j\) en el
paso par desde la fecha \(j\). El candidato \((U,0)\) permite
limitar los inicios a \(x\le U\). De cada inicio basta la primera
llegada, de fecha menor que \(U\) pues antes de ella los sitios
son distintos en \([1,U)\). Tomamos la primera fecha también
para desempatar la tabla.

Para \(U=3^k-1,\ k>0\), la racha de \(k\) impares desde
\(2^k-1\) da coste \(2^k\). Así, poniendo \(W=w_j(x)\),
\[
  x+1\le R(U)\le 2^k,\qquad
  2^j3^k\le 2^k3^W,\qquad 2^j<3^W,\quad j\ge k.
\]
En la última desigualdad se ha usado \(W\le j\). Si \(k\ge2\)
el inicio es mayor que 1.

Recordar las [bandas](CEROS_AISLADOS.md)
\(I_h(Z)=[3^h(Z+1)-2^h,3^h(Z+1))\), \(h\ge0\).
Un pase a \(V\in I_h(Z)\) es una llegada \(T^d y=V\)
con \(p=w_d(y)\) y
\[
 \lambda=2^{d-j}3^{W+h-p}\le1,\qquad
 \lambda=1\ \Longrightarrow\ y<x .
\]
En precisión \(u\) se exige además \(p\le W+h+u\).
\(S_u\) significa que no hay ningún pase a esas bandas.
Escribimos \(S_\infty=\bigcap_{u\ge0}S_u\).

**Cada mínimo cumple \(S_\infty\).** En efecto, \(V\ge Z\ge U\)
y \(V+1\le 3^h(Z+1)\). El visitante es positivo porque 0 se
queda en 0. Por tanto
\[
      A_d(y)\le\lambda A_j(x)\le A_j(x).
\]
En igualdad habría ganado \(y\) por orden de los orígenes.
El argumento escrito sirve incluso en \([Z,3^h(Z+1))\).
[MinimoCima](lean/MinimoCima.lean) verifica la existencia, las
cotas y la exclusión para las bandas indicadas.

**Control de la elección.** Un [barrido por inicio y una cola por
coste](control/cimasPrecio.py) dan los mismos
[77 intervalos](evidencia/cimas/minimos.csv) con 22 inicios,
hasta \(U=12\,324\,038\,948\). El último empieza en
\(8\,601\,188\,877\) y lo gana \(270271\) en 124 pasos, 88
impares. Se impuso coste a lo sumo \(524289\) y altura de
seguridad \(2^{48}\), que no se alcanzó. Se incluyen los
\(3^k-1\) para \(1\le k\le21\). En el barrido se puede cortar
una caída bajo el inicio y cualquier repetición. En la cola
basta la primera extracción de cada sitio. Desde el mismo sitio
el cociente de los costes se mantiene al avanzar, así que el
menor coste y el desempate se conservan. El primer recorrido
también omite alturas ya ganadas a coste a lo sumo \(x+1\)
por un inicio anterior. El cálculo es externo.

## F4-314. De un solo entero a todos sus entornos ternarios

Fijar un entero \(x>0\), una fecha \(j\ge16\), \(3^W>2^j\) y
suponer \(S_\infty\) en ese mismo entero a fecha \(j\).
Entonces, para **cada** \(b\ge0\),
\[
                    D_{x+2^j3^b\mathbb N}(n)\asymp_{x,j,b} F(n).
                                                               \tag{1}
\]
Importa justificar la medida positiva. Un punto de la línea
ternaria libre a toda precisión podría en principio tener
medida nula en todos sus entornos.

Escribir \(A=A_j(x)\). Para \(u\ge1\) tomar los centros
\[
 p=w_d(y)=W+h+u,\qquad T^d y\in I_h(Z),\qquad
       \lambda_d=2^{d-j}/3^u .
\]
Aquí \(0<y<A\lambda_d\) por \(3^p y\le2^d T^d y\).
Se tiene \(\lambda_d>1\) por \(S_u\) y porque
\(2^d=2^j3^u\) es imposible. Es la separación que en
[Espera libre, sección 3](ESPERA_LIBRE.md) se obtuvo para
representantes con una condición adicional de orden físico.
Aquí basta la ausencia de pases.

En \(x+2^j3^u q\) los primeros \(u\) tritos absolutos se
mantienen. El destino es \(Z+3^{W+u}q\). Si en una precisión
mayor hay pase, cortar en sentido inverso al consumir
\(W+h+u\) impares. El sitio del corte es \(y+2^d q\) para
uno de los centros. La inversión restante ha de ganar al menos
\(\lambda_d\). La traslación y el corte, incluida la no
negatividad al retirar el múltiplo de \(2^d\), están en
[CentroCima](lean/CentroCima.lean). Basta aplicar estas reglas
a representantes naturales de cada cilindro finito.

En Haar ternaria de \(q\), para cada centro el coste de esa
posibilidad es a lo sumo \(\lambda_d^{-2}\). El paso \(2^d\)
es una unidad. Al parar las palabras inversas en el primer
cruce de la ganancia, la masa de legalidad \(3^{-i}\) de una
palabra de \(l\) pasos e \(i\) impares, multiplicada por el
cuadrado de la ganancia, es \((3/4)^i(1/4)^{l-i}\).
Las palabras de primer cruce forman una anticadena. Véase la
versión finita en [ColaInversa](lean/ColaInversa.lean). Basta
pasar al límite creciente de los plazos de la inversión.
Para \(\lambda_d>M>1\) el coste conjunto no excede
\[
   \sum_{d:\lambda_d>M}\frac{A}{\lambda_d}\le\frac{2A}{M},
\]
pues cada \(d,y\) fija \(h\).

Los \(u\) con algún centro de \(\lambda_d\le M\) tienen densidad
cero. En efecto sólo hay que tratar los enteros \(0<y<AM\).
Fijar uno. La sucesión \(P_i(y)=2^i T^i y/3^{w_i(y)}\) crece
en los impares y es constante en los pares. Si hay centros
para infinitos \(u\), sus \(d\) tienden a infinito y
\[
 P_d(y)=A\lambda_d\left(1-\frac{e}{3^h(Z+1)}\right),\qquad
                             1\le e\le 2^h .
\]
Por tanto \(P_i(y)\) tiene límite finito positivo. Una vuelta
positiva conlleva al menos un impar y multiplica \(P\) por una
constante mayor que uno en cada vuelta. La órbita es entonces
inyectiva, así que \(h\to\infty\). Se deduce que
\(\lambda_d\) converge para ese \(y\). Módulo uno las fases
\(u\log_2 3\) se acercan a un punto fijo. Para cada \(L\) cabe
tomar un arco alrededor de ese punto que contenga a lo sumo
una de \(L\) rotaciones consecutivas, por irracionalidad.
La densidad superior es a lo sumo \(1/L\) para todo \(L\).
La unión sobre los \(y\) es finita.

Así, para cada \(\varepsilon>0\), salvo un conjunto de \(u\)
de densidad cero, la fracción ternaria con \(S_\infty\) en la
subclase de paso \(2^j3^u\) es al menos \(1-\varepsilon\).
En particular hay medida positiva dentro de cualquier precisión
\(b\) escogiendo \(u\ge b\). El lema de prolongación
[F4-265](ARBOL_COMUN.md) y la transferencia de
[F4-288](RELOJ_NATURAL.md) dan (1).

También vale para \(x+m\mathbb N\) con \(2^j\) divisible por
la parte binaria de \(m\). Se puede bajar la profundidad por
inclusión y densidad relativa positiva de la subprogresión.
Para un factor coprimo con 6 la densidad relativa queda igual.
En efecto, en la fórmula (4) de F4-288 cada aproximante tiene
período \(2^n3^u\). Aplicar el teorema chino del resto en cada
aproximante antes del límite. Esta última observación coincide
con el control de [Codex B](../../codexB/CodexBMemoria/CodexBMemoria.md).

**Esperas finitas.** Para cada una de estas \(P\) se pueden
fijar enteros \(a,Q_0\ge1\) tales que para \(Q\ge Q_0\) entero
y \(n\) grande hay
\[
  \asymp_P Q\,2^n F(n)
\]
enteros de \(P\) en \([Q2^n,2Q2^n)\) con \(n<H\le n+a\).
En la densidad relativa restar la cota superior en \(n+a\)
de la inferior en \(n\), tomando \(a\) suficientemente grande.
Para ambas fechas el error de (1) de F4-288, dividido por
\(Q2^n F(n)\), tiende a cero uniformemente en \(n\) al crecer
\(Q\). Se usa \(m\) fijo y \(\lfloor\log_2 Q\rfloor\ge a\).
Se puede omitir \(x\) en este enunciado.

## F4-315. Fugas, ciclos y mínimos

Las siguientes condiciones son equivalentes.

1. Hay una órbita positiva sin repetición.
2. \(R(3^k-1)\) está acotado para \(k\ge1\).
3. Existe \(x>1\) en los 6800 padres tal que para cada \(m\ge1\)
   se cumple \(D_{x+m\mathbb N}(n)\asymp_{x,m} F(n)\).
4. Existe \(x>1\) tal que para cada \(k\) los valores **finitos**
   de \(H(x+2^k q)\), \(q\ge1\), no tienen cota.

**1 implica 2.** En los naturales una órbita sin repetición
tiende a infinito. Por [F4-52](REGRESOS.md), en esa órbita
\(\sum_i1/T^i y<\infty\). El producto
\[
 P_j(y)=y\prod_{\substack{i<j\\T^i y\ {\rm impar}}}
                    (1+1/(3T^i y))
\]
está acotado y \(A_j(y)=P_j(y)(1+1/T^j y)\) también.
Esa sola trayectoria da un techo común para el mínimo a
todas las alturas.

**2 implica 3.** Todo inicio ganador queda bajo una misma
constante pues \(x+1\le R\). Hay un \(x\) que gana para
infinitos \(k\), con \(j\ge k\) y \(S_\infty\). Para cada
\(m\) basta una de esas fechas suficientemente grande y (1).
Si hubiera un pase directo en alguna fecha y precisión, se
prolongaría con el mismo precio relativo hasta cualquiera de
esas fechas posteriores, imposible por \(S_\infty\). Así \(x\)
es un [permanente](../zorro20261213/victus3_20261218/PERMANENCIA.md)
y está entre los 6800 restos por la reducción de fase 3. Los
mínimos de las cimas pueden cambiar de dueño. El argumento usa
uno que aparece infinitas veces y no exige conocerlo de antemano.

**3 implica 4.** La estimación de orden máximo da esperas
arbitrariamente largas y finitas, incluso en los intervalos
anteriores. Eliminar un origen no cambia la densidad.

**4 implica 1.** Si \(T^{i+c}x=T^i x=z\) con \(c>0\), sea
\(p=w_c(z)\). Por el piso \(3^p z\le2^c z\) y la paridad de
las dos potencias se tiene \(3^p<2^c\). Para cada \(q\ge1\)
\[
 T^{i+c}(x+2^{i+c}q)=T^i(x+2^i3^p q),\qquad
                0<x+2^i3^p q<x+2^{i+c}q .
\]
Ese \(k=i+c\) contradice 4. En \(q=0\) los orígenes coinciden.
Si \(x\) fuese el mínimo de una clase cíclica, su propio
\(H(x)\) sería infinito. De ahí la importancia de la excepción.

**Versión con mínimos.** Para \(k\ge16\) definir
\[
 m_{\rm todos}(k)=\min\{x>1:\quad
       \forall b\ge0,\quad D_{x+2^k3^b\mathbb N}(n)\asymp_{x,k,b}F(n)\}.
\]
Se cumple incondicionalmente
\[
      m_{\rm todos}(k)\le R(3^k-1)-1\le2^k-1.
\]
Aplicar (1) al ganador, usando \(j\ge k\).
El mínimo no decrece con \(k\) por inclusión de progresiones.
Para cada \(k\) coincide con el límite de los mínimos a \(b\)
fijo cuando \(b\to\infty\), pues son enteros crecientes en
sentido amplio y acotados. Al estabilizarse el mismo inicio sirve
para todas las precisiones. No se da un plazo para estabilizar.

**Toda órbita acaba repitiéndose si y sólo si
\(m_{\rm todos}(k)\to\infty\).** Si hay fuga, 3 da un techo común.
Si no la hay, para cada \(x\) el argumento de la vuelta elimina
todos los \(k\ge i+c\). Lo mismo vale si se toma en cada \(k\)
un solo \(b(k)\) arbitrario, o si se restringe el mínimo a los
6800 padres con mínimo vacío infinito. En esta última variante el
techo \(2^k-1\) de la versión global no se usa.

[Núcleo del argumento de repetición y selección](lean/CimaCiclo.lean).
`acotadas` parte de un techo entero para las llegadas, demuestra
la existencia de un ganador recurrente en la selección, la
ausencia de mejora y la ausencia de vuelta. `visita_final`
demuestra además que cualquier mejora directa conlleva una
progresión con un plazo común tras un número finito de excepciones.
La inversión en medida, la transferencia a intervalos, el paso
por F4-52 y las equivalencias con densidad tienen prueba escrita.

### Reproducción

```bash
bash control/comprobarCimas.sh datos
bash control/comprobarCimas.sh formal
```

[Versión, axiomas y reproducción](evidencia/cimas/axiomas.txt).
La estimación de densidad conserva las dependencias escritas de
[F4-265](ARBOL_COMUN.md) y [F4-288](RELOJ_NATURAL.md).
No hay ganancia de casillas acreditada por esta ficha.
