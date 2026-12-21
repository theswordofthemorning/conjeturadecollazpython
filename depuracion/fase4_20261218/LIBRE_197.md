# Vicuñas y Ratón · La primera reunión en 389 sin limitar al visitante

[Corte de 373 bits](CORTE_197.md) · [Espera libre](ESPERA_LIBRE.md) ·
[Verificación](control/comprobarFinal.sh) · [Intervalos por fila](evidencia/cotas197.csv)

Se usa el atajo \(T\) con \(T(x)=x/2\) si \(x\) es par y
\(T(x)=(3x+1)/2\) en otro caso, continuando tras 1. El peso \(w_j\)
cuenta los impares en las entradas anteriores a \(j\).
Sean \(L_i(x)\) el menor plazo en que algún \(0<y<x\) alcanza
\(T^i x\), y \(H(x)\) la primera fecha \(i\) en que esto ocurre,
admitiendo infinito si no hay tal plazo o fecha.

En **cada padre** \(x=r+589824t,\ t\ge0\), tomar la casilla de
\(t\bmod2^{372}\) indicada por `bits,m` en
[la selección](evidencia/relojes197.csv). En toda ella se cumple
\(H(x)\le389\) y no hay caída hasta esa fecha. Además,
**en cada una de sus dos mitades** módulo \(2^{373}\),
\[
             \operatorname{dens}_{\rm relativa}\{H(x)=389\}
                          \ \ge\ 704308/10^6 .                 \tag{1}
\]
El denominador de la densidad son los miembros de la mitad indicada.
En 230491 la proporción está entre 0,704308 y 0,739948. La media
con peso igual por fila está entre 0,856038 y 0,876502.
Las cotas se refieren a enteros positivos en densidad natural.
Se combinan cálculos finitos exactos y las estimaciones escritas
para las partes infinitas.

## F4-179. Dónde cortar y qué hay que buscar

Poner \(V=T^{388}x,\ G=3^{246}/2^{388},\ U=(V+2)/3^{197}\).
De [F4-176 a F4-178](CORTE_197.md) se tiene
\[
  x>10^{90},\qquad 2^{388}U=3^{49}x+C_x,\qquad
                 A=x+C_x/3^{49}=(V+2)/G,\quad x<A<x+34 .
\]
Por prolongación simultánea \(H(x)=389\) equivale a que **ningún**
menor alcance \(V\), pues en 389 está garantizada una cita.
Se buscan ahora todos los plazos posibles para llegar a \(V\).
Una ruta con hasta 197 impares no sirve. Es legal también desde
\(-2\) por inversión y tiene ganancia a lo sumo \(5/2\) y sumando
menor que 3 por (2) de [Corte](CORTE_197.md). No hay aquí tope
sobre los pasos pares.

Desde \(V\) deshacer la ruta hasta el impar número 248. Si tiene
menos, tomarla entera. Se puede exigir que el inicio \(Z\) de
la parte deshecha sea impar. En el primer caso lo es por el
corte. En el segundo se pueden quitar divisiones iniciales,
pues si el origen era menor lo seguirá siendo. Escribir
\[
 \begin{array}{lll}
  D=388+q,\quad &w_D(Z)=246+p,\quad &p\le2,\\
  \lambda=2^q/3^p,\quad &q\ge p-5,\quad &T^D Z=V.
 \end{array}
\]
En efecto, los últimos 197 impares requieren al menos 137 pares
por F4-175. Si ese tramo ocupa \(d\) pasos y viene de \(-m\),
su ganancia \(\eta=3^{197}/2^d\) cumple \(2\le\eta m<5\).
Antes del tramo quedan \(a=49+p\) impares y \(b\le5+q-p\)
pares con ganancia \(G/(\lambda\eta)\) y término normalizado
\(c<2^b\). Por la fórmula de la suma de trayectorias,
\[
 \begin{split}
 Z &=\lambda A-c-\eta m\lambda/G,\\
 \lambda(x-74)&<Z<\lambda(x+34).                               \tag{2}
 \end{split}
\]
Se usó \(2^{5+q-p}/\lambda=32(3/2)^p\le72\).

Para \(p<2\) hace falta \(\lambda\le1\). En efecto, si \(p\le-9\)
se tiene \(\lambda\ge(3/2)^9/32>1,2\). Para \(-8\le p\le2\),
el menor cociente estrictamente mayor que 1 es \(2187/2048\),
probando el primer \(q\) en cada caso. En ambos supuestos \(Z>x\)
cuando \(\lambda>1\). Así se miran \(p=-8,\ldots,2\) y
\(p-5\le q\le\lfloor p\log_2 3\rfloor\), más \(p=2,q\ge4\).
Con \(\lambda=1\), posible sólo para \(p=q=0\), hay que exigir
\(Z<x\).

**Primer cálculo.** El desplazamiento
\(z=Z-\lambda(x-r)\) es entero, pues \(q\ge-13,\ p\le2\) y
\(x-r\) es múltiplo de \(2^{16}9\). Conserva la paridad de \(Z\).
Se examinan los impares en
\[
 \lambda(r+C_x/3^{49})-2^{5+q-p}-2\lambda
       <z<\lambda(r+C_x/3^{49}).
\]
Aquí \(2>5/G\). Se pueden redondear los bordes hacia fuera.
Iniciar \(a=49+p\) y
\[
                  E=2^q(3^{49}r+C_x)-3^a z=2^D U-3^a Z.
\]
Hasta gastar los \(a\) impares, si \(E\) es par se divide por dos.
Si es impar se pasa a \((E-3^{a-1})/2\) y se reduce \(a\) en uno.
En efecto la paridad de \(E\) es la de la entrada actual y se
conserva la identidad de la derecha con un paso menos. Cuando
\(a=0\) se descartan los pares iniciales restantes dividiendo \(E\)
hasta que sea impar. Si \(E\) no es positivo, o quedan menos de
334 pasos en el proceso, se descarta la opción. Lo que queda
debe ser \(m\), con llegada a 2 por \(F\) en los pasos restantes
y exactamente 197 impares. Eso es también suficiente por la misma
identidad. El cálculo [por diferencias](control/cortes197.cpp)
sólo necesita los datos de la palabra.

**Segundo cálculo.** Se [levanta físicamente](control/preparar197.py)
la primera entrada positiva de la casilla y se calcula \(V\)
por avance. Se prueban los candidatos impares hacia abajo desde
el primero estrictamente menor que \(\lambda A\), con la amplitud
de (2) antes de redondear y margen entero. Se siguen directamente
por el [atajo en bloques](control/visitas197.cpp) hasta consumir
los \(a\) impares y los posibles pares que preceden al inicio
impar del tramo final. En ese momento, tras \(l\) pasos,
\[
                  m=2^{D-l}U-T^l Z .
\]
Se dispone de \(120-l\) bits bajos de esta diferencia, porque cada
paso pierde un bit y \(D-l\ge334\). Para los casos probados
\(l\le68,\ a\le51,\ b\le17,\ q\le14\). La diferencia anterior
es \((3^a/2^l)(\lambda A-Z-c)\), con \(0\le c<2^b\),
\(0<\lambda A-Z\le2^{17}+2\cdot2^{14}/9+6\) para \(p=2\).
Para \(p<2\) el intervalo es aún menor por \(\lambda\le1\).
El valor absoluto es menor que \(2^{50}\) usando
\(3^a/2^l\le(3/2)^{51}\). Los 52 bits o más bastan para
distinguir signo y valor. El cálculo prueba \(F\) a partir
del resultado positivo, sin consultar un listado de finales
más allá del control de las casillas de partida.

Los dos recorridos son para \(q<15\). Ninguna de las 6800 filas
da un menor con \(\lambda\le1\). Coinciden los 1 708 192 triples
\((r,q,z)\) para \(p=2,\ 4\le q<15\), comprobados uno por uno,
y se conservan [las cantidades por fila](evidencia/cortes197.csv).
Las mismas rutas son legales en toda la casilla. Para verlo en
el segundo método, al variar \(x\) en su período \(9\cdot2^{388}\),
\(Z\) aumenta en \(3^{2-p}2^D\), que conserva sus \(D\) paridades
y da el mismo cambio del destino.

## F4-180. Los dos primeros plazos que sí se alcanzan

Sea \(q_0\) el primer \(q\) que tiene un corte de \(p=2\).
La tabla da \(q_0=4\) o 5. A partir de (2) se obtiene lo siguiente
**para todos los enteros** de la casilla correspondiente.

| Filas | \(q_0\) | Mínimo posible de \(L_{388}\) | Parámetros que lo alcanzan |
|---:|---:|---:|---:|
| 2723 | 4 | 394 | una clase de \(t\bmod 9\) |
| 3950 | 5 | 397 | una clase de \(t\bmod 81\) |
| 127 | 5 | 397 | dos clases de \(t\bmod 81\) |

En efecto, para \(q_0=4,5\) faltan respectivamente \(k=2,4\)
pasos como mínimo desde un menor hasta \(Z\).
Por (2), \(Z>(2^{q_0}/9)(x-74)\), mientras que en \(k-1\)
pasos se llega a lo sumo a \((3/2)^{k-1}x-1\), menor que esa
cota. Esto también excluye los \(q>q_0\) en el primer plazo
posible, pues dejarían menos pasos. Con \(k\) pasos es preciso
que todos sean impares. Con uno menos la [cota de
`ImparesSocio.altos`](lean/ImparesSocio.lean) da
\(T^k y+1\le (3/2)^k(y/3+1)\), insuficiente.
Los \(k\) impares sirven exactamente si
\[
             z+2^{q_0+16}t+1\equiv0\pmod{3^k}.
\]
En ese caso \(y+1=(2/3)^k(Z+1)\) y (2) da \(0<y<x\).
La [tabla de las clases](evidencia/minimos197.csv) se obtiene
[resolviendo la congruencia](control/minimos197.py) y
[deshaciendo los impares](control/ramas197.py) por separado.

Por consiguiente, en las 6800 filas la primera cita con reloj
del visitante \(l\le i+5\) está en la fecha \(i=389\).
En las últimas 4077 filas sigue valiendo con \(l\le i+8\).
Esos márgenes son exactos como garantías uniformes, pues el
mínimo de la tabla se realiza. No aseguran \(H(x)=389\)
sin la condición sobre los relojes.

## F4-181. Qué hacer con todos los relojes restantes

En una mitad fija de la casilla binaria, \(s=(x-r)/9=2^{16}t\)
es uniforme en todas las potencias de tres, en densidad natural.
El sitio del corte es ahora \(Z=z+2^q s\), con
\(\lambda=2^q/9,\ q\ge4\). Para cada palabra adicional fija de
\(l\) pasos y \(u\) impares, que llegue a \(Z\), el origen es
menor para parámetros grandes exactamente si
\[
                       3^u/2^l>\lambda.                         \tag{3}
\]
La igualdad es imposible. La legalidad de la palabra viene dada
por una clase de \(Z\bmod 3^u\). Para cualquier cantidad finita
de pasos la ley es, por tanto, la de una unión de congruencias
sobre **el mismo** \(s\). Para tomar todos los relojes se usa el
[paso a densidad](ESPERA_LIBRE.md#1-palabras-y-paso-a-densidad),
con destino \(V\) afín, inyectivo y mayor que \(x\). En particular
se evalúa primero cada progresión fija, que tiene proporción
positiva. Así la probabilidad ternaria de la unión numerable es
la densidad de \(H(x)\le388\). El razonamiento se conserva al
fijar más bits de \(t\).

Para un corte, la probabilidad de alguna continuación que cumpla
(3) es a lo sumo \(\lambda^{-2}\). En efecto al primer cruce
de (3) las palabras inversas no se prolongan unas a otras.
Su coste de legalidad \(3^{-u}\) multiplicado por el cuadrado
de su ganancia es \((3/4)^u(1/4)^{l-u}\), con suma a lo sumo 1.
No se supone independencia entre rutas.

**Los \(q\ge15\).** Agrupar \(z\) por su clase impar módulo
\(2^{13}\), que fija los primeros 13 bits de \(Z\). Éstos quedan
antes del tramo inverso de 197 impares, ya que se usaron 51
impares antes de ese tramo. Si esos primeros bits tienen peso
\(w\), escribir
\[
            c=c_{13}+(2^{13}/3^w)c_{\rm resto}.
\]
El término \(c_{13}\) es idéntico en cada grupo y
\(c_{\rm resto}<2^{q+3-(13-w)}\) por la cuenta de pares.
Como \(2\le\eta m<5\), la primera línea de (2) sitúa todos los
\(z\) del grupo en un intervalo de longitud a lo sumo
\[
                 2^{q+3}(2/3)^w+3\lambda/G .
\]
Hay a lo sumo la longitud dividida por \(2^{13}\) más uno en
ese residuo. Para cada peso se tienen
\(\binom{12}{w-1}\) grupos por la biyección de paridades. Así el
número de cortes distintos es a lo sumo
\[
            2^{12}+2^q B,\qquad
            B=\tfrac83(5/6)^{12}+\tfrac1{6G}.
\]
Distintas palabras con el mismo par \(q,z\) comparten el punto
del corte y el suceso de continuación. Por la cota anterior la
pérdida conjunta para \(q\ge15\) no supera
\[
 \sum_{q\ge15}(2^{12}+2^q B)\frac{81}{4^q}
       =\frac{108\cdot2^{12}}{4^{15}}+\frac{162B}{2^{15}}
       <0,002112.                                              \tag{4}
\]

## F4-182. Las uniones y el intervalo de primera cita

Para \(4\le q\le14\) se usan todos los cortes calculados en
F4-179. Se separan los primeros cruces de (3) con \(u\le17\).
Su longitud cumple \(2^{q+l}<3^{u+2}\), así que basta un árbol
finito. Cada uno fija una clase de \(s\bmod3^u\).
El [primer cálculo](control/solapa197.cpp) genera el numerador
de la aplicación afín, lo divide módulo \(3^u\) por \(2^{q+l}\)
y traslada por \(-z/2^q\). Pone delante la cifra menos significativa
para unir intervalos. El [segundo](control/digitos197.cpp) arranca
de \(2^q s\) y levanta las tres cifras posibles al deshacer cada
paso impar, conservando la única legal. Aplica el desplazamiento
del corte y reúne los resultados por máscaras de las últimas
cuatro cifras. Coinciden en el número \(U_{17}\) de
[residuos usados entre los \(3^{17}\)](evidencia/union197.csv)
para cada padre.

Faltan los primeros cruces con \(u>17\). Para cada \(q\)
contar las palabras que cruzan por primera vez en cada par
\((l,u)\) hasta \(l=180\), y sumar \(3^{-u}\) por palabra si
\(u>17\). Después de 180, ninguna palabra con \(u\le17\)
puede cruzar por primera vez. Para cada prefijo todavía vivo
de peso \(u\) en 180 se cobra
\[
          3^{-u}\left(\frac{3^u}{2^{180}\lambda}\right)^2 .
\]
Esto sigue de la misma cuenta por primer cruce. Llamar \(P_q\)
al total de los dos cargos. Los números se calcularon
[avanzando los pesos vivos](control/cotas197.py) y
[por sustracción en los binomiales](control/repaso197.py).
En la segunda cuenta se quitan a cada punto fronterizo todas
las palabras que ya cruzaron, clasificando por su primer cruce.

Si \(a_q\) es la columna de cortes de F4-179, la densidad buscada
está entre
\[
  1-U_{17}/3^{17}-\sum_{q=4}^{14} a_q P_q-\text{cota (4)}
          \quad\text{y}\quad 1-U_{17}/3^{17}.                 \tag{5}
\]
En los [intervalos](evidencia/cotas197.csv) se redondea por
defecto el extremo inferior y por exceso el superior, en partes
por millón. La menor cota inferior corresponde a \(r=230491\),
con \(U_{17}=33583243\) y
\((a_4,\ldots,a_{14})=(1,2,3,5,8,11,20,36,62,108,170)\).
Los dos cálculos dan los mismos intervalos en cada fila. En
particular (5) prueba (1).

**Reproducción y alcance.** Desde esta carpeta,
`bash control/comprobarFinal.sh corto` verifica bordes y coteja
las tablas. El grupo `cuenta` recompila los verificadores y
reproduce las enumeraciones y uniones con cuatro hilos por defecto.
El grupo `formal` requiere `LEAN_PATH` con las bibliotecas y los
objetos de fase 3. Comprueba
[los módulos y sus axiomas](evidencia/finalAxiomas.txt).
Los recuentos de 197 impares, la ley de densidad y (5) son
externos a Lean. Una densidad positiva en cada mitad asegura la
existencia de enteros con \(H(x)=389\). El intervalo (5) no
identifica por sí solo el primer entero con esa propiedad.
Tampoco resuelve la cobertura de todos los parámetros del padre.
