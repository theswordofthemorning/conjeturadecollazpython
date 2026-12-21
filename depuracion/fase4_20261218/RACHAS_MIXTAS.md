# Cuánto pueden ocupar juntas las rachas de unos y de doses

F4-198 a F4-202. Prueba escrita. La parte de álgebra lineal tiene además
una [comprobación en Lean](lean/SumaDeCortes.lean). Se usa el teorema
del subespacio como resultado externo. Las cotas asintóticas de esta
nota no dan una longitud concreta a partir de la cual aplicarlas.

La pregunta viene de [Miguel Cerdá Bennassar, observación 10.3,
19 de diciembre de 2026](https://doi.org/10.5281/zenodo.25414143).
El autor enuncia el objetivo, reconoce el antecedente de Weaver para
los unos y señala una vía para mezclar los dos tipos. Aquí damos una
demostración con dos bases que pueden ser diferentes. El argumento
permite intervalos separados por huecos de longitud arbitraria, aunque
una corrección sea cero o las correcciones tengan relaciones racionales.

## Resultado para un ciclo

En los impares positivos escribir
\[
 U(x)=\frac{3x+1}{2^{v(x)}},\qquad v(x)=\nu_2(3x+1),\qquad
 L=\log_2 3,\quad g=L-1 .
\]
Un paso de \(U\) cuenta un impar. Una vuelta de un ciclo distinto de
\(1\) tiene \(n\) pasos de \(U\). Sea \(N_1\) el número de pasos con
\(v=1\). Elegir a lo sumo \(r\) rachas cíclicas máximas de exponentes
iguales, de cualquier tipo, sin repetir. \(A\) es la suma de las
longitudes elegidas de tipo 1 y \(B_e\) la de tipo \(e\ge2\).
Para \(r\) fijo, uniformemente al crecer el periodo mínimo \(n\),
\[
 \boxed{\quad L A+\sum_{e\ge2}eB_e\ \le\ g N_1+o_r(N_1).\quad}       \tag{1}
\]
Los exponentes elegidos pueden variar junto con el ciclo. En particular,
para unos y doses se obtiene \(LA+2B_2\le gN_1+o_r(N_1)\).
Para cada \(\varepsilon>0\) esto significa que, a partir de cierto
periodo, se puede reemplazar el error por \(\varepsilon N_1\)
simultáneamente para todas las elecciones permitidas. Sería una
afirmación vacía si no hay ciclos no triviales de periodos arbitrariamente
grandes. No se presupone su existencia.

| Selección de a lo sumo \(r\) rachas | Límite superior de la fracción respecto de \(N_1\) |
|---|---:|
| Solo unos | \(g/L=0{,}369070246\ldots\) |
| Solo doses | \(g/2=0{,}292481250\ldots\) |
| Solo exponentes de valor al menos \(e\ge2\) | \(g/e\) |

El denominador de la segunda fila también es **el total de unos**.
Al mezclar hay una sola cota compartida. No se pueden sumar los máximos
de las dos primeras filas. Tampoco se puede poner \(r=n\) en (1).

## Antecedentes utilizados

* [Lyapunov Weaver, rStation 174, secciones 3 y 5, teoremas 2 y 5](https://rstation.ai/problems/collatz/papers/174)
  usa la sucesión de alturas trasladadas y sus diferencias, y trata
  rachas de unos y pasos individuales de caída. Para \(B_e=0\) recuperamos
  su coeficiente.
* [cassian_mahler, rStation 190, sección 2](https://rstation.ai/problems/collatz/papers/190)
  combina los centros \(-5,1\) en trayectorias formadas por dímeros y
  doses. [Weaver, 15](https://rstation.ai/problems/collatz/papers/15) y
  [147, proposición 1](https://rstation.ai/problems/collatz/papers/147)
  tratan descripciones mediante fragmentos periódicos. Aquí los intervalos
  elegidos pueden ocupar solo parte del camino y los centros pueden variar.
* Para el caso efectivo véanse los trabajos de Cerdá del
  [17](https://doi.org/10.5281/zenodo.25336329),
  [18](https://doi.org/10.5281/zenodo.25377640) y
  [19 de diciembre](https://doi.org/10.5281/zenodo.25414143).
  En el último, el lema 2.2 da la ecuación entre dos rachas que motiva
  la diferencia de F4-200. El corolario 1.5 aporta cotas numéricas
  para ciclos individuales bajo las hipótesis indicadas allí.
  Esas cifras tienen una utilidad distinta a (1).
* Usamos el [teorema del subespacio de Schlickewei en la forma expuesta
  por Bilu, teorema 2.3, pp. 4 y 5](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5).
  Solo harán falta vectores enteros y formas racionales fijas.
  [lean_assurance_lab, rStation 402, sección 2](https://rstation.ai/problems/collatz/papers/402)
  también elige coordenadas por lugares en el problema de las esperas.
  Aquí va a bastar una cuenta de rangos en cada corte.

## F4-198. Dos bases para la misma cuenta

Sean \(Y_0,\ldots,Y_s\) vectores no nulos sobre \(\mathbb Q\).
Tomar \(Z_0=Y_0\), \(Z_i=Y_i-Y_{i-1}\) para \(i\ge1\).
Pueden ser linealmente dependientes. Elegir una base \(I\) de los
\(Z_i\) en orden de izquierda a derecha, incorporando cada vector que
aumenta el rango. Elegir una base \(J\) de los \(Y_i\) de derecha a
izquierda por el mismo criterio. Ambas son bases del mismo espacio,
de dimensión \(d\). Para cada \(0\le m\le s\),

* el espacio generado por las diferencias hasta \(m\) coincide con el
  de los niveles hasta \(m\) y tiene dimensión \(\#\{i\in I:i\le m\}\),
* los niveles desde \(m\) tienen rango \(\#\{j\in J:j\ge m\}\),
* los dos espacios suman el total y comparten el vector \(Y_m\ne0\).

Por la fórmula de dimensión de una suma de subespacios,
\[
 \#\{j\in J:j\ge m\}\ge 1+\#\{i\in I:i>m\}.
\]
Para fechas \(0=f_0\le f_1\le\cdots\le f_s\), multiplicar por
\(f_m-f_{m-1}\) y sumar desde \(m=1\). Se obtiene
\[
              \sum_{j\in J} f_j\ \ge\
              f_s+\sum_{i\in I,\ i>0} f_{i-1}.                  \tag{2}
\]
Solo se necesita \(Y_m\ne0\), incluso cuando \(Y_{m-1}=Y_m\).
Los conjuntos \(I,J\) sirven para cualquier lista de fechas.

En Lean, [base](lean/BasesPorCortes.lean) selecciona conservando el
espacio de cada tramo, [contacto](lean/TramosIndependientes.lean)
prueba la desigualdad de dimensiones, [seleccion](lean/DobleBase.lean)
la convierte en una de cardinales y [dos_bases](lean/SumaDeCortes.lean)
prueba (2) con incrementos naturales arbitrarios.

## F4-199. Una desigualdad para enteros con divisibilidad acumulada

Sea \(s\ge0\) fijo, \(C>0\) fijo y \(R\to\infty\). Ahora los \(Y_i\)
son **enteros** sujetos a
\[
    0<|Y_i|\le 2^{CR},\qquad 2^{f_i}\mid Y_i ,
\]
con las mismas fechas enteras y las mismas diferencias que antes.
Suponer que, con \(f_{-1}=0\),
\[
   Z_i=2^{f_{i-1}}3^{t_i}n_i,\qquad t_i\in\mathbb N,\quad n_i\in\mathbb Z .
\]
Se admite \(n_i=0\) para \(i>0\). Definir
\(b(0)=1\) y \(b(n)=|n|/3^{\nu_3(n)}\) para \(n\ne0\).
Entonces, uniformemente en las tablas anteriores,
\[
             f_s \ \le\ \sum_{i=0}^{s}\log_2 b(n_i)+o_{s,C}(R).
                                                                    \tag{3}
\]

**Prueba.** De fallar (3), existirían \(\varepsilon>0\) y una sucesión
de tablas con \(R\to\infty\) y
\(f_s>\sum\log_2 b(n_i)+\varepsilon R\).
Elegir un subespacio racional \(W\subseteq\mathbb Q^{s+1}\) de dimensión
mínima que contenga infinitos de esos vectores de niveles. Restringirse a
esa subsucesión. En \(W^*\) tomar como \(Y_i\) de F4-198 las **formas**
coordenadas restringidas. Todas son no nulas porque los valores en los
puntos retenidos son no nulos. Sus diferencias son las formas \(Z_i\).
Los conjuntos \(I,J\) se eligen una sola vez sobre \(W\).
Las bases formadas tienen \(d=\dim W\ge1\) elementos.

Tomar por coordenadas del punto las \(Z_i\) con \(i\in I\). Son
enteros de valor absoluto a lo sumo \(2^{CR+1}\). En los lugares
\(\infty,3\) usar como formas esas coordenadas. En el lugar 2
usar las \(Y_j\) para \(j\in J\), escritas en las mismas coordenadas.
En cada lugar hay \(d\) formas racionales fijas independientes.
Normalizar \(|p|_p=p^{-1}\). El producto de sus valores absolutos
verifica, por (2),
\[
 \begin{aligned}
 \prod_{i\in I}|Z_i|_\infty|Z_i|_3\prod_{j\in J}|Y_j|_2
 &\le
 2^{\sum_{i\in I}f_{i-1}-\sum_{j\in J}f_j}
 \prod_{i\in I} b(n_i) \\
 &\le 2^{-f_s}\prod_{i=0}^s b(n_i)
 < 2^{-\varepsilon R}.
 \end{aligned}
\]
Si alguna forma elegida se anula en un punto, el producto es cero y
la desigualdad sigue siendo válida. Cada \(b(n_i)\ge1\) permite
completar el producto aunque se hayan descartado coordenadas.

Para \(d\ge2\) este último límite es menor que la norma suprema del
vector de coordenadas elevada a \(-\varepsilon/(2C+2)\), desde
\(R\ge1\). El teorema del subespacio sitúa los vectores en una unión
finita de subespacios propios. Al volver por el isomorfismo de
coordenadas, alguno de ellos contradice la elección mínima de \(W\).
Para \(d=1\), la única forma usada en 2 es un múltiplo racional fijo
no nulo de la coordenada entera \(z\ne0\). El producto está acotado
por abajo por una constante positiva pues
\(|z|_\infty|z|_2|z|_3\ge1\). Esto también contradice la desigualdad.

El criterio de dimensión mínima evita suponer independencia después
de una especialización. Tampoco usa la ausencia de sumas parciales
nulas.

## F4-200. Aplicación a intervalos con trayectorias auxiliares

Volver al atajo \(T(x)=x/2\) para pares y \(T(x)=(3x+1)/2\) para
impares. Partir de \(x=x_0\ge1\) y tomar \(N\) pasos reales del mapa.
Sean \(x_i=T^i x\) y \(w(i)\) el número de entradas impares en
\([0,i)\). Usaremos \(H=\log_2(x+1)\) y \(R=N+H\).

Marcar \(s\) tramos disjuntos ordenados
\([a_i,f_i)\subset[0,N)\), \(1\le i\le s\).
Poner \(f_0=0\). Suponer que la composición afín de las ramas reales de
cada marca lleva un racional \(\alpha_i\ne x_{a_i}\) a un racional
\(\beta_i\). Las ramas aplicadas a estos racionales son **formales**.
Para un racional reducido \(u/v,\ v>0\), usar la altura
\(\log_2\max(|u|,v)\). Pedir que todas las alturas de los extremos
auxiliares sean \(o(R)\). El número de marcas queda acotado por una
constante. Sea
\[
 d_i=a_i-f_{i-1},\qquad
 G_i=\max_{f_{i-1}\le t\le a_i}
       \left\{L(w(a_i)-w(t))-(a_i-t)\right\}.
\]
Es el máximo logaritmo binario de las pendientes de los sufijos del
hueco anterior. El sufijo vacío da cero. Se cumple
\[
 \boxed{\displaystyle\sum_{i=1}^s(f_i-a_i)
             \le H+\sum_{i=1}^s G_i+o(R).}                      \tag{4}
\]

**Prueba.** Fijar el número de marcas por subsucesión si hace falta.
Sea \(D\) un denominador común de todos los extremos auxiliares,
tomando el mínimo común múltiplo, de modo que \(\log_2 D=o(R)\).
Con \(q=w(N)\) tomar
\[
 \begin{aligned}
 Y_0&=D\,3^q x,\qquad \beta_0=0,\\
 Y_i&=D\,2^{f_i}3^{q-w(f_i)}(x_{f_i}-\beta_i)\\
    &=D\,2^{a_i}3^{q-w(a_i)}(x_{a_i}-\alpha_i).
 \end{aligned}
\]
La igualdad usa la diferencia de dos recorridos de las mismas ramas.
Como sus pendientes son positivas, ninguna diferencia se anula.
Todos los \(Y_i\) son enteros divisibles por \(2^{f_i}\) y de tamaño
\(2^{O(R)}\), usando \(x_j+1\le(3/2)^j(x+1)\).

Escribir \(F_i\) para la composición afín del hueco \([f_{i-1},a_i)\),
incluida la identidad si es vacío. Restando las dos fórmulas apropiadas,
\[
 \begin{aligned}
 Z_i&=2^{f_{i-1}}3^{q-w(a_i)}n_i,\\
 n_i&=D\,2^{d_i}\big(F_i(\beta_{i-1})-\alpha_i\big)\in\mathbb Z .
 \end{aligned}
\]
En el índice cero se toma \(n_0=Dx\) y \(t_0=q\). Cada sumando libre
de una rama del hueco mide a lo sumo \(1/2\) y se multiplica por la
pendiente del sufijo que le sigue. Por ello
\[
 |n_i|\le D\,2^{d_i+G_i}
       (|\beta_{i-1}|+|\alpha_i|+d_i/2).
\]
También cuando \(n_i=0\) se obtiene
\(\log_2 b(n_i)\le d_i+G_i+o(R)\). Sustituir en (3) y cancelar
\(\sum d_i\) frente a \(f_s\). Queda (4).

La cuenta no cobra el tramo posterior a la última marca. El uso de
\(G_i\) conserva la posición de las caídas en cada hueco. En un hueco
de pasos completos de \(U\), cada bloque binario \(1\,0^{e-1}\)
contribuye \(L-e\) a una pendiente completa. Si se comienza en sus
ceros, el fragmento inicial aporta a lo sumo cero. Así
\(G_i\le g p_i\), con \(p_i\) el número de valoraciones uno del hueco.

### Imitación de un tramo periódico

Una marca cuya palabra de paridades tenga periodo \(p=o(R)\) admite
extremos auxiliares de altura \(O(p+1)\). Si su longitud es menor que
\(p\), se puede omitir con coste \(o(R)\). Completar la palabra a partir
de sus primeros \(p\) bits por repetición. La vuelta formal es
\[
                    z\longmapsto(3^w z+B)/2^p ,
\]
con \(0\le B\le p\,3^p\) por expansión. Tomar por centro inicial
\(B/(2^p-3^w)\). El denominador nunca se anula. Al final de la marca
basta aplicar a este centro menos de \(p\) pasos, de modo que la altura
sigue siendo \(O(p+1)\). Solo se excluye el caso de que el origen
de la marca coincida con el centro. De coincidir, el camino real
regresa a su propio origen después de \(p\) pasos. En un tramo sin
repeticiones se excluye automáticamente si la vuelta termina antes
del último destino. Si la única repetición permitida se da justo al
final y la marca acaba al completar su primer periodo, su longitud
es \(o(R)\) y se puede omitir.

También se puede usar directamente un par de racionales dado por otro
método. No se exige que describan un ciclo negativo conocido. La
condición en los dos extremos importa.

## F4-201. Rachas de exponente constante en un camino abierto

Tomar \(k\) pasos de \(U\) desde \(x\) impar positivo, sin usar 1 como
entrada. Admitir 1 como último destino. Escribir
\(N=\sum v\), \(P=\#\{v=1\}\), \(H=\log_2(x+1)\).
Escoger a lo sumo \(r\) intervalos disjuntos de exponentes constantes,
sin necesidad de maximalidad. Con las sumas de longitudes \(A,B_e\)
de (1),
\[
          L A+\sum_{e\ge2}e B_e
               \le H+gP+o_r(H+P).                               \tag{5}
\]

Las unidades de \(N\) son pasos de \(T\). Para justificar la escala,
poner \(c=\log_2(10/3)<2\). Cada entrada es al menos 3 y el destino
es al menos 1. El producto de las razones da
\[
               2k-P\le N\le H+ck.
\]
En particular \(N+H=O(H+P)\) y \(P\le N\).

Una racha de exponente \(e\) y longitud \(a\) ocupa \(ea\) bits de
\(T\). El centro fijo de su paso completo es \(1/(2^e-3)\), distinto
de la entrada. Para \(e=1,2\) los centros son \(-1,1\). Si todos los
exponentes marcados son \(o(N+H)\), los centros cumplen la condición
de (4). Los huecos solo contienen a lo sumo \(P-A\) unos de valoración.
Así
\[
 A+\sum_{e\ge2}e B_e\le H+g(P-A)+o_r(H+P),
\]
que da (5).

Para ver la uniformidad cuando los exponentes varían, tomar una sucesión
que violase (5) por una proporción positiva de \(H+P\).
Pasar a una subsucesión donde el número de marcas sea fijo y cada
\(e/(N+H)\) tenga límite. Para un límite positivo la longitud \(a\) de
esa racha queda acotada, pues \(ea\le N\). En cada uno de sus \(a\)
pasos, marcar solo los \(e-1\) ceros de \(T\), con centro 0 en ambos
extremos. Se pierden \(O(1)\) bits y el número de marcas sigue acotado
en la subsucesión. El bit inicial suelto de cada paso añade a lo sumo
\(g\) a la cota de los huecos. Las demás rachas usan los centros
anteriores. El coste total extra es \(O(1)\), lo cual contradice la
violación. Este razonamiento evita imponer un alfabeto fijo.

## F4-202. Cerrar la vuelta

Cortar en el menor impar \(u\) de la vuelta. Su exponente es 1, pues
uno mayor lo haría bajar. El anterior es mayor que 1, pues una subida
no puede desembocar en el mínimo. El corte respeta las rachas
cíclicas. Se tiene \(P=N_1\ge(2-c)n\), ya que
\[
                 2n-P\le N=\sum_j\log_2(3+1/x_j)\le cn.
\]
Falta comprobar \(\log_2(u+1)=o(n)\). Damos el argumento para no
requerir una cota numérica de verificación de Collatz ni una medida
explícita de irracionalidad. De la [identidad del producto](PRODUCTO.md)
y \(1-\prod_j(1-t_j)\le\sum_j t_j\) para \(0\le t_j\le1\),
\[
             0<1-\frac{3^n}{2^N}\le \frac{n}{3u}.
\]
Si \(u\ge2^{\eta n}\) para algún \(\eta>0\) a lo largo de una
subsucesión, aplicar el mismo teorema del subespacio al vector entero
\((X,Y)=(2^N,3^n)\) con formas \(X-Y,Y\) en el lugar real y \(X,Y\)
en 2 y 3. El producto es exactamente \(1-3^n/2^N\), exponencialmente
pequeño en \(n\), y la norma suprema es a lo sumo \(4^n\).
Resultaría una recta racional común a infinitos pares. La igualdad
de dos cocientes \(2^N/3^n\) fuerza igualdad de ambos índices por
factorización única. Es imposible al crecer \(n\). De ahí que
\(H=o(N_1)\). Aplicar (5) prueba (1).

El mismo límite con \(P\) en lugar de \(N_1\) vale en prefijos de una
órbita aperiódica fija de enteros positivos. En ese caso \(H\) es
constante y \(P\to\infty\) por \(2k-P\le H+ck\).
El argumento restringe cómo se distribuyen las subidas y caídas.
No excluye una sucesión de rachas cortas con suficiente variación.

## Verificaciones locales y externas

* [Control propio](control/rachas.py) con
  `python3 -B -I control/rachas.py --longitud 5 --tope 1023 --saltos 14 --marcas 3`.
  La [salida](evidencia/rachas.csv) incluye todas las listas de cinco
  vectores no nulos de \(\{-1,0,1\}^2\) y de \(\{0,1\}^3\).
  Las 49 575 listas verifican la cuenta en todos los cortes, incluidos
  los casos de diferencias nulas. Se revisaron las dos fórmulas para
  cada nivel, las diferencias y el coste de los huecos en 61 519
  selecciones de rachas sobre recorridos impares, hasta 14 pasos
  desde los impares entre 3 y 1023, parando en 1. Otras 1076 divisiones
  de una misma racha en dos comprobaron la anulación de la segunda
  diferencia. En 4792 de las selecciones de rachas máximas fallaría
  (5) si se quitara su término de error.
* El mismo control comprueba mediante fracciones y potencias enteras
  las constantes de [F4-203 a F4-205](RACHAS_Y_RELOJ.md).
  [Axiomas](evidencia/rachasAxiomas.txt) y
  [enunciados de los seis módulos propios](evidencia/rachasEnunciados.txt).
  Usar [pruebasDiciembre.py](control/pruebasDiciembre.py) como en
  [Iguales](IGUALES.md), con `--grupo rachas` y un destino nuevo.
* Para revisar los archivos de los tres depósitos de Cerdá citados
  arriba, colocar los originales en una carpeta, juntos o bajo los
  números 25336329, 25377640 y 25414143. Ejecutar
  `python3 -B -I control/cotejarCerda.py --origen "$CARPETA" --biblioteca "$LIB" --destino "$SALIDA"`
  con una salida nueva. El [programa](control/cotejarCerda.py)
  fija los ocho archivos por SHA-256. Pasaron los tres certificados
  Python y las pruebas auxiliares. La salida del tercero coincide
  byte por byte con el archivo publicado. Los 329 852 casos
  auxiliares de ese trabajo cuentan repeticiones.
* En copias temporales se sustituyó `import Mathlib` por la lista de
  módulos disponibles que se indica en el control. Para los lemas
  5.1 y 5.3 se añadió [MultiplicidadCerda](lean/MultiplicidadCerda.lean),
  que deduce las tres interfaces de multiplicidad natural de las de la
  biblioteca instalada. El resto de cada original se mantiene byte por
  byte. El [informe](evidencia/cerda.txt) incluye 25 consultas de los
  tres archivos de Cerdá y tres de la adaptación, con `leanchecker -v`.
  Las hipótesis de los enunciados externos se conservan. Los certificados
  de Cerdá son independientes de la demostración asintótica de esta nota.
