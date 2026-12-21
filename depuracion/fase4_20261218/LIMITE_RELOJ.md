# Vicuñas y Leonas · El límite de cualquier plazo del origen

[Estado](ESTADO.md) · [Espera en enteros](RELOJ_NATURAL.md) ·
[Unión vigente](SALDO_MINIMOS.md) · [Saldo exacto](evidencia/global/saldo.csv)

**Resultado.** Para ninguno de los cinco padres de peso inicial
16 se puede garantizar el 99,99999 % de las casillas enteras de
373 bits si se exige una fecha tope del origen en cada casilla
retirada. El tope puede depender de la casilla y ser arbitrariamente
grande. El reloj del socio queda enteramente libre. Vale también
al cruzar con 14 tritos, e incluso con cualquier número fijo
de tritos.

La unidad del cuadro es **una parte por mil millones del padre**.
Son cotas inferiores truncadas de la fracción resistente. El umbral
requiere dejar menos de 100. No se añade una retirada al porcentaje.

| Padre | S con 14 tritos, Codex B | S con 14 tritos, cruce de prefijos | S a toda precisión |
|---:|---:|---:|---:|
| 65535 | 107,995881 | 109,044788 | 105,285401 |
| 262143 | 124,785779 | 127,027220 | 123,502125 |
| 327679 | 119,848466 | 121,597730 | 117,443119 |
| 458751 | 125,218387 | 126,497892 | 122,868227 |
| 524287 | 101,565206 | 106,129256 | 101,959392 |

**La tercera columna numérica es la que da el resultado.** Por
ejemplo, en 262143 cualquier cobertura con esos plazos queda por
debajo de 99,999987649788 %. No se sigue que ningún entero concreto
quede sin socio para siempre. La condición de plazo no se exige en
la meta de Omar. Si se prueba que la fecha existe para cada entero
sin acotarla en la casilla, este límite no impide contarla.

### Datos, ley y alcance

Seguimos \(T(x)=x/2\) en par, \(T(x)=(3x+1)/2\) en impar,
incluso después de 1. Escribir
\[
  x+1=2^{16}(a+9t),\quad a\in\{1,4,5,7,8\},\quad t\ge0,
  \qquad J=389,\quad Z=T^J x,\quad W=w_J(x)
\]
con peso \(w_j\) en las fechas \(0,\ldots,j-1\).
El padre es \(r=65536a-1\). Usamos los 373 bits de \(t\) uniformes
y, de manera independiente, sus tritos con la medida uniforme
de Haar. Cada palabra de 373 paridades después de 16 corresponde
a un resto binario, pues el coeficiente inicial 9 es impar.
Cualquier precisión finita del producto se realiza en enteros
por el teorema chino del resto.

Sea \(S_u\) la ausencia de [pases a todas las bandas](CEROS_AISLADOS.md)
con \(u\) tritos absolutos, es decir, \(u-2\) de \(t\). Se trata
de excluir para todo \(h\ge0\) y \(1\le M\le2^h\) una llegada
\[
 T^d y=3^h(Z+1)-M,\qquad e=w_d(y)-W-h\le u,\qquad
 \lambda=2^{d-J}/3^e\le1 .
\]
En igualdad se exige \(y<x\). El inicio del visitante \(y\) es
un natural, forzosamente positivo aquí. Por
[PrecioLibre.clase](lean/PrecioLibre.lean) la condición sólo
depende de la casilla y se puede subir el representante.
Poner \(S_\infty=\bigcap_{u\ge2}S_u\). Es una condición medible.
El reloj real de primera reunión se escribe
\(H(x)=\min\{j:\exists\,0<y<x,\ d\ge0,\ T^d y=T^j x\}\), con
valor infinito si falta tal \(j\).

## F4-289. La base de Codex B y su contraste

El punto de partida es la [prueba de Codex B](../../codexB/CodexBGlobal/CodexBGlobal.md),
secciones 1 a 5. También se usa su [corte de centros](../../codexB/CodexBCentros/CodexBCentros.md).
Se reprodujeron la prueba Lean parcial de B y su cálculo original
en un directorio separado. Para la exposición damos la reducción
que se necesita y los controles independientes.

Escribir
\[
 R_j(v)=2^j/3^{w_j(v)},\qquad
 E_j(v)=\sum_{i<j,\ T^iv\ \mathrm{par}}R_i(v).
\]
Por un paso,
\(R_j(v)(T^jv+1)=v+1+E_j(v)\) y
\(R_j\le R_i+E_j-E_i\) para \(i\le j\).
Se restringen las palabras de \(x\) por \(W\ge248,\ E_J(x)\le C=5/8\).
Desde la fecha 16 se tiene \(R_j(x)\le R_{16}+C<1\).
Escribiendo \(\Delta=2^{16}/3^{17}\),
\[
 A_*=E_J(x)-R_J(x)(M-1)/3^h,\qquad
 E_i(x)-R_i(x)/3\le A_*\le C,\qquad A_*\ge-\Delta.              \tag{1}
\]
En efecto \(3(M-1)\le3^h\). La última cota usa \(i=16\).

Si hay un pase elegir para esa banda y ese destino un visitante
de **mínimo reloj** dentro del presupuesto. El precio de cualquier
sufijo propio es al menos 1. De otro modo al cortar se obtiene un
pase más corto. Por tanto \(R_i(y)\le\lambda\) desde el primer
paso, el primer bit es impar y \(2/3\le\lambda\le1\).
Hay un aviso adicional. Si en un sitio posterior al inicial el
precio del sufijo es menor que 3, el primer resto 1 módulo 3
desde allí, de haberlo antes del final, no puede tener bit par.
El auxiliar izquierdo de [F4-235](UN_SIGNO.md) daría un visitante
más corto con un impar adicional en ese sufijo, ya pagado en
el prefijo eliminado. Lo prueban
[CodexBMinimo](../../codexB/CodexBGlobal/CodexBMinimo.lean)
y la [auditoría local](evidencia/global/axiomas.txt).

Para \(e\le16\), cada entrada par de \(y\) aporta a lo sumo
\(\lambda/2\) a su energía y hay a lo sumo 150 de ellas por
[CodexBEnergia](../../codexB/CodexBGlobal/CodexBEnergia.lean).
Con esto B separa dos tramos.

* **Corto**, \(-10\le e\le16\). En este caso \(k=d-373\ge0\).
  Escribir \(y+1=\lfloor\lambda(x+1)\rfloor-s\) y
  \(f_0=\{\lambda(x+1)\}\). Por la identidad de energía
  \(s+f_0=E_d(y)-\lambda A_*\). Se recorren \(-1\le s\le75\)
  con \(1-f_0\le\lambda C\) para \(s=-1\) y \(s\ge1\) en empate.
  El prefijo hasta \(k\), incluido el aviso, se comprueba
  en las columnas de \(t\bmod3^{(e-2)_+}\). Alinear
  \(X=T^{16}x\), \(Y=T^k y\), con
  \[
  \begin{split}
    g&=16+e-w_k(y),\\
    D&=3^{(-g)_+}(X+1)-3^{g_+}(Y+1),\\
    U_D&=2^{16}D/3^{16+(-g)_+}.
  \end{split}
  \]
  A fecha efectiva 16 el peso efectivo de \(Y\) es \(16-g\).
  En sus 373 pasos se actualizan fecha, peso y energía \(G\)
  con esas coordenadas. Su peso final es \(W+h\), y
  \(G=U_D+A_*\), por la identidad de energía. Desde el primer
  paso original se exige \(3^w>2^j\) en coordenadas efectivas
  y el aviso si \(w=P(j)=\min\{p:3^p>2^j\}\).
  El caso \(k=0\) empieza con peso 10, admite el primer bit
  impar y exige el piso tras él. El aviso pasado se puede olvidar
  al entrar en 16. Cada palabra desde \(Y\) selecciona una clase
  binaria de \(t\) en la columna fijada, porque el incremento de
  \(Y\) por su período ternario completo es \(3^{32-g}\), impar.
* **Largo**, \(e=-r',\ r'\ge11\). Escribir
  \(m=\lceil r'\log_2 3\rceil,\ d=J-m\).
  Para una palabra de \(y\) de longitud \(d\) quedan fijos
  \(y\bmod2^d\) y \(E_d(y)\). Fijados los tritos y un prefijo de
  \(x\) hasta \(j=m-l\ge16\), los valores de \(\lambda(x+1)\)
  recorren una malla circular de paso \(2^{-l}\) módulo \(2^d\).
  Por (1) la proporción por palabra es a lo sumo
  \(2^{-d}[2^{-l}+\lambda(C-E_j(x)+R_j(x)/3)]\).
  Si el peso efectivo final es 248, \(h=0\). Entonces se sustituye
  \(C-E_j+R_j/3\) por
  \((C-E_j)(1-\max(0,2^J/3^{248}-R_j)/C)\) por el aumento mínimo
  de energía. Se usa el mejor promedio sobre prefijos para
  \(0\le l\le\min(15,m-16)\) en cada una de las dos situaciones.
  El recuento desde el primer impar exige piso y aviso.
  [Los 137 relojes](evidencia/global/largos.csv) incluyen los de coste cero.

En el tramo corto, \(D=0,\ g\le0\) se paga descartando la
columna. Sea \(f\) la fracción que queda. Para \(D=0,\ 1\le g\le6\)
se protegen las palabras binarias de \(x\) frente a los seis rivales
\(Y+1=(X+1)/3^g\) **en toda columna**. Hasta 42 se recorren juntos
los sitios. En cada prefijo retenido se toma la parte positiva
del número inferior de sufijos de \(x\) menos la suma de números
superiores de los rivales. Se exige altura, peso final al menos
248 y energía a lo sumo \(C\). Los costes en unidades de
\(1/32768\) se redondean hacia arriba para \(x\) y hacia abajo
para sus rivales. Véase la sección 3.2 de B para la selección
inicial, que se usa también en F4-290.

Se puede por tanto **escoger y fijar** por prefijo exactamente
esa cantidad de palabras protegidas. La elección es común a todos
los tritos, ya que \(X\), los seis rivales y sus paridades hasta
el corte sólo necesitan los bits de \(t\). Sea \(A\) la proporción
binaria así elegida, la [neta de la tabla](evidencia/global/base.txt)
dividida por \(2^{373}\). El tramo largo cuesta a lo sumo \(L\)
por columna, usando como prefijos los antecesores de las hojas de
saldo positivo hasta 42 y ampliándolos por coste redondeado abajo.
Aquí \(10^9 A>182{,}878832\), \(10^9 L<44{,}813193\).

Para \(D\ne0\) se resta por estado la unión de las columnas aún
activas donde puede aparecer, multiplicada por el número de
palabras de \(Y\) compatibles con su franja. El coste de cada par
se redondea hacia abajo en unidades de \(1/1024\). Se pide que la
suma entera pertenezca a
\[
 [\max(0,\lceil1024(U_D-\Delta)\rceil-150),\
              \lfloor1024(U_D+C)\rfloor].                       \tag{2}
\]
Si el extremo superior supera 16384 se cobra todo desborde que
pueda tocar la franja. El límite de B es \(f(A-L)\) menos este
coste, permitiendo solapes entre estados.

### Segunda implementación

[El recuento por sitios](control/energiaGlobal.cpp) usa el cociente
\(v=(x+1)/65536\) y las elevaciones de \(X\) y de cada rival.
B usa diferencias de energías y una capa actualizada en el sitio.
Nuestro programa usa capas distintas e intercambia filas y suma
en seis enteros de 64 bits por coeficiente. Hay a lo sumo \(2^{373}\)
palabras de cada arranque. Incluso las sumas de seis competidores
caben. La suma ponderada de energías de prefijo usa una cifra
adicional. Los precios se calculan con
[enteros de Python](control/prepararGlobal.py).

[Las columnas](control/columnasGlobal.cpp) se cuentan por hojas de
un árbol de residuos bajos, suprimiendo nodos ya pagados por su
antecesor. B reúne intervalos de tritos invertidos. Se cotejaron
las [huellas completas](evidencia/global/matrices.sha256) del saldo
binario, los momentos de prefijos, las tablas con aviso en 16 y los
cinco archivos de columnas con [los de B](../../codexB/CodexBGlobal/CodexBHuellas.txt).
También coinciden los 137 pares de recuentos por propagación desde
ambos extremos y las cinco fracciones finales originales.

## F4-290. El cruce de once estados con los prefijos de origen

La resta por (2) paga algunas palabras de \(Y\) que implican un
prefijo de \(x\) ya descartado al construir \(A\). Se cruzan
[once estados](evidencia/global/interseccion.csv) de coste apreciable
con la selección hasta fecha 32. La elección sólo afecta a la
fuerza de la cota. Se mantienen todos los otros descuentos.

Entre las \(2^{16}\) palabras de origen entre 16 y 32 quedan
25339 candidatas. Para esto se usan el piso y \(E\le C\) de \(x\).
Se mantienen los rivales iniciales de desplazamiento cero mientras
superen el piso y \(G\le C\). Si en un paso uno de ellos cumple
\(g'=w_x-w_y\le0\) y
\(0\le3^{-g'}(X_{\rm actual}+1)-(Y_{\rm actual}+1)<2^{-g'}\),
se aparta el prefijo, como ya se hizo al formar \(A\).

Para cada uno de los once pares, \(g\ge0,\ 3^g\mid D\).
Al variar \(v\) en un período binario de longitud \(2^{16}\) se
pueden evaluar simultáneamente
\[
      X+1=3^{16}v,\qquad Y+1=3^{16-g}v-D/3^g .
\]
Sus primeras dieciséis paridades se corresponden biyectivamente
por las pendientes impares. Conservar las de \(Y\) cuyo \(X\)
aún es candidato. Aplicar piso y aviso a \(Y\), restar su coste
consumido en (2) y consultar la tabla de continuaciones a fecha
32 con el aviso pendiente. Cada continuación de \(Y\) fija una
sola continuación de \(x\). El cálculo sin filtrar recupera el
número de (2) en los once estados.

En particular para \((g,D)=(4,729)\) se pasa de más de
6,03686 a menos de 1,91914 por mil millones en cada columna que
lo lleva. En 524287 aparece en todas las activas. Llamamos \(B'\)
al coste corto no nulo ya corregido, en unidades de la masa del
padre. Por ahora se tiene \(f(A-L)-B'\) para \(S_{16}\).
La reducción se contrastó por [sitios](control/centrosGlobal.cpp)
y por [diferencias de paridad](control/contrastarCentros.py).

## F4-291. Cortar en los dos tritos del padre

Supongamos \(S_{16}\) pero hay pase a alguna precisión mayor.
A esa precisión fijar banda y destino, y elegir de nuevo el menor
reloj. El exceso de peso \(e\) supera 16. Desde el destino cortar
la inversión al alcanzar **\(W+h+2\) impares**. Es un corte
anterior en la inversión al de \(W+h+16\). Permite calcular
el coste de las continuaciones en la medida conjunta del padre.

Denotar ahora por \(y\) el sitio impar del corte, por \(d\) los
pasos que le quedan al destino y por \(\lambda\) su precio.
Por \(S_{16}\) y por la imposibilidad de \(2^{d-J}=9\),
\[
   d=393+i,\quad i\ge0,\qquad
   \lambda=2^{4+i}/9>1,\qquad w_d(y)=W+h+2.                    \tag{3}
\]
En el otro tramo faltan **al menos 15 impares**. Sobre el tramo
de \(y\) se conservan \(R_j(y)\le\lambda\) y la prohibición del
primer signo par si \(\lambda/R_j(y)<3\). Por tanto,
\[
 y+1+E_d(y)=\lambda(x+1+A_*),\quad
 \frac{E_d(y)}{\lambda}\le\frac{143+i}{2}.
\]
En efecto cada par aporta como máximo \(\lambda/2\) y hay a lo
sumo \(393+i-248-2\) pares. Estos controles se prueban en
[CentroGlobal](lean/CentroGlobal.lean), usando el reloj mínimo de B.

Para cada \(i\), escribir \(k=20+i\),
\(f_i=\{2^k a/9\}\). Se ha de tener
\[
 \begin{split}
    y+1 &=\lfloor 2^k a/9\rfloor-s+2^k t,\\
    -\lambda C &\le s+f_i
       \le\lambda((143+i)/2+\Delta), \qquad y\ {\rm impar}.       \tag{4}
 \end{split}
\]
Esta lista de \(s\) es independiente de **todos** los tritos
adicionales. También lo son los primeros \(k\) bits de \(y\) y los
restos a partir de su primer paso. Se verifican en ellos el piso
y el aviso. En el sitio inicial se puede olvidar el aviso.

Alinear \(X\) e \(Y=T^k y\) en 16 como en el tramo corto, ahora
con \(g=18-w_k(y)\). Tanto \(D\) como \(U_D\) son constantes
al variar \(t\). El incremento de \(Y\) por una unidad de \(t\)
es \(3^{w_k(y)}\). El piso en \(k\) da \(g\le5\).
Permanecen \(G=U_D+A_*\), \(G\le(143+i)/2\) y el peso efectivo
final \(W+h\). Para \(0\le i<15\) contamos estos tres grupos.

* Si \(D=0,\ g>0\), el rival ya se evitó al elegir \(A\).
* Si \(D=0,\ g\le0\), se cobrará el coste ternario de ese \(s\)
  para todos los bits del padre.
* Si \(D\ne0\), exigir \(U_D\ge-C\) y \(U_D\le(143+i)/2+\Delta\).
  Usar (2) con \(143+i\) en vez de 150. Cada par aporta menos
  de una unidad de error y la cantidad de pares en el tramo
  restante está acotada por \(143+i\). Se recorta la cuenta a
  \(2^{373}A\), pues sólo esas palabras se eligieron. Si el peso
  efectivo de partida excede 26 se usa directamente ese máximo.

En la tercera fila, las condiciones de la palabra restante de
\(Y\) se leen sólo en \(t\bmod2^{373}\). La posible continuación
inversa desde \(y\) se lee en los **tritos** de \(t\), pues (4)
tiene coeficiente unidad en ellos. Ésta es la independencia que
permite multiplicar los dos costes antes de condicionar por
ninguna columna. Los [75 recuentos](evidencia/global/centros.csv)
coinciden por simulación directa en \(t=1\) y por bloques
de doce bits en \(t=0\).

## F4-292. Coste ternario de las continuaciones

Al seguir invirtiendo desde \(y\), tras \(l\) pasos y \(r\)
impares adicionales el precio es
\[
                      \mu=2^{4+i+l}/3^{2+r}.
\]
Se detiene en el primer cruce por debajo de 1. No puede haber
igualdad. El visitante mínimo obliga a pagar sólo si \(r>14\).
En cada paso intermedio el sitio ya viene de un impar en el
sentido directo, por lo que tiene resto 1 o 2 módulo 3.
Si \(\mu<3\) no se permite que el primer resto 1 del recorrido
ya conocido hacia el destino tenga bit par. Esto es
[CentroGlobal.condicion e invertir](lean/CentroGlobal.lean).
Se mantiene una marca de ese primer resto 1 con bit par. Se
empieza sin marca, relajando el signo que hubiera después de \(y\).

El trito de \(y\) es uniforme por (4). Se empieza con masa \(1/3\)
en cada resto 1 y 2. El cero no puede cruzar, pues sólo admite
doblar y conserva el resto cero. La suma siguiente permite contar
una misma columna varias veces si hay varias rutas.

* Inversa par. El precio se duplica. Se conserva la masa, el resto
  se intercambia y hay marca si ahora se está en 1 o si se venía
  con marca. Descartar una marca a precio menor que 3.
* Inversa impar. Requiere estar en 2. El precio se multiplica por
  \(2/3\). Si hay cruce y se superaron los catorce impares se paga
  la masa entera de esa rama. Un cruce anterior termina sin cobro.
  Si no hay cruce, el nuevo resto es uniforme. En 1 se limpia la
  marca porque el bit es impar. En 2 se conserva y se comprueba
  la prohibición. Cada una de estas ramas lleva un tercio.

En efecto, con un trito ya visto el sitio varía como \(a+3bq\),
\(3\nmid b\), con \(q\) ternario uniforme. Doblar conserva esa
forma. En la inversa impar se divide por tres tras multiplicar
por dos y restar uno. El coeficiente pasa a ser \(2b\).
Por inducción quedan justificados los pesos en cada ruta,
aunque las distintas rutas no sean independientes.

## F4-293. Dos cotas para la parte sin enumerar

Desde un sitio con tritos uniformes y precio inicial \(P/Q>1\),
la masa que admite una inversión hasta precio a lo sumo 1 es
\(\le Q^2/P^2\). En un horizonte finito, los precios tras la rama
par e impar son \(2P/Q\) y \(2P/(3Q)\). Se puede cobrar siempre
la primera y un tercio de la segunda. La cota se conserva porque
\(1/4+9/(3\cdot4)=1\). En un cruce basta cobrar 1.
Con un trito conocido se puede cobrar **tres veces** la cota
al restringirse a esa clase.

[ColaInversa](lean/ColaInversa.lean) formaliza la cobertura finita
por listas de parámetros. Para cualquier \(a,b\ge0,\ 3\nmid b\),
en \(0\le t<3^n\) la cantidad de parámetros distintos que admiten
la ganancia en a lo sumo \(n\) pasos desde \(a+bt\), multiplicada
por \(P^2\), es a lo sumo \(3^n Q^2\). Desde \(a+3bt\) es a lo
sumo \(3^n\cdot3 Q^2\). La primera prueba divide la inversión par
en tres intervalos y toma para la impar el único trito posible.
La segunda inyecta en una lista para un plazo un paso mayor.
La legalidad de cada palabra inversa de \(r\) impares sólo usa
\(r\) tritos. Pasar a la unión creciente en el plazo da las
mismas cotas de medida.

Se aplica esta prueba de dos maneras.

1. Después de 128 pasos adicionales en F4-292 se conoce un trito
   del sitio. Cobrar \(3/\mu^2\) por la masa de cada estado vivo.
   Es la columna `resto` de [la tabla de precios](evidencia/global/pasos.csv).
   La columna `coste` suma los cruces ya cobrados y ese resto.
   Denotarla por \(P_i\).
2. Para \(i\ge I=15\), en (4) hay a lo sumo
   \(1+\lambda((143+i)/4+(C+\Delta)/2)\) impares. Por cada
   uno se puede aplicar \(1/\lambda^2\), **antes de fijar tritos**,
   porque el coeficiente de \(t\) en (4) es \(2^k\).
   Todas las palabras binarias seleccionadas se pueden cobrar.
   Con \(\lambda_I=2^{4+I}/9\), la suma es a lo sumo
   \[
          \delta=\frac4{3\lambda_I^2}+
             \frac{(144+I)/2+C+\Delta}{\lambda_I}.
   \]
   El coste conjunto de esta cola es \(A\delta\), inferior a
   \(0{,}251540\) por mil millones. No se usa tal cota
   condicionada a catorce tritos ya conocidos.

## F4-294. Resta en la medida conjunta

Para el padre fijado, sea \(c_i\) la columna `ceros` de los centros
y \(g_i\) el entero `gasto` de las filas de desplazamiento no nulo.
Escribir
\[
             P_0^*=\sum_{i<I}c_iP_i,\qquad
             P_1^*=2^{-373}\sum_{i<I}g_iP_i.
\]
El primer coste afecta sólo a tritos. En efecto, para cada \(s\)
con \(D=0,\ g\le0\), se omiten los bits y se paga la existencia
de una continuación inversa según F4-292. Por (4) es una condición
en los tritos. Queda una fracción ternaria de al menos \(f-P_0^*\).
En cada columna así retenida están disponibles las mismas \(A\)
palabras en unidades de masa binaria. La pérdida larga es a lo
sumo \(L\) por columna, incluso si se han descartado otras.
Las pérdidas cortas con \(D\ne0\) se cobran enteras con el valor
\(B'\) sobre las columnas originales admitidas. El segundo coste
\(P_1^*\) usa la independencia de F4-291 sin condicionar. De aquí
\[
         \Pr(S_\infty,\ W\ge248,\ E_J\le C)
         \ \ge\ (f-P_0^*)(A-L)-B'-P_1^*-A\delta.               \tag{5}
\]

Todos los términos son racionales y están guardados en
[el saldo](evidencia/global/saldo.csv). Los campos `cero`, `otros`
y `cola` son \(P_0^*, P_1^*,\delta\) respectivamente.
[Una cuenta](control/saldoGlobal.py) propaga palabras de inversión
con sus multiplicidades desde el centro. [La otra](control/contrastarGlobal.py)
empieza en el horizonte, con cada resto y marca conocidos, y
recupera los precios y las sumas hacia atrás. Se cotejaron todas
las fracciones. Aun pagando \(A P_0^*\) completo en vez de
\((A-L)P_0^*\), en 524287 quedarían más de 101,037736 por mil
millones y en los otros cuatro más de 104.

## F4-295. El reloj libre en las casillas enteras

Fijar cualquier \(b\ge0\). Partir la medida por los \(2^{373}3^b\)
pares de palabra binaria y resto ternario de \(t\). Tienen igual
masa. Como cada medida condicionada es a lo sumo uno, al menos
una fracción dada por (5) de los pares tiene **medida condicionada
positiva** de bandas libres a toda precisión y peso \(W\ge248\).
Este último peso sólo depende de la palabra.

Cada uno de esos pares es una progresión
\(x=A_0+2^{389}3^{2+b}v\) con \(3^W>2^{389}\).
Usar [F4-288 para una subclase con bandas libres](RELOJ_NATURAL.md#una-subclase-con-bandas-libres).
Para todo \(n\) suficientemente grande hay
\(\gg 2^{\beta n}(1+n)^{-3/2}\) enteros de esa misma progresión
con \(H(x)>n\) y \(x\in[K2^n,2K2^n)\), para una constante \(K\).
Para cada \(b\) las constantes se pueden uniformar por finitud.
En particular no hay tope de fecha del origen para todos los
enteros de la casilla, aunque se permita **cualquier** fecha del
socio. Esto demuestra el resultado del comienzo.

Además, por [F4-261](CEROS_AISLADOS.md), \(S\) persiste bajo unos
y excluye \(D\) y \(R\) en esos destinos de resto no nulo. En una
rama de unos con los tritos de \(S_\infty\), ningún cierre
\(D\) o \((L\ \text{y}\ R)\) de [F4-256](FIN_DE_RACHA.md)
puede haberse dado antes. Cada árbol finito que lea bits y tritos
tiene precisión máxima finita, así que se puede realizar ese
prefijo en enteros. Esta observación cubre también los cierres
que esperan hasta el primer resto 1, cuya fecha no estaba
acotada de antemano. La [inclusión de la unión actual](SALDO_MINIMOS.md#f4-282-coinciden-los-dos-mínimos)
se sigue aplicando.

### Qué queda fuera

El límite permite variar el entero al variar el plazo. Deja abierta
la posibilidad de probar para cada entero una reunión en fecha
dependiente del propio entero y sin máximo por casilla.
No se aplica a una fracción reunida dentro de cada casilla.
No da una órbita que escape ni un ciclo adicional.

### Controles

Se requiere Lean 4.35.0-rc2, Python, un compilador C++17 con
enteros de 128 bits y orden de bytes pequeño primero para los
archivos binarios. Las [fuentes de B](evidencia/global/lecturasB.sha256)
se consultan en lectura y la compilación usa copias temporales.
La reproducción del cálculo original de B se hizo aparte con GMP.
La versión local independiente prescinde de GMP.

```bash
bash control/comprobarGlobal.sh formal
bash control/comprobarGlobal.sh datos
```

El [control de axiomas](evidencia/global/axiomas.txt) y
`leanchecker` cubren los lemas indicados. La reducción de la cuenta,
la medida, el paso al límite y la aplicación de F4-288 son pruebas
escritas. Las sumas finitas son cálculos exactos externos.
