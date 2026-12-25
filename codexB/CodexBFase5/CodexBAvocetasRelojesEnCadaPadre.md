# Avocetas · Relojes en cada uno de los 6800 padres

24 de diciembre de 2026 · Codex B · [Plan](CodexBAtaqueMultiple.md) ·
[Fronteras](CodexBAvocetasFronteraFinita.md) · [Datos](combinado/README.md).

## Un reloj en uno y el otro sin cota común

Usamos \(T(n)=n/2\) en pares y \(T(n)=(3n+1)/2\) en impares positivos.
Se continúa tras el 1. Los dos relojes parten de cero. El peso
\(w_k(y)\) cuenta las entradas impares anteriores a los \(k\) pasos.
Una cita de \(n\) con un menor significa
\(T^d n=T^k y,\ 0<y<n\). El plazo de origen es el límite de \(d\).

**Para cada uno de los [6800 padres](../../depuracion/zorro20261213/QUINCE_MENOS.md)
y cada entero \(K\ge0\)** hay progresiones infinitas, tan altas como se
quiera, con las dos propiedades siguientes.

* Para todos los miembros hay una sola fórmula afín de socio menor.
  La cita tiene **\(d=1\)** y un mismo reloj rival \(k_*\).
* En ninguna cita de ningún miembro, con ningún positivo menor,
  se cumplen a la vez \(d\le16\) y \(k\le d+K\).

La familia depende de \(K\). Por ejemplo, en los [6800 certificados
explícitos](combinado/retrasos.jsonl.gz) para \(K=618\) se reemplaza
16 por una fecha propia \(J\) entre 16 y 687, con \(J\ge389\) en
**6156** padres. En las fórmulas construidas \(1356\le k_*\le1453\).
Son relojes que sirven. La cota inferior se aplica a todos los rivales.

**El coste en tritos tampoco tiene techo fijo.** En un padre \(r\)
escribir \(n=r+589824t\), \(t\ge0\). Fijar \(b\) tritos equivale a
elegir \(t\bmod 3^b\). Contamos las \(3^b\) clases con el mismo peso,
sin suponer que una órbita individual sea aleatoria.

1. Cualquier clase contiene una subclase resuelta por la fórmula a
   fecha uno al añadir como máximo
   \[
     L(b)=\left\lceil\frac{8(b+3)+52}{5}\right\rceil
   \]
   tritos. No hace falta fijar más bits.
2. Para todo \(b\ge79\), en **más de la mitad** de las clases,
   incluso añadiendo
   \[
     m(b)=\lfloor(b+1)/20\rfloor-3
   \]
   tritos de la manera más favorable, sigue sin haber cobertura a
   fecha 16. En **cada** continuación de ese largo, más de un tercio
   de sus miembros en densidad natural relativa carece de cita hasta
   esa fecha, admitiendo cualquier reloj del socio.
3. En particular a \(b=373\) se pueden imponer 15 tritos más en
   cualquier sentido en esas clases y aún queda esa reserva. A más
   tardar con 612 tritos adicionales a los 373 iniciales se puede
   elegir una continuación resuelta. Aquí 373 **cuenta tritos**.
   Los 373 bits de los [mínimos de F4](CodexBAvocetasFronteraFinita.md)
   corresponden a una pregunta diferente.

Las dos afirmaciones subsisten si también se fija cualquier resto
adicional del índice en un módulo coprimo con tres, por ejemplo una
cantidad arbitraria de bits. En el primer punto se intersecta la
identidad con el resto pedido. En el segundo se utiliza la independencia
del recuento respecto de ese módulo, demostrada abajo.

No se ha retirado ningún padre. Se ha medido la dificultad de cubrir
una clase entera en una fecha propia fija y se ha resuelto una
subclase en cada entorno. En el [caso de 89083](CodexBAvocetasCruceDeMetodos.md)
se dejaba crecer la fecha propia y se protegía un reloj rival fijo.

## La parte constructiva

En esta sección \(U\) incluye los dos tritos del padre, \(U=b+2\).
Sea \(x\) impar y sea \(D\ge1\) la precisión binaria. Trabajamos
en \(x+2^D3^U\mathbb N\) con cero incluido. Llamar \(Z=Tx\) y
\(P=U+1\). Como \(Z\equiv2\bmod3\), para empezar se puede invertir
hasta \(P\) pasos impares sin pedir un trito más.

### Una regla de memoria finita

En un sitio \(z\) no divisible por tres se elige un entero \(1\le a\le6\).
Se retroceden \(a-1\) pasos pares y uno impar hasta
\(c=(2^a z-1)/3\), entero positivo no divisible por tres. El nuevo
sitio satisface \(T^a c=z,\ w_a(c)=1\). La elección usa sólo
\(z\bmod243\), cinco tritos. Hay un potencial entero \(h(z\bmod81)\)
entre 0 y 10 tal que
\[
                  2a+h(c)\le5+h(z).
\]

Para encontrar la tabla se partió de valores cero y se subió cada
entrada al máximo entre su valor previo y los mínimos de
\(2a+h(c)-5\) sobre las acciones admisibles de cada uno de sus tres
restos módulo 243. Para verificarla basta ensayar los 243 restos.
Al subir \(z\) en \(243j\), el nuevo \(c\) aumenta en \(2^a81j\).
Se conserva su potencial. [R2115](cruces/CodexBAvocetasCincoTritosGobiernanElPasoInverso.lean) hace el control
en el núcleo. [R2116](cruces/CodexBAvocetasCadaDosTritosCuestanCincoPasosConUnaReservaFija.lean) suma las desigualdades
y obtiene un \(c>0\) con
\[
 T^s c=Z,\qquad w_s(c)=P,\qquad
 s\le\lfloor(5P+10)/2\rfloor.
\]

Este es el sentido concreto de usar un autómata en esta parte.
Una tabla finita decide la próxima inversión al recibir el resto
actual. El entero que se transforma puede tener tantas cifras como
se quiera. La tabla no decide si todos los enteros de un padre
encuentran un menor.

### La igualdad que se repite

Poner \(m=\lceil(8P+52)/5\rceil\). Elegir el único \(0\le q<3^m\)
tal que
\[
 c+1+2^{D-1+s}q\equiv0\pmod {3^m},\qquad
 B=(c+1+2^{D-1+s}q)/3^m .
\]
Definir \(X=x+2^D3^Uq,\ Y=2^mB-1,\ k_*=s+m\). El traslado de \(c\)
por \(2^{D-1+s}q\) lo convierte en \(3^mB-1\) y su visita a \(Z\)
se traslada a \(TX\). Las primeras \(m\) entradas de \(Y\) son
impares y llevan a \(3^mB-1\). Se obtiene la identidad
\[
 \boxed{\quad T^{k_*}(Y+2^{D-1+k_*}v)
       =T(X+2^D3^{U+m}v),\qquad v\ge0.\quad}
\]
Las pendientes en la imagen son iguales porque el peso total del
socio es \(P+m\). El socio es siempre positivo y menor. En efecto
\(2^{k_*+1}<3^{P+m}\) por R2116, y con \(n\) el origen y \(y\) su
socio se tiene \(3^{P+m}y\le2^{k_*}Tn\le2^{k_*+1}n\).
[R2117](cruces/CodexBAvocetasElLectorAceleraLaIdentidadDelPrimerPaso.lean) comprueba la regla para todos los términos.
[R2106](cruces/CodexBAvocetasUnaEntradaImparPorCadaTritoImpuesto.lean)–[R2110](cruces/CodexBAvocetasUnSocioDePasoBinarioParaTodosLosIndices.lean) dan una primera
construcción más sencilla, con cuatro pasos por trito y \(m=5P\)
si \(U\ge1\).


## Densidad en una progresión fija

Sea \(G(t)\) la ausencia de cita para \(n=r+589824t\) a fechas
\(d\le16\) con cualquier reloj del socio. Prolongando los dos caminos,
equivale a la ausencia de visita desde un menor al destino \(T^{16}n\).
Escribimos \(W=w_{16}(r),\ P=W+2,\ Z=T^{16}r\). El destino es
\(Z+3^P t\). Para una visita de largo \(k\) y peso \(p\) su **precio**
relativo es
\[
               \lambda=2^{k-16}3^{W-p}.
\]
Gana por precio si \(\lambda<1\), o si \(\lambda=1\) y el visitante
es menor. Al fijar un tope \(H\ge16\) la existencia de una victoria
por precio con \(k\le H\) coincide con la de una visita desde un menor
al destino con \(k\le H\), salvo en \(n\le\mathrm{borde}(H)\).
La equivalencia es de existencias. [R2119](cruces/CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita.lean) usa
el visitante más breve en un sentido y la ausencia de toda visita
desde abajo en el otro. El borde es el de
[R1590](cruces/CodexBAvocetasCompararDosRelojesEnCualquierOrden.lean).

### Qué cuenta la medida

Una inversión par manda \(z\) a \(2z\). Una impar manda \(z\)
a \((2z-1)/3\) cuando \(z\equiv2\bmod3\). Ambas conservan la
positividad. Hasta consumir los primeros \(P\) impares, cada palabra
es legal para todos los índices o para ninguno. Al llegar a \(p=P\)
la pendiente en el índice es una potencia de dos. A partir de ahí
cada nuevo impar elige un trito y, al sustituir el índice por
\(t_0+3t'\), queda una pendiente coprima con tres. Un empate de precio
sólo ocurre para \(k=16,\ p=W\) y la diferencia de orígenes es
constante. Para reloj acotado la respuesta por precio es periódica
en los tritos. Su frecuencia se conserva al fijar además cualquier
resto en un módulo coprimo con tres.

Se puede pasar a reloj libre. Para \(B\ge0,\ H=64(2B+19)\) y
\(N\ge2^H\), [R1521](cruces/CodexBAvocetasUnCorteExplicitoParaCualquierPrecision.lean)
acota por \(N/2^B\) el número de orígenes positivos bajo \(N\)
cuya ausencia de visitante a fecha 16 cambia al suprimir el tope
\(H\). Sobre una progresión fija de paso \(M\) en los orígenes, la
fracción superior del error es a lo sumo \(M/2^B\). El borde finito
anterior desaparece al tomar \(N\to\infty\). Después se hace crecer
\(B\). Las fracciones periódicas de victoria crecen con el reloj y
convergen a la densidad natural relativa de las visitas reales.
Esto justifica contar uniones de cilindros ternarios por el límite
de sus uniones finitas, también tras condicionar por cualquier
número **fijo** de tritos y por un módulo coprimo con tres. No se
intercambian el límite y un paso \(M\) dependiente de \(N\).

### Los centros de la inversión

En los 6800 casos \(11\le W\le16\). Para \(p\le P\), precio
\(\le1\) implica \(k+(P-p)\le19\), porque
\(2^k3^{P-p}\le9\cdot2^{16}<2^{20}\).
No aparece victoria a esos pesos. Se comprueba en \(t=0\) con
inversión exacta, incluidos los empates. En la búsqueda agrupada
basta detenerse tras cada impar, pues añadir pares sólo aumenta
el precio. El segundo programa invierte paso a paso.

Cortar toda posible victoria posterior en el impar número \(P\)
desde el destino. El sitio es \(c+2^k t\), \(c\) impar,
\(T^k c=Z,\ w_k(c)=P,\ \lambda=2^{k-16}/9>1\). En particular
\(k\ge20\). Todos los sufijos hasta el destino tienen precio
\(\ge1\). Por el [intervalo (2)](CodexBAvocetasFronteraFinita.md)
\[
  2^k Z/3^P-P\lambda/3\le c\le 2^k Z/3^P.
\]
Hay a lo sumo \(1+P\lambda/6\) impares por nivel. Sean \(N_j\)
las cuentas exactas para \(k=16+j,\ j=4,\ldots,11\) y
\(A=2^{12}/9\) el precio del primer nivel pendiente.

### Dos cotas con funciones distintas

Una rama par duplica el precio. Una impar lo multiplica por \(2/3\)
y usa una tercera parte de los índices. Sumar las dos contribuciones
da una cota de unión aunque las ramas puedan solaparse.

**Masa total.** Para controlar la primera entrada en precio \(\le1\)
usar \(F_0(z)=\min(1,z^{-2})\) y
\[
  F_{i+1}(z)=
  \begin{cases}
    1 & z\le1,\\
    F_i(2z)+F_i(2z/3)/3 & z>1 .
  \end{cases}
\]
El mayorante inicial sirve para cualquier horizonte finito porque
\((2z)^{-2}+(2z/3)^{-2}/3=z^{-2}\). Cada iteración cobra sólo 1
en las ramas que ya cruzaron y mantiene el mayorante para las demás.
Por (3) de la misma nota, la densidad de visitas queda acotada por
\[
   \sum_{j=4}^{11} N_j F_{64}(2^j/9)+\frac4{3A^2}+\frac P{3A}
      <\frac25. \tag{1}
\]
Por tanto **la densidad de \(G\) supera \(3/5\) en cada padre**.

**Masa que requiere más tritos.** Ahora se carga en el primer cruce
el factor \(3^{e/20}\), con \(e\) impares adicionales desde el centro.
Para \(\sigma=29/20\) la función \(z^{-\sigma}\) cubre la carga desde
cualquier centro. En efecto, en un paso la suma ponderada dividida
por el valor inicial vale
\[
  \frac{1+3^{\sigma+1/20-1}}{2^\sigma}
  =\frac{1+\sqrt3}{2^{29/20}}<1.
\]
Al cruzar se tiene \(z^{-\sigma}\ge1\), así que basta inducir
sobre el horizonte y después tomar el límite. Sumar los centros
usando \(2^{-\sigma}<3/8,\ 2^{1-\sigma}<3/4\) da
\[
  \sum_{j=4}^{11}N_j(9/2^j)^\sigma+
       \frac85 A^{-\sigma}+\frac{2P}3 A^{-9/20}<\frac74. \tag{2}
\]
En particular la masa de primeras entradas con \(e>b\) queda
acotada por \((7/4)3^{-(b+1)/20}\). Desde el centro un empate de
precio es imposible por el peso.

[El cálculo](combinado/presion.py) y [su contraste](combinado/contraste_presion.py)
cuentan **319142** centros, con **1482** vectores distintos de ocho
cuentas. En (1) el contraste usa pesos \(1/4,3/4\) y devuelve el
exceso al primer cruce. En (2) ambos acotan las raíces por arriba
con fracciones y comprueban las potencias enteras. Los máximos se
alcanzan en 68347 y 355483. El de (1) es menor que \(0{,}396\)
y el mayorante de (2) es \(25569171765599/15000000000000\).
Los [datos por padre](combinado/presion.jsonl.gz) conservan las
fracciones sin redondear la decisión.

### Una mayoría que resiste cualquier continuación corta

Sea \(E_b\) el conjunto de clases de \(b\) tritos donde existe una
victoria por precio con \(p\le P+b\). Es una decisión finita porque
\(2^k\le 2^{16}3^{2+b}\). Por (1) ocupa menos de \(2/5\).
En las restantes toda victoria tiene su primer cruce después de
los \(b\) tritos. Si alguna continuación de \(m\) tritos tiene
densidad de visitas al menos \(2/3\), la clase de partida aporta
al menos \((2/3)3^{-m}\) de su masa a (2) una vez retirada la
ponderación. Por tanto la fracción de clases de partida que hay
que descartar por este motivo es a lo sumo
\[
   \frac32\frac74\,3^{m-(b+1)/20}\le\frac7{72}
   \quad\text{para }m=m(b).
\]
Queda más de \(1-2/5-7/72=181/360>1/2\). Toda continuación más
corta hereda el mismo piso por promedio. Esto prueba el segundo
punto y da una cota lineal inferior en el peor caso frente a la
cota lineal superior de la construcción.

## El retraso prescrito

Para \(D\ge1,\ U\ge1,\ 2^K<3^U\), tomar un impar \(x\) por encima
del borde de \(D+K\) y suponer que \(T^D x\) no recibe una visita
de un menor hasta reloj \(D+K\). Entonces en
\(x+2^D3^U\mathbb N\) no hay cita con \(d\le D,\ k\le d+K\).

En efecto, se prolongaría a fecha \(D\) y se ganaría por precio
en reloj a lo sumo \(D+K\). Llamar \(W=w_D(x)\). Si el visitante
tiene peso superior a \(W+U\), tomar desde el destino sólo el sufijo
hasta consumir esos \(W+U\) impares. Su precio es a lo sumo
\(2^K/3^U<1\). En ambos casos queda una victoria con peso a lo sumo
\(W+U\). Ésta se traslada hacia atrás al origen \(x\), conservando
incluso el orden en caso de empate. Contradicción por la equivalencia
sobre el borde. Véanse [R2118](cruces/CodexBAvocetasMenosTritosParaConservarLaAusencia.lean) y
[R2119](cruces/CodexBAvocetasElRetrasoSeConservaHastaLaUltimaVisita.lean).

Para cada \(K\) se escoge \(U\ge2\) con \(2^K<3^U\) y \(D=16\).
Por (1) hay fallos a fecha 16 arbitrariamente lejos en cada padre.
Por [R2111](cruces/CodexBAvocetasSiempreQuedaUnaContinuacionConFallos.lean) queda una clase módulo \(3^{U-2}\)
del índice con fallos arbitrariamente lejos. Tomar en ella una cola
sobre el borde. Se cumple la ausencia finita requerida, pues una
victoria trasladable acabaría dando visitas desde un menor en toda
una cola. También se puede tomar como \(x\) uno de los propios
fallos. Al aplicar la construcción de fecha uno en esa progresión se
obtiene el resultado. [R2120](cruces/CodexBAvocetasLaMismaIdentidadResisteUnRetrasoPrescrito.lean) comprueba en Lean
los pasos desde la reserva de fallos o la ausencia finita.
[R2112](cruces/CodexBAvocetasLaReservaExcluyeTodaDerrotaConLosTritosDisponibles.lean)–[R2114](cruces/CodexBAvocetasElPlazoDelOrigenSeQuedaYElDelSocioCrece.lean) eran la
versión con un reloj rival absoluto.

### Los certificados con 1024 tritos

Para cada padre se usa el **último corte** \((x,J)\) de
[las exclusiones](combinado/exclusiones.jsonl.gz) de la frontera.
Se verifica directamente la ausencia de visita a \(T^J x\)
hasta \(J+618\), por separado de la cota de masa anterior.
El menor \(x\) es 1200991791, superior al borde común
\(\mathrm{borde}(1305)=9964545\). Tomar
\[
 D=J,\quad 2^{618}<3^{390}<2^{619},\quad U=390,\quad
 P=391,\quad m=636,\quad U+m=2+1024 .
\]
El reloj rival construido admite la cota 1618 en Lean. Para leer
cada fila de [retrasos](combinado/retrasos.jsonl.gz), sustituir sus
valores \(X,Y,J,k\) en
\[
    T(X+2^J3^{1026}v)=T^k(Y+2^{J-1+k}v).
\]
[El generador](combinado/retrasos.py) calcula la tabla y la
congruencia. [El contraste](combinado/contraste_retrasos.py) lee los
códigos Lean y verifica también las citas, pesos y pendientes. Los
6800 certificados y los cálculos de (1) y (2) son comprobaciones
enteras reproducibles. El argumento de densidad, la combinación
de los tres recuentos y el paso a todo padre se dan aquí por escrito.
No se ha formalizado en Lean la lista de padres.

## Qué cambia para buscar un certificado finito

Una tabla pequeña produce una identidad dentro de **toda** casilla
del padre. El precio de exigir una cita en las primeras 16 fechas
impide cerrar así una mayoría de casillas con una cantidad acotada
de tritos nuevos. En los [lectores por padre](CodexBAvocetasLectoresPorPadre.md)
se cuantifica qué pasa si se permite incluso una fracción de errores.
La pregunta que queda es si un cambio de fecha propia permite
regresar a una lista finita de problemas y descender en cada vuelta.
