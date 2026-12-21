# Leonas y Perdices · Primera visita y primer precio

[Estado](ESTADO.md) · [Reloj natural](RELOJ_NATURAL.md) ·
[Agotamiento](PRIMER_GLOBAL.md) · [Cimas](CIMAS_PRECIO.md) ·
[Controles](control/comprobarPrimerPrecio.sh)

En el mapa \(T\) se divide el par por dos y se aplica \((3x+1)/2\)
al impar, continuando después de 1. Usamos positivos y dos fechas
enteras no negativas libres. El peso \(w_i(v)\) cuenta entradas
impares antes de \(i\) y \(G_i(v)=3^{w_i(v)}/2^i\). En la cita
\(T^dy=T^jx\) hay dos motivos para que pierda \(x\).

* En el orden físico pierde si \(y<x\). La primera fecha \(j\)
  de pérdida se llama \(H(x)\).
* Por precio pierde si \(G_d(y)>G_j(x)\), o en igualdad si \(y<x\).
  Se admite incluso \(y=x\). Sea \(H_{\rm pr}(x)\) la primera
  fecha \(j\) de pérdida por precio.

El mínimo vacío es infinito. Las derrotas persisten al prolongar
por el mismo sufijo. \(H_{\rm pr}(x)>j\) equivale a pasar todos
los \(A_{j,u}\) de [F4-283](RELOJ_NATURAL.md). En efecto cualquier
llegada usa un peso finito y al perder altura \(G_i(x)<1\) gana
el origen \(T^i x\) con reloj cero. Un
[permanente](../zorro20261213/victus3_20261218/PERMANENCIA.md) es
exactamente un origen con \(H_{\rm pr}=\infty\). Se tiene
\(H(1)=\infty,\ H_{\rm pr}(1)=2\).

**Resultados.** Los dos relojes coinciden desde 2 hasta 2.788.009.000.
Globalmente el conjunto de posibles diferencias tiene suma armónica
finita. Al refinar los bits y tritos alrededor de un entero, la ley
natural del primer reloj converge al valor del segundo en el centro.
Permanece abierta la igualdad para todo \(x>1\).

## F4-358. Dos controles del tramo pequeño

Para cualquier origen
\[
 P_j(x)=T^jx/G_j(x)=x+c_j(x),\qquad
 c_j(x)=\tfrac13\sum_{0\le i<j,\ T^i x\ {\rm impar}}1/G_i(x).
\]
Mientras no se ha perdido altura antes de \(j\), \(P_j(x)\le x+j\).
Un competidor por precio en esa fecha debe empezar en
\(0<y\le P_d(y)\le P_j(x)\).

Se cotejaron los 599999 enteros de 2 a 600000. Para cada uno se
compararon las siete columnas \(x,j,y,d,T^jx,w_j(x),w_d(y)\).
El dueño físico de un sitio es el menor origen que lo alcanza.
Se anota su primera llegada, aunque otro visitante menor que \(x\)
pueda usar menos pasos. El máximo \(j\) fue 167 en 401151 y el
máximo \(d\) fue 166 en 537112.
[Huella y frecuencias](evidencia/primerPrecio/recuento.txt).

1. [Dueños de sitios](control/duenoSitio.py) inserta en orden
   creciente las rutas hasta tocar un sitio ocupado. Después
   todos los sitios ya están en la unión anterior. En esa primera
   cita el dueño siempre alcanzó al menos el precio de la ruta
   nueva. La dominancia se transmite a todo el futuro y cada vuelta
   en el ciclo de 1 multiplica el precio por \(3/4\). Por inducción
   los dueños también tienen el mejor precio con su desempate.
   Se verifica además la altura y el plazo de los sitios nuevos.
2. [Recta entera](control/ganadorPrecio.py) recorre por separado
   hasta el primer descenso físico y hasta la primera pérdida de
   altura, incluso pasando por sitios ya ocupados. Para el primero
   basta lo insertado desde orígenes anteriores. Para el segundo,
   una ruta con prefijo de precio inferior a uno se puede mejorar
   quitando ese prefijo. Repetir da un competidor de prefijos altos
   por [acortar](lean/UltimaAltura.lean). Se busca la primera
   derrota en las dos tablas y se cotejan los ganadores.

Se incluyen los inicios hasta 600448 para el precio. No puede
faltar una mejora anterior o simultánea porque los prefijos del
consultado hasta la víspera conservan altura y \(j\le448\).
La segunda cuenta comprueba además que las consultas con sus
ganadores caben en las tablas. Ambos cálculos son externos.

## F4-359. Comparación sin acotar el reloj del socio

Para \(j,d\le448,\ p,w\ge0,\ x\ge214322\) se tiene
\[
 2^j3^p<2^d3^w\quad\Longrightarrow\quad
 2^j3^p(x+448)<2^d3^w x.
\]
[BrechaDoble](lean/BrechaDoble.lean) cancela factores y contrasta
449 pares de vecinos de las potencias en el núcleo de Lean. El
cociente crítico es \(3^{53}/2^{84}\). Para usar ese margen
uniforme se necesita \(x>448/(3^{53}/2^{84}-1)\).

Sea \(B=2788009000\). Usamos el [agotamiento de F4-317 y sus
dos recuentos](PRIMER_GLOBAL.md) para \(0<y\le B\). Ninguno conserva
altura hasta 448. [BordePrecio](lean/BordePrecio.lean) añade las 448
entradas siguientes, todas con pérdida a más tardar en 48.
[Control externo](control/balanceDuenos.py). Fijar ahora
\(214322\le x\le B\).

* Si \(H(x)>j\), los sitios hasta \(j\) son al menos \(x\).
  Por el margen simple de F4-317 hay altura hasta \(\min(j,448)\).
  Luego \(j<448\). Si hubiese una mejora, acortarla a prefijos altos.
  Su origen es a lo sumo \(x+j\le B+448\), así que su reloj es
  menor que 448. Si el origen fuese al menos \(x\), el empate no
  serviría y la brecha haría imposible una mejora estricta,
  pues \(G_d(y)x\le T^j x\le G_j(x)(x+448)\).
* Si \(H_{\rm pr}(x)>j\) hay altura y \(j<448\). Si hubiese un
  visitante menor, elegir uno de reloj mínimo. Tras su partida
  se mantiene al menos en \(x\) hasta la cita, pues un sitio
  inferior acortaría la visita. Por el mismo margen y agotamiento
  tiene altura y \(d<448\). Ahora
  \(G_j(x)x\le T^d y\le G_d(y)(x+448)\). La brecha impone que gane
  el visitante por precio, incluido el empate.

[RelojPrecio](lean/RelojPrecio.lean) demuestra ambas implicaciones
para toda \(j\). [Axiomas](evidencia/primerPrecio/axiomas.txt).
El teorema `BordePrecio.intervalo` sólo presupone el agotamiento
hasta \(B\) además de los límites de \(x\). El censo hasta \(B\)
y el tramo pequeño siguen siendo controles externos.
`bash control/comprobarPrimerPrecio.sh formal` comprueba los
módulos y `bash control/comprobarPrimerPrecio.sh datos` repite
F4-358 y el borde. El censo anterior se reutiliza.

## F4-360. Lo que pueden costar todos los desacuerdos

Es una demostración escrita independiente del corte anterior.
Con \(\alpha=\log_3 2,\ \beta=H_2(\alpha)\) en bits,
\(F(k)=2^{-(1-\beta)k}/(1+k)^{3/2}\), resulta
\[
 \#\{1\le x\le U:H(x)\ne H_{\rm pr}(x)\}
       \ll U^\beta/\sqrt{1+\log U}.
\]
Así las diferencias suman \(x^{-\gamma}\) en cantidad finita
para cada \(\gamma>\beta\), incluido \(\gamma=1\).

Basta una octava \(X=2^L\le x<2X\), \(L\) grande.
Por [el momento marcado de F4-288](RELOJ_NATURAL.md), para \(d\le L\)
hay \(O(XF(d))\) inicios \(0<y<2X\) con \(T^iy\ge X\) para
\(1\le i\le d\). Si se pide además \(c_d(y)\ge t>0\), la cota
es \(O(XF(d)/t)\).

En una diferencia tomar \(j=\min(H,H_{\rm pr})\), que es finito.
Descartar \(j\ge K=L-\lceil\log_2(4(L+1))\rceil\). Cuesta
\(O(XF(K-1))=O(LXF(L))\) pues el propio \(x\) se mantiene sobre
el piso hasta \(K-1\). En el resto \(x2^{-j}>4(L+1)\) y
\(P_j(x)\le x+j\) por la altura anterior a \(j\).
En cada cita elegida escribir \(Z=T^jx=T^dy,\ W=w_j(x),\
p=w_d(y)\) y
\[
 \lambda=G_j(x)/G_d(y)=2^{d-j}3^{W-p},\qquad
 P_d(y)=\lambda P_j(x).
\]

**Se adelanta el precio.** Si \(H_{\rm pr}(x)=j<H(x)\), elegir
una mejora. Se tiene \(x\le y<x+j,\ \lambda<1\) y todos los
sitios de \(y\) hasta la cita son al menos \(x\). En particular
\((1-\lambda)x\le j\) y \(\lambda>1/2\). Si \(d\le j\), la
cercanía impone \(W\ge p\), y el denominador \(2^{j-d}\) da
\(1-\lambda\ge2^{-j}\), imposible. Si \(j<d\le L\), el denominador
es \(3^{p-W}<2^{d-j+1}\). La separación entera da
\((1-\lambda)x>2^{j-1}\ge j\) para \(j\ge1\), y \(j=0\) ya es
imposible por el rango de \(y\). Así \(d>L\). Hay
\(O(XF(L)+L)\) orígenes posibles para \(y\), incluyendo la tira
\([2X,2X+L]\). Cada uno admite a lo sumo \(L+1\) valores de \(x\).

**Se adelanta el orden físico.** Si \(H(x)=j<H_{\rm pr}(x)\),
elegir entre los menores al de reloj más corto. Se tiene
\(\lambda>1\) y \(T^iy\ge x\) para \(1\le i\le d\). Además
\(Z\ge x\) por altura. La aplicación \(x\mapsto Z\) es inyectiva
incluso cambiando \(j\). Dos orígenes distintos aún sin derrota
de precio no pueden visitar un mismo sitio porque uno gana en
la comparación. Es [unico](lean/RelojPrecio.lean).

Si \(d\le L\), entonces \(P_d(y)\le y+d\). En efecto, la primera
aportación es a lo sumo \(1/3\), y si \(1\le i<d\) y
\(P_i(y)\le y+i\), el incremento es a lo sumo
\(P_i(y)/(3T^iy)\le2/3\). El caso \(d\le j\) queda excluido
por \(\lambda-1\ge2^{-j}\) y \(P_d(y)\ge\lambda x\).
Si \(j<d\le L\), se tiene \(\lambda-1\ge 2^{j-d}\), tanto
si \(W\ge p\) como si el denominador es \(3^{p-W}<2^{d-j}\).
Por ello
\[
 c_d(y)\ge\lambda x-y>x\,2^{j-d}\ge2^{L-d}.
\]
Fijado \(d\), cada \(y\) da un solo destino y con él a lo sumo
un \(x\). El coste es \(O(X\sum_{d\le L}2^{d-L}F(d))=O(XF(L))\)
por crecimiento geométrico salvo el factor polinomial.

Para \(d>L\) hay \(O(XF(L))\) elecciones de \(y\). Si desde
\(Z\) se conserva el piso \(X\) otros \(L\) pasos, el propio
\(x\) lo conserva hasta \(L\), lo que cuesta \(O(XF(L))\).
En otro caso \(Z\) está en las últimas \(L\) posiciones antes
de la primera caída de \(y\) bajo \(X\) tras el inicio. Véase
[UltimosAltos](lean/UltimosAltos.lean). Por la inyección esto
cuesta \(O(LXF(L))\). Se incluye así cualquier plazo de llegada.

En total \(LXF(L)\ll X^\beta/\sqrt L\). La suma por octavas
prueba la afirmación. No se ha usado la convergencia de ninguna
órbita.

## F4-361. Recuperar un reloj individual de las densidades

Para una progresión \(P\), sea \(D_P(j)\) la densidad natural
relativa con \(H>j\). Para **cada** \(x>0,\ j\ge0\),
\[
 \lim_{u\to\infty} D_{x+2^k3^u\mathbb N}(j)
       ={\bf1}_{H_{\rm pr}(x)>j},\qquad k\ge j.                 \tag{1}
\]
La convergencia es uniforme en \(k\ge j\). De hecho el lado
izquierdo antes del límite es independiente de esos bits extra.
Por [F4-288](RELOJ_NATURAL.md) la densidad es el límite de las
proporciones de \(A_{j,v}\) en la progresión al crecer \(v\).
El factor \(2^{k-j}\) permuta los tritos adicionales y
\(A_{j,v}\) tiene período \(2^j3^v\). Basta \(k=j\).

Si se pierde por precio a más tardar en \(j\), la mejora se
prolonga a \(j\) y [visita_final](lean/CimaCiclo.lean) da
\(H\le j\) salvo finitos términos en alguna precisión. Toda
precisión mayor hereda densidad cero de espera.

Si \(H_{\rm pr}(x)>j\), escribir \(Z=T^jx,\ W=w_j(x),\
A=P_j(x)\). Usar [los centros de F4-314](CIMAS_PRECIO.md)
sólo en la banda \(h=0\), que tiene un único destino \(Z\).
Se da el argumento para distinguir el límite ordinario de una
subsucesión. En \(x+2^j3^u q,\ u\ge1\), la altura hasta \(j\) es
común. Una derrota en una precisión mayor debe consumir más de
\(W+u\) impares, por el [transporte](lean/PrecioLibre.lean).
Al invertir y cortar cuando se han consumido exactamente
\(W+u\) impares, el sitio del corte tiene forma \(y+2^d q\)
con
\[
 T^d y=Z,\quad w_d(y)=W+u,\qquad
 \lambda_d=2^{d-j}/3^u>1,\qquad 0<y\le A\lambda_d .
\]
La [reducción al centro](lean/CentroCima.lean) asegura \(y\ge0\).
El destino excluye cero. La desigualdad estricta usa que el
precio en el centro no gana y \(2^{d-j}\ne3^u\).

Los pasos inversos restantes deben multiplicar el precio por
lo menos por \(\lambda_d\). Para \(q\) uniforme en tritos, el
coste por \(d,y\) es a lo sumo \(\lambda_d^{-2}\). En efecto
\(2^d\) es unidad ternaria y las palabras inversas de primer
cruce forman una anticadena. Una de longitud \(l\), peso \(i\),
tiene masa de legalidad \(3^{-i}\). Al multiplicarla por la
ganancia al cuadrado se obtiene \((3/4)^i(1/4)^{l-i}\).
Se suma primero a plazo finito por [ColaInversa](lean/ColaInversa.lean)
y se pasa al límite. Para \(\lambda_d>M>1\) el coste total es
a lo sumo \(2A/M\), sumando una geométrica en \(d\).

Para \(\lambda_d\le M\) sólo hay finitos \(y\le AM\). Cada uno
tiene **finitas** llegadas al sitio fijo \(Z\) con
\(G_d(y)\ge G_j(x)/M\). En efecto, una segunda llegada obliga
a un ciclo a partir de la primera. Cada vuelta completa reduce
el precio por un factor fijo menor que uno, por
[estricto](lean/CimaCiclo.lean). Así los pesos de esas llegadas
están acotados mientras \(W+u\) crece. Desde cierta precisión
no queda ningún centro de este tipo. Hacer crecer \(M\) prueba
(1) sin excepción de precisiones.

Al tender \(k,u\) a infinito por cualquier camino, la ley
relativa de \(H\) se concentra en \(H_{\rm pr}(x)\), usando
los entornos \(H>j\) del infinito. Para un valor finito se
restan dos colas, con el caso cero por complemento. En particular
recuperamos \(H(x)\) en todo el intervalo de F4-359 y F4-358 y
fuera del conjunto de F4-360. El centro 1 muestra por qué
identificar siempre ambos relojes requeriría otra razón.

Un origen es permanente si y sólo si en toda progresión
\(x+2^j3^u\mathbb N\), para cada \(j,u\), hay densidad positiva
con \(H>j\). Si es permanente basta afinar y usar (1). Si pierde,
una precisión da densidad cero. Es una condición puntual. Ni la
suma de excepciones ni el límite de densidades certifican que
cada miembro de una casilla tenga un socio menor.
