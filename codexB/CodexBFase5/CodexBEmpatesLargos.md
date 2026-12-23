# Dos ganadores distintos en una misma V

Codex B · Fase 5 · [Inicio](README.md) · [Qué se estabiliza](CodexBOrigen.md)

**El primer empate del precio inverso ocurre en 16 pasos.** Para cada
entero \(v\ge0\) escribir
\[
 X=8361+2^{16}v,\qquad Y=7535+3^{10}v .
\]
Los ganadores que llegan a Y en 16 pasos son **exactamente X y 3X**.
Sus rutas se juntan por primera vez a reloj igual en el paso 16. Si
\(2^s\mid Y+1\), en cada una de las s fechas siguientes siguen ganando
**exactamente los mismos dos** para el destino que va recorriendo Y.
Se puede elegir una progresión de v para cualquier duración finita s.
No se ha obtenido una pareja concreta que gane para siempre.

Para \(v=0\) se ve la uve clásica en 15070. En el atajo,
\[
 \begin{array}{rclcl}
  8361 &\xrightarrow{15}&15070&\to&7535,\\
 25083 &\xrightarrow{15}& 5023&\to&7535.
 \end{array}
\]
La primera ruta acumula diez entradas impares y la segunda nueve.
El precio común es 493708689. Al tomar \(v=3^6j\), ambos nombres
pertenecen al dominio de [la función L](CodexBRayo.md). Uno da una
vuelta de longitud uno y el otro sube en su primer paso
\[
                      L(X)=X,\qquad L(3X)>3X .
\]
El precio, el destino y la fecha juntos no determinan ese comportamiento.

**Alcance.** Raíz, fuera de los 6800 padres. Los pesos de las primeras
16 entradas son 10 y 9 en las dos progresiones. El
[control de los padres](control/CodexBPadres.py) comprueba que sus
cabeceras tienen al menos 11. Es un ejemplo de conservación del nombre,
sin inferencias estadísticas sobre la reducción pendiente.

## Cómo se prueba la afirmación infinita

Denotar \(C_d(y)=2^d y-M_d(y)\). Para fijar solo k tritos del destino
considerar el máximo de \(C_d(y+3^k v)\) sobre \(v\ge0\), que llamaremos
\(U(d,k,y)\). Las condiciones de borde son \(U(0,k,y)=0\) y
\(U(d,0,y)=3^d-2^d\). Para \(U(d+1,k+1,y)\) se toma la oferta
\(U(d,k+1,2y)\) y, si \(y\equiv2\bmod3\), se compara con
\[
                     2^d+3U(d,k,(2y-1)/3).
\]
Gana la mayor. La recurrencia resulta de separar la última letra y la
congruencia de cada entrada. El tope se alcanza infinitas veces.
El intercepto se conserva al desplazar el destino por un múltiplo de
\(3^d\). Al levantar una rama se puede elegir un parámetro par porque
sumar \(3^d\) cambia su paridad. Sin tritos fijos se alcanza el tope
con una palabra entera de impares.

En este ejemplo \(U(16,10,7535)=105071\) y la ruta desde X lo alcanza
para todos los levantamientos. Por tanto
\[
                    M_{16}(Y)=3^{10}X=2^{16}Y-105071 .
\]
Para alcanzar este precio con i impares, el origen debe tener resto
\(493708689\cdot43691^i\bmod65536\), pues 43691 invierte el 3
módulo 65536. Solo para \(i=9,10\) ese resto tiene el peso requerido
entre las 17 posibilidades. En el paso anterior las entradas son
\(2Y\) y \((2Y-1)/3\), distintas. Eso excluye toda coincidencia anterior
a reloj igual.

Consideremos ahora una prolongación de s pasos impares desde Y. Si un
rival parte en el paso 16 desde z y hace e pasos pares entre esos s
pasos, la [banda de F4](../../depuracion/fase4_20261218/lean/BandaPar.lean)
le impone
\[
        3^e(Y+1)-2^e\le z<3^e(Y+1).
\]
Para \(e=0\) esto obliga a \(z=Y\). Si \(e>0\), en toda la banda vale
\(M_{16}(z)>3^eM_{16}(Y)\). Para \(1\le e\le5\) se comprueba con
\(U(16,10+e,3^e\cdot7536-q)\), \(1\le q\le2^e\), en 62 casos.
Para \(e\ge6\) basta \(z\ge3^eY\),
\(C_{16}(z)\le3^{16}-2^{16}\) y \(3^6\cdot105071>3^{16}\).
Ningún rival con un par en la cola puede empatar. La congruencia para
fijar s se resuelve en v módulo \(2^s\), al ser \(3^{10}\) impar.

**Demostrado en Lean.** [Reserva](lean/CodexBReservaPrecio.lean),
[recurrencia](lean/CodexBIntercepcion.lean),
[alcance del máximo](lean/CodexBOptimoModular.lean),
[orígenes exactos](lean/CodexBParExacto.lean) y
[persistencia](lean/CodexBParPersistente.lean), en particular
`empate`, `se_encuentran` y `arbitrario`. La distinción física está en
[CodexBDoblePrecio.lean](lean/CodexBDoblePrecio.lean), `opuestos`.

## Por qué se puede decir «primero»

**Recuento exacto independiente de Lean.** Para una palabra de d entradas
con w impares el precio al llegar a y es \(2^d y-A\), con
\[
      A=\sum_{j\ \mathrm{impar\ en\ la\ palabra}} 2^j
                                3^{\#\text{impares posteriores a } j} .
\]
Se numeran las posiciones desde cero y se suman las que tienen *entrada*
impar. La palabra es posible si y solo si \(2^d y\equiv A\bmod3^w\).
La necesidad sale al iterar. Para la suficiencia, al invertir una letra
par se dobla el destino. Una letra impar exige resto dos módulo tres y
da una preimagen impar positiva. La congruencia restante desciende por
inducción.

Dos rutas de igual intercepto y peso tendrían el mismo origen, luego
la misma ruta. Para cada intercepto repetido, sean \(w_1<w_2\) sus dos
pesos menores. En toda posible coincidencia está presente la congruencia
de \(w_2\). Si un intercepto mayor B de peso \(i\le w_2\) cumple
\(B\equiv A\bmod3^i\), ya gana en esa clase entera. Esta prueba necesaria
descarta todos los empates hasta 15. A fecha 16 sobreviven solo el
intercepto 105071 y los pesos 9 y 10. La congruencia es precisamente
\(y\equiv7535\bmod3^{10}\). El cálculo de arriba prueba la suficiencia.

[CodexBEmpates.py](control/CodexBEmpates.py) comprueba este descarte
de dos maneras, por agrupamiento de pesos y por un árbol de tritos.
También comprueba los competidores compatibles y recorre casos físicos.
[Tabla reproducible](evidencia/CodexBEmpates.csv).

## Una regla general para cualquier racha impar

Al fijar d y un destino y, suponer \(2^s\mid y+1\) y mirar los ganadores
que alcanzan \(T^i y\) en \(d+i\) pasos. **Para \(2d\le i\le s\) la
lista es constante**, incluidos los empates. El plazo de esta regla
depende solo de d. El [resultado de estabilización general](CodexBOrigen.md)
admite cualquier trayectoria y su plazo depende del origen.

**Demostración.** Para un ganador x al final de la racha, sea
\(z=T^d x\) y sea e el número de pares en las s entradas desde z.
La misma banda y la oferta inicial \(2^d y\) dan
\[
 3^e(y+1)\le z+2^e,\qquad
 2^d(z+1)\le V_d(x)+3^d\le3^e2^d y+3^d .
\]
Se sigue \(2^d(3^e-2^e+1)\le3^d\), lo que exige \(2e\le d\).
En efecto para \(e=k+1\) el paréntesis es al menos \(2\cdot3^k\),
mayor que \((3/2)^{2k+1}\).

Reflejar el desfase \(q=3^e(y+1)-z\) mediante
\(U(q)=q/2\) en pares y \(U(q)=(3q-1)/2\) en impares. Aquí U tiene
un solo argumento. La coincidencia de los extremos con e pares equivale
a que este recorrido termine en 1 con e pares. La verificación se hace
paso a paso, como en [F4-297/298](../../depuracion/fase4_20261218/FECHA_DOBLE.md).
Cada impar \(q>1\) da \(U(q)\ge4q/3\), por lo que \(U(q)^3\ge2q^3\).
Cada par divide el cubo por ocho y consume un par disponible.
Si todavía no se llegó a 1 en i pasos, se deduce
\(2^i q^3\le2^{4e}\) usando que el desfase restante es a lo sumo dos
elevado al número de pares restantes. Esto es imposible para \(i\ge4e\)
con \(q>1\). Luego la coincidencia ya se produjo a los \(2d\) pasos
si la racha alcanza esa longitud. Todo ganador final ganaba en los
prefijos y todos los empatados a partir de allí siguen la misma cola.

**Una sola prueba para todas las prolongaciones compatibles.** La pérdida
\[
 D(d,s,y)=3^s M_d(y)-M_{d+s}(T^s y)
\]
es no negativa durante la racha. Después de \(2d\) se multiplica por
tres en cada paso. A longitud s fija coincide entre todos los destinos
\(y+3^d v\) cuyo sucesor aritmético es divisible por \(2^s\), porque
sus diferencias son múltiplos de \(2^s3^d\) y los dos precios se
trasladan en igual cuantía. Por lo tanto, decidir si se conserva el
precio en **toda** longitud y **todo** levantamiento compatible equivale
a probar \(D=0\) en un solo levantamiento compatible de longitud \(2d\).
Los plazos más cortos quedan cubiertos por optimalidad de prefijos.

**Demostrado en Lean.** [Reflejo y reloj](lean/CodexBReflejoReloj.lean),
[ventana de longitud \(2d\)](lean/CodexBVentanaImpar.lean) y
[prueba única](lean/CodexBPruebaUnica.lean), `una`.

