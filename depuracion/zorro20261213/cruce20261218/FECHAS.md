# Ratón y Leonas · La primera cita en cualquiera de los 6800 padres

[Criba lateral](LATERALES.md) · [Códigos](CODIGOS.md) · [Fechas de Victus 3](../victus3_20261218/ANTERIOR_SEIS.md) · [Reproducción](CONTROL.md)

En cada padre y para **cualquier fecha fija \(h\ge29\)** hay una
proporción positiva de orígenes cuya primera cita ocurre en esa fecha,
incluso dejando libre el reloj del visitante. Se aísla una progresión
que contiene esos casos y se acotan los adelantos dentro de ella.
Al descontar lo que cubre la criba lateral de 30, la mejora neta es **cero**.

## El origen y sus dos fechas

Trabajamos en positivos con \(T(x)=x/2\) en pares y \((3x+1)/2\) en
impares, continuando después de 1. Una visita a \(y\) significa
\(T^i m=y\) para algún \(0<m<n\) e \(i\ge0\), donde \(n\) es el origen.
Sea \(J\) el primer \(j\) con visita al centro \(T^j n\). Sea \(J_3\) el
primer \(j\) en el cual hay visita al centro o, si \(3\nmid T^j n\),
visitas a **ambos** lados \(\lfloor T^j n/3\rfloor\) y
\(3T^j n+(T^j n\bmod3)\). Los visitantes pueden diferir. Una primera
fecha inexistente vale infinito.

Para un padre \(r\), una fila usa un único resto \(2\le b<2048\).
Con \(k\ge0,\ M=9\cdot2^{27}\), se exige

\[
 n=r+589824(b+2048k)=N+Mk,\quad
 a=a_0+3^{19}k,\quad X=T^{27}n=3a+2,\quad
 w_{27}(n)=18,\quad 8n\le9a<9n .
\]

[Tardio27.alzar](../victus3_20261218/lean/Tardio27.lean) extiende las
pruebas en \(k=0\) a toda la fila. \(w\) cuenta los impares antes de
cada corte. Para \(s=h-29\), elegir la clase de \(k\) que cumple

\[
 z+1=3^s(a+1)/2^s,\qquad z=4u+2 .
\]

Es una clase módulo \(2^{s+2}\), porque \(3^{19}\) es impar. Se fija
\(v_2(a+1)=s\). Su peso dentro del padre es \(2^{16-h}\). No se
superponen ni dos fechas de una fila ni dos filas de un padre.
[Salida27](lean/Salida27.lean) identifica la unión en \(s\) con elegir
izquierda en \(X\), de densidad \(1/2\) en \(k\) dentro de la fila.

## Lo certificado en Lean

En \(h-2\) el centro es \(Y_s=3z+2\) y \(T^s a=z\). Dos pasos después,
\(T^h n=T^{s+2}a=3u+2\), con \(18+s\) y \(1+s\) impares. Por
[Primera27](lean/Primera27.lean) se cumplen las equivalencias

* \(J=h\) si y sólo si \(Y_s\) carece de visita.
* \(J_3=h\) si y sólo si \(Y_s\) y \(3Y_s+2\) carecen de visita.
  En ese caso también \(J=h\).

Una visita anterior al centro se prolonga hasta \(h-2\).
El centro en \(h-1\), \(6u+4\), es mayor que el origen y sólo admite
como predecesor a \(Y_s\). El lateral izquierdo ya lo visita \(a\)
en \(h-2\). La propagación del test de tres sitios descarta aperturas
anteriores en el segundo caso. Si \(s\ge2\) y únicamente se exige
\(J=h\), `optimo` prueba que todo otro par visitante-reloj necesita
**más** de \(s+2\) pasos y **más** de \(s+1\) impares para llegar a
\(3u+2\). El generador `Filas27` da al menos una fila por padre.
La existencia de visitas arbitrariamente tardías como **primeras**
usa además el recuento y la prueba escrita de abajo.

[Solape27](lean/Solape27.lean) prueba lo que sucede al adelantar la
consulta al paso 30. Allí \(T^3 a\) ya es el centro, con
\(w_{30}(n)=17+w_3(a)\), o es la izquierda **elegida**, con
\(w_{30}(n)=18+w_3(a)\). En los dos casos el precio de la pendiente
es estrictamente favorable, por \(3^{17}<2^{27}\). En efecto, antes
de resolver el signo, el paso sobre \(x\bmod3=2\) conserva la izquierda
y suma la misma paridad al socio. Al decidir izquierda, \(x=6v+4\),
el centro y el socio se reúnen y el socio acumula un impar más. La
inversión de tres pasos en [marcas30](control/marcas30.cpp) incluye
esta posibilidad sin pedir cifras ternarias. Si el programa se detiene
antes por otra visita o una bajada, el origen ya estaba cubierto.

## Densidad de las primeras citas

Se toma \(k\to\infty\) dentro de la clase binaria elegida, con
\(r,b,h\) fijos. Los dos sitios son afines inyectivos y de tamaño
\(O(n)\). Para reloj acotado del visitante, cada palabra se decide
por divisibilidad y comparación afín. La [imagen tardía de T](../../revision20261209/VISITAS_SIN_TOPE.md)
tiene densidad tendiendo a cero al crecer el reloj. Acota el resto
para los dos sitios aun después de condicionar a la clase fija.
Así existe la densidad y basta acotar las uniones crecientes de
congruencias. Todo límite que sigue es de este tipo.

**Deshacer la racha.** Para cada \(Y=X,3X+2\), con pendiente \(3^e\)
y \(e=20,21\) respectivamente, se busca al visitante de
\((3/2)^s(Y+1)-1\). Necesita más de \(s\) impares, pues
\(T^i m+1\le(3/2)^{w_i(m)}(m+1)\) y \(Y>n\). Tras invertir hasta el
impar número \(s\) desde el final, las posibilidades quedan cubiertas por

\[
 U=2^r(Y+1)-b',\qquad (r,b')=(0,1)
 \quad\text{o}\quad 1<b'\le2^r,\quad b'\text{ impar}.
\]

Aquí \(r\) es el número de pares invertidos en esa parte, independiente
del símbolo usado arriba para el padre. En los desvíos, la primera
llegada de \(b'\) a 1 por \(F\), mitad en pares y \((3b'-1)/2\) en
impares, usa esos \(r\) pares y a lo sumo \(s\) impares.
El argumento de [Rachas sin tope, apartado 2](../RACHAS_SIN_TOPE.md#2-los-desvíos-se-cuentan-con-1)
se aplica porque \(2^s\) divide \(Y+1\). Incluimos incluso los desvíos
con más impares, lo cual da una cota uniforme.

**Agotar los factores de tres.** La pendiente en \(k\) es \(2^j3^f\)
con \(j=r,\ f=e\) al empezar. Una inversión par suma uno a \(j\).
Una impar suma uno a \(j\) y resta uno a \(f\). Hasta \(j+f=41\)
se verifica que la pendiente es al menos \(M\) y la constante al menos
\(N\) en los nodos retenidos, salvo las fronteras ya pagadas. Desde
esa frontera \(j+f\) nunca decrece y \(2^{41}>M\). Un múltiplo de
tres mientras \(f>0\) ya sólo permite pares. Con \(f=0\) queda una
raíz \(y+2^jk\) con \(j\ge31\).

**Desde la raíz.** Una continuación de \(d\) pasos y \(q\) impares
requiere una clase de \(k\) módulo \(3^q\), independiente de la clase
binaria. Como \(M\) tiene un factor 9, no hay empate de pendientes.
Hasta el primer cruce \(2^{j+d}<M3^q\), las palabras sólo pueden dar
un menor en un conjunto finito por palabra. Para reloj fijo esto
desaparece en densidad. Se carga \(3^{-q}\) en cada primer cruce.
El potencial \(M^2 3^q/4^{j+d}\) domina ese precio y se conserva
al sumar los dos hijos. Se cuentan los primeros cruces hasta \(d=240\)
y se cobra el potencial restante.

**Fronteras.** Con \(f>0\), antes de cada impar sólo se admite una
paridad del número de pares. El factor de suma es a lo sumo
\(\sum_{i\ge0}4^{-1-2i}=4/15\). Así se paga
\(M^2 4^{-j}(4/15)^f\), también para desvíos con \(r+e\ge41\).
Se cuentan exactamente los desvíos hasta \(r=35\). A partir de 36
hay como máximo \(2^{r-1}\) candidatos por \(r\) por unicidad de la
primera llegada. Su suma ponderada por \(4^{-r}\) es a lo sumo \(2^{-36}\).
Los [pesos](../victus3_20261218/control/pesos27.py) se redondean
hacia arriba a billonésimas.

## Unión y controles externos

[Primera pasada](control/todas27.cpp) retiene 972 993 filas con
\(c+d<0,42\), donde \(c,d\) acotan por separado los adelantos en el
centro y la derecha. [Segunda pasada](control/cotejar_filas.cpp)
reconstruye cada palabra, genera los desvíos hacia delante y agrupa
las inversiones en [39 099 965 225 bloques](evidencia/bloques27.txt).
La huella de [familias.csv](evidencia/familias.sha256) identifica el
intermedio. Hay de 5 a 225 filas por padre y 66 en 212383.

En las [6800 filas de Victus 3](../victus3_20261218/evidencia/prefijos27.csv)
se conserva el descuento calculado con \(Q=0,10,14\).
Al peso bruto \(c+d\) se le resta, con redondeo hacia abajo,
\((\mathrm{bruto}-\mathrm{unión})/3^Q\) por cruces repetidos.
Sigue siendo una cota al usar la unión ampliada con desvíos ficticios.
Se usa el menor de esta cota y \(c\) para el centro solo. En las
otras filas se aplica la suma bruta sin descuento.
[Control por fecha](evidencia/fechas27.txt) repite 129 200 casos
de \(s=0,\ldots,18\) y comprueba los descuentos. En la fila histórica
de cada padre, para **todo** \(s\), la cota de \(J=J_3=h\) es al menos
\(0,666674086409\) dentro de la clase correspondiente.

Los [pisos por padre](evidencia/resumen27.csv) se suman porque los
orígenes están separados por sus bits. La cola geométrica en \(s\)
acota también la densidad superior de la unión restante, por la
divisibilidad de \(a+1\). El factor por fila al sumar las fechas es
\(1/4096\). Los [totales](evidencia/total27.txt) dan los siguientes
porcentajes inferiores, truncados.

| Suceso en estas filas, \(h\ge29\) | Sobre los 6800 padres juntos | En cada padre |
| --- | ---: | ---: |
| \(J=h\) | 2,7963538654 % | 0,0839713301 % |
| \(J=J_3=h\) | 2,7620915565 % | 0,0828677388 % |

En 212383 el segundo piso es 1,0776618320 %. Son cotas sobre los
orígenes del padre de partida. Los recuentos, el potencial y la
justificación del límite son externos a Lean.
