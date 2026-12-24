# Avocetas · El descarte de los pesos 3 a 100 000 000 al corte

Codex B · [Las visitas](CodexBAvocetasTempranas.md) · [La familia de 13](CodexBAvocetasTrece.md).

**Resultado de cálculo con enteros.** En el tablero binario de [R653](cruces/CodexBAvocetasCobertura.lean),
para cualquier altura \(d\) y \(w_d(i)\le100\,000\,000\), todas las
columnas con dos reuniones a plazo \(d\) o menor pertenecen a la
lista de [R1078](cruces/CodexBAvocetasTreceYCadaCuadrupleMasUno.lean). Esto incluye todas las alturas hasta cien millones
porque \(w_d(i)\le d\). Se eliminan clases de columnas a la vez.
No se enumeraron \(2^{100\,000\,000}\) entradas.

[R1055](cruces/CodexBAvocetasLasDosVisitasAlCorte.lean)–[R1058](cruces/CodexBAvocetasUnSoloPasoEntreLlegadas.lean) prueban las condiciones necesarias del filtro.
[R1074](cruces/CodexBAvocetasLasVisitasDePesoUnoYDos.lean)–[R1083](cruces/CodexBAvocetasElConteoEnCadaAltura.lean) prueban en Lean la clasificación de los pesos 1 y 2,
el conteo y la deducción bajo el descarte de los demás.
La ejecución de los filtros de esta nota es externa a Lean.
El teorema de Evertse no es necesario para este cálculo finito.

## Primer control

En la orientación de [R1055](cruces/CodexBAvocetasLasDosVisitasAlCorte.lean) llamamos aquí \(p,q\) a la pareja **sin
cero** y \(r,s\) a la otra, cualquiera que sea el orden de los saltos.
Se permutan los nombres de ambas parejas si hace falta. Sean \(n,m\)
sus diferencias de reloj, \(a,b\) los pesos de los saltos y
\(M=3^w,\ y=T^d i\). Ambos recorren el final de la misma palabra
de paridades. En particular

\[
    1\le n,m<4w+2,\quad 0\le a\le\min(n,w),\quad
    0\le b\le\min(m,w),\quad
    (a-b)(n-m)\ge0,\quad |a-b|\le|n-m|.
\]

El [control en Python](control/CodexBAvocetasTempranas.py) recorre
hasta peso 35 los intervalos de enteros \(0<y<M\) que satisfacen

\[
 0\le(2^n-3^a)y-(3^a p-2^n q)M\le 2^{n-a}3^a
\]

y su análogo para la segunda pareja. Esta cota es la del resto de
[R817](cruces/CodexBAvocetasDosRestosUnError.lean). Se intersectan los intervalos y se comprueban literalmente las
visitas y la coincidencia de los sufijos. Hasta peso 10, otra función
recorre todas las llegadas unitarias directamente sin filtrar por
pendientes. Sólo sobrevive \(w=2,y=2\), de \(29\) a \(11\) en tres
pasos y de \(20\) a \(2\) en cinco. [Resultados](evidencia/CodexBAvocetasTempranas.txt).

## Filtro de los intervalos grandes

Para todos los pesos \(u\le w\le v\) a la vez ponemos \(H=2^{60}\),
\(E=2^{\max(0,60-u)}\), \(z=y/M\). Por [R1057](cruces/CodexBAvocetasElErrorAntesDelCorte.lean), para
\(R=3^a/2^n\) es necesario
\[
                -E/H\le R(z+p)-(z+q)\le0.
\]
Como \(1\le p,q\le3\) y \(u\ge2\), basta \(1/4\le R\le3\).

El [filtro en C++](control/CodexBAvocetasPendientes.cpp) recorre
\(a=0,\ldots,v\) y mantiene un intervalo entero para
\(3^a/2^j\in[1,2)\) a escala \(2^{112}\). Parte de 1, multiplica
por 3 y divide por 2 o por 4, redondeando hacia fuera. Exige que
los extremos certifiquen el mismo exponente \(j\) y que, al bajar a
escala \(H\), el resultado esté entre la mantisa guardada y ésta más
dos unidades. No intervienen logaritmos de punto flotante.

1. Para la pareja sin cero sólo hay que probar
   \(j-n\in\{-2,-1,0,1\}\). El entero \(U\) usado en lugar de
   \(HR\) queda por debajo con error a lo sumo 4. Como \(z+p<4\),
   se conserva el intervalo cerrado de
   \(-E-16\le(U-H)z+Up-Hq\le0\), redondeado hacia fuera a escala \(H\).
   Si \(n=1\) se aplica [R1058](cruces/CodexBAvocetasUnSoloPasoEntreLlegadas.lean). El programa se detiene si no puede
   aislar el intervalo de cero con la precisión usada.
2. Con \(r=0\) o \(s=0\), el intervalo de \(z\) da por monotonía
   cotas exteriores para \(3^b/2^m\) entre
   \((z+s-E/H)/(z+r)\) y \((z+s)/(z+r)\).
   Para cada exponente binario posible se buscan en la tabla ordenada
   todas las mantisas compatibles, descontando dos unidades por el
   error de la tabla. La pareja con cero no admite \(m=1\) por [R1058](cruces/CodexBAvocetasUnSoloPasoEntreLlegadas.lean).
   Se conservan las condiciones de los pesos de los sufijos.
3. Los [registros de cada tramo](evidencia/CodexBAvocetasPendientes.txt)
   incluyen todas las candidatas que quedaron. En los cinco intervalos
   fueron 0, 0, 0, 1 y 45. Puede repetirse una tupla de saltos en
   distintos intervalos de peso. Se cuentan por separado.

## Revisión de las coincidencias estrechas

Con \(R=3^a/2^n\) y \(S=3^b/2^m\), la desigualdad de [R1057](cruces/CodexBAvocetasElErrorAntesDelCorte.lean) exige

\[
  2^w\,
  \frac{|(p-r)RS+(s-p)R+(r-q)S+(q-s)|}{(1+R)(1+S)}
  \le32 .
\]

El [verificador](control/CodexBAvocetasPendientes.py) acota las dos
potencias por cuadrados sucesivos, con enteros de 120, 180 y 300 bits
significativos y redondeo exterior. La expresión del numerador sin
valor absoluto es afín en cada variable por separado. Sus extremos
están en las cuatro esquinas. Se toma la distancia del intervalo
resultante al cero y se divide por el mayor denominador posible.
El cociente así obtenido es una cota inferior válida.

La opción `--gmp` calcula además el determinante entero completo, en
la forma factorizada \((Ap-Lq)(B-V)-(Br-Vs)(A-L)\), con
\(A=3^a,L=2^n,B=3^b,V=2^m\). Divide \(32(A+L)(B+V)\) por
su módulo y toma el exponente binario del cociente entero.
El programa exige el mismo tope de \(w\) por las cuatro vías.
La [ejecución con enteros completos](evidencia/CodexBAvocetasPendientesGMP.txt)
confirmó los 46 descartes.
En el tramo que empieza en 1 000 001 el tope es 63 y en el que
empieza en 16 777 217 el mayor tope es 71. En ambos está por
debajo del menor peso que se examina.

La validez más allá de estos cien millones sigue abierta. En particular,
la constante no efectiva de la [prueba de finitud](CodexBAvocetasTempranas.md)
no se ha comparado numéricamente con el extremo del cálculo.
