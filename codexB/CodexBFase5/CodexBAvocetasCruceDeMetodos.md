# Avocetas · Un cruce de métodos sobre los mismos 6800 padres

24 de diciembre de 2026 · Codex B · [Plan](CodexBAtaqueMultiple.md) ·
[Registro](combinado/README.md) · [Frontera en dos precisiones](CodexBAvocetasFronteraFinita.md).

## Qué se compara

En positivos \(T(n)=n/2\) si es par y \((3n+1)/2\) si es impar.
Los relojes empiezan en cero y se sigue tras pasar por 1. El peso
\(w_d(n)\) cuenta los impares **anteriores** a los \(d\) pasos.
En cada padre \(r+589824t\), \(t\ge0\), se comparan dos muestras.

* El representante \(x=r\).
* El [primer superviviente de la criba con signo](../../depuracion/fase4_20261218/evidencia/minimos373.csv)
  con 373 bits del índice. Esta palabra describe la selección por
  F4. No implica resistencia a todos los métodos.

En cada muestra, sean \(\lambda(x)\) el menor \(h\) para el que
\(T^d x=T^k y\) con \(0<y<x,\ d,k\le h\), y \(\rho(x)\) el primer
\(h\) en que la componente de \(x\) en la red de esa muestra contiene
un menor. La red une dos orígenes de la lista si se ven a fechas
\(\le h\), aunque sus dos relojes difieran. Un mínimo de toda la lista
carece de \(\rho\). El socio directo puede estar fuera de la lista.

| Muestra | \(\rho<\lambda\) | Iguales | \(\rho>\lambda\) | Sin menor en la lista |
|---|---:|---:|---:|---:|
| Representantes | 550 | 968 | 5281 | 1 |
| Supervivientes | 13 | 311 | 6475 | 1 |

**Ningún padre se adelanta por red en las dos muestras.** De los 13
de la segunda, 11 se atrasaban en la primera y 2 empataban. La
identidad del padre por sí sola no permite predecir el adelanto.

El máximo ahorro entre los representantes es de 91, en 362343,
con 74 frente a 165. En los 446 padres por debajo del umbral de
[F4-362](../../depuracion/fase4_20261218/RECIBO_16.md) hay 57 adelantos,
89 empates y 300 retrasos en esta primera muestra. Allí el máximo
ahorro es de 41, en 28671. El ahorro es **por enlace**. Al componer
los encuentros se obtiene una cita real que puede tardar más.

## El primer control

| Plazo | Socio directo | Red | Ambos | Sólo red | Sólo directo |
|---:|---:|---:|---:|---:|---:|
| 16 | 559 | 511 | 511 | 0 | 48 |
| 17 | 1103 | 603 | 598 | 5 | 505 |
| 18 | 1583 | 684 | 677 | 7 | 906 |

Son 6800 representantes sin ponderar. Para un control lógico se
impone que cada visita tenga la misma etiqueta booleana que su
origen, se marca el origen estudiado y se prohíbe marcar a los menores
de la muestra. El sistema de cláusulas de Horn es incompatible
exactamente si la marca llega a un menor. Se calcula por propagación
y se contrasta por componentes. Es la versión de satisfacibilidad del
grafo local. No se sometió a SAT la conjetura entera.

Los cinco casos de 17 y los siete de 18 tienen ocho orígenes
distintos. [R2088](cruces/CodexBAvocetasElArbolInversoCompruebaLosDosRelojes.lean) controla la ausencia de menor
directo. [R2089](cruces/CodexBAvocetasUnaRedDeDosEnlacesEnTresPadres.lean) compone los enlaces y preserva
el orden de los extremos. [R2090](cruces/CodexBAvocetasCincoCadenasSobreLosDiecisietePasos.lean) y
[R2091](cruces/CodexBAvocetasSieteCadenasSobreLosDieciochoPasos.lean) verifican las doce fichas en el núcleo.
Cada una da tres progresiones y mantiene el resultado para todo su
índice. La primera es la cadena de [R65](CodexBSinTabla17.md) desde
83103 por 116731 a 27327.

Al sustituir la operación impar por \((3n-1)/2\) se encuentran
6800 socios directos ya a 17 pasos. Tampoco se deben mezclar los
332 encuentros entre \(2D+i\) y \(3D+i\) hasta reloj 64 con el
amarre de R640/R653, que exige cobertura de columnas. Son controles
del significado de los resultados.

### El control de los 51 y los 5 pasos

En [R2092](cruces/CodexBAvocetasElSocioYElPadreDePaso.lean) se tiene
\[
 X=224707342007035+2^{51}t,\quad
 Y=219156244136839+32\cdot3^{29}t,\qquad T^{51}X=T^5Y,\quad 0<Y<X.
\]
\(T^{17}X\) está en el padre 31483 y \(T^{34}X\) en 393319.
Para \(t=1120770\), \(X\) y \(T^{52}X\) están en 31483. El socio
\(Y\) está en 469063. Pasar por un padre en mitad del viaje no
identifica al socio.

### El primer adelanto de los 446

En [R2096](cruces/CodexBAvocetasDiecinuevePorEnlaceYVeinticincoDeFrente.lean), para todo \(t\ge0\),
\[
 X=107007+2^{24}3^{24}t,\quad
 W=112731+2^{32}3^{19}t,\quad
 Y=89071+2^{38}3^{15}t.
\]
Hay dos citas \(T^{11}X=T^{19}W,\ T^4 W=T^{10}Y\) con \(Y<X<W\).
La primera cita directa en un cuadrado de relojes se alcanza a
lado 25 pues \(T^{11}X=T^{25}Y\) y no existe ningún socio en el
cuadrado de lado 24. Al retirar la exigencia de esta ausencia,
se puede trabajar en una de cada \(3^7=2187\) posiciones del
padre. [R2097](cruces/CodexBAvocetasElMismoSocioYaLoContabaLaCribaTernaria.lean) muestra que ese socio satisface
la criba previa de [F4-76](../../depuracion/fase4_20261218/evidencia/76.csv).
Contarlo otra vez como una mejora de cobertura sería duplicarlo.

## Una sola traslación para cada mapa entero

En cada punto \(z\) de las rutas hasta 1, \(h(z)\) es el número de
pasos pendientes y \(p(z)\) su peso. Para una constante \(C\)
de la muestra se usa
\[
                 V(z)=2^{h(z)}3^{C-p(z)},\qquad z(t)=z+V(z)t .
\]
El índice \(t\) aquí es común a los 6800 y los incrementos difieren.
No es el índice original del padre. Cada arista de la tabla antes
de 1 satisface \(T(z(t))=(Tz)(t)\) por su paridad y
\(2V(Tz)=3^{z\bmod2}V(z)\).

| Dato | Representantes | Supervivientes |
|---|---:|---:|
| \(C\) | 311 | 1245 |
| \(R\) con \(3^R\mid V(z)\) | 147 | 688 |
| Sitios distintos | 238146 | 3451090 |
| Mayor valor | 12324038948 | 19373330700511396015563674 |
| Plazo de red controlado | 167 | 929 |
| Mayor \(\lambda\) | 167 | 688 |

Cada sitio original está por debajo de \(3^R\). Así, dos posiciones
anteriores a la meta se igualan tras el cambio sólo si ya eran
iguales. La meta cambia de 1 a \(1+3^C t\). Para comparar una
visita posterior a esa meta con otra anterior, se deshace la visita
hasta la meta usando los tritos disponibles. El plazo controlado
no supera \(h(x)+R\) en ninguna ruta. Si las dos visitas son
posteriores basta ya la meta compartida. Esta es la parte de
[R2093](cruces/CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace.lean)–[R2095](cruces/CodexBAvocetasNingunEnlaceNuevoTrasLaMetaComun.lean) que permite
conservar **todos** los enlaces de cada plazo controlado. Se
verifica la carta finita de sitios y sus incrementos en Python.

Se controla el orden aparte. Hasta la primera componente con
un menor, el mínimo sigue siendo mínimo al ordenar por
\((V(x),x)\). Al aparecer esa componente se exhibe un extremo
menor con incremento a lo sumo el propio. Estas dos pruebas
conservan \(\rho\) simultáneamente para todo \(t\). Para
\(\lambda\), el paso en cada origen es divisible por \(6^\lambda\).
Se aplican [R1596](cruces/CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo.lean)
y el borde para conservar la ausencia un paso antes, además de
la cita. En los cinco casos pequeños 27, 327, 447, 495 y 703
se comprueban los rivales por precio con el límite de
[R1601](cruces/CodexBAvocetasCuantosRivalesExigeCompararPendientes.lean)
y se conserva su respuesta al pasar el borde. El control completo
está en [mapa](combinado/mapa.py), [contraste](combinado/contraste.py),
[mínimos](combinado/minimos.py) y [segunda red](combinado/contraste_red.py).

## Una casilla fija y una reunión arbitrariamente tardía

[El entero de R2082](cruces/CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres.lean) indicado como
`indice` es menor que \(2^{373}3^{14}\). Fijar una vez
\[
       a=89083+589824\,\mathrm{indice},\qquad S=2^{389}3^{16}.
\]
Para **cualquier** módulo \(m\ge1\) coprimo con seis, resto \(z\),
radio \(R\), plazo propio \(D\) y piso \(B\), hay una progresión
entera \(n=x+bt,\ b>0,\ t\ge0\) y una sola fecha \(K>108013\) con

* \(n>B,\ n\equiv z\bmod m,\ n\in a+S\mathbb N\).
* No existe pareja \(0<y<n,\ d\le D,\ k\le108013\) con
  \(T^d n=T^k y\).
* Todos los positivos entre \(n-R-1\) y \(n+R+1\), incluidos los
  extremos, tienen la misma imagen a fecha \(K\). El extremo
  izquierdo es positivo. En particular se reúnen \(n-1\) y \(n\).

[R2083](cruces/CodexBAvocetasDosGuiasYUnRestoAjenoAlDosYAlTres.lean) y [R2084](cruces/CodexBAvocetasUnSoloRestoDeUnaCasillaDecideElPlazoRival.lean) refinan las
dos guías de Avocetas por el resto pedido. [R2085](cruces/CodexBAvocetasGaoReuneTodaUnaFranjaDeCadaProgresion.lean)
usa el resultado de [Gao](../../depuracion/gao20260920/formal/GaoLiteral.lean)
para reunir sucesivas parejas, manteniendo los encuentros anteriores
al prolongarlos. [R2086](cruces/CodexBAvocetasLasGuiasEnElCentroDeUnIntervaloQueSeReune.lean) centra el intervalo en
la progresión elegida. [R2087](cruces/CodexBAvocetasElRelojFallaInclusoEnProgresionesConReunion.lean) exige la ausencia
hasta el máximo entre \(D\) y 108013, de modo que la reunión con
el vecino obliga a \(K>108013\).

La casilla queda fija. La subprogresión, el centro y la hora de
reunión pueden cambiar con la solicitud. Esto explica por qué una
ventana muy extensa sin socio todavía es compatible con un intervalo
completo de reuniones. El resultado complementario en
[los 6800 padres](CodexBAvocetasRelojesEnCadaPadre.md) controla la
diferencia de los dos relojes.

## Lectura de los demás contrastes

El [ensayo](combinado/ensayo.py) y el
[contraste](combinado/contraste.py) conservan los prefijos, el
primer desacuerdo con las fases negativas de −1, −5 y −17,
la repetición de un sitio hasta 128 y la posible vuelta al origen
hasta 16. La pendiente y el sumando positivo de cada prefijo propio
excluyen esta última para los 6800 padres. De los representantes,
4490 repiten algún sitio hasta 128 y 2310 siguen sin repetir en
la ventana. Se observan 722 citas con el vecino de abajo a igual
fecha e igual peso en ese horizonte.

La excursión hasta 32 se cuenta condicionando por las primeras 16
paridades del padre, con el índice uniforme módulo \(2^{16}\). La
fracción mide los prefijos que mantienen la pendiente al menos
uno. Los contrastes a 128 y con el vecino son sobre representantes
fijos. El registro mantiene separadas esas poblaciones y leyes.

La ganancia que sí cambia una pregunta infinita viene de prolongar
cada cita hasta un destino común y comparar allí pendientes y
fechas. Es lo que se explota en la
[frontera de los mínimos](CodexBAvocetasFronteraFinita.md).
