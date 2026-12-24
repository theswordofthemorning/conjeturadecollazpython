# Avocetas · Una pareja fija sustituye a las dos en la misma altura

Codex B · R1158–1173 · [El criterio de R653](CodexBAvocetasParidad.md) ·
[El margen para tramos](CodexBAvocetasMargen.md).

Sea \(D=2^d\), \(d\ge0\). Para \(1\le i<D\) las ramas son
\(a=i,\ b=D+i,\ c=2D+i,\ e=3D+i\). Usamos \(T(n)=n/2\) en pares y
\(T(n)=(3n+1)/2\) en impares positivos, con \(1\to2\to1\).
Escribimos \(x\sim_q y\) si \(T^j x=T^k y\) para relojes
independientes \(0\le j,k\le q\), y \(x\sim y\) con plazo libre.

## Resultado

**Para cada altura por separado**, las siguientes condiciones son
equivalentes. Cada una se exige para todos los índices \(1\le i<D\).

1. Se cumple el tablero binario de [R653](cruces/CodexBAvocetasCobertura.lean) sin huecos, con algún plazo.
   En cada columna se permite cualquiera de los tres repartos.
2. **Sólo se pide \(c\sim e\)**, es decir,
   \[
                       2D+i\sim 3D+i .
   \]
3. Se cumplen a la vez \(a\sim b\) y \(c\sim e\).
4. Cada una de las dos ramas altas se reúne con alguna otra rama de
   la columna. Si ambas eligen una baja, pueden elegir la misma.

En [R1173](cruces/CodexBAvocetasUnaParejaEnLugarDeDos.lean) la equivalencia conserva \(d\). Los plazos pueden cambiar.
La finitud de las columnas permite tomar un plazo común.

**Qué se recupera con un reloj.** Si la condición 4 vale hasta \(q\),
todos los positivos \(n<2D\) llegan a 1 en a lo sumo

\[
               81+16\max(d-7,0)\,q
\]

pasos. El reparto fijo de la condición 3 vale en toda la altura con
ese plazo más \(q\). Véanse [R1170](cruces/CodexBAvocetasCadaRamaAltaTieneCompania.lean), [R1171](cruces/CodexBAvocetasLaParteBajaDeUnSoloTablero.lean) y [R1172](cruces/CodexBAvocetasUnSoloRepartoEnLaMismaAltura.lean). La parte baja sí
llega a 1. En la alta se demuestra la reunión de cada pareja. Que
dos entradas se reúnan, por sí solo, deja abierto su destino común.

Por [R653](cruces/CodexBAvocetasCobertura.lean), Collatz equivale a la condición 2 en alturas sin cota.
El trabajo universal pendiente consiste en probar esas reuniones.
La propagación desde una altura dada queda reducida a una tabla fija.

## Cómo se obtiene la tabla finita

La prueba sirve para una regla \(R(a,b,c,e)\) estable al avanzar las
cuatro entradas un paso de \(T\). Para la condición 4, basta aplicar
\(T\) a cada igualdad de la reunión. Los dos relojes testigo se
conservan. Decimos que el paso \(S\) funciona en \(x\) si vale
\(R(x,x+S,x+2S,x+3S)\).

* Si todos los \(0<x<2S\) funcionan con paso \(2S\), se toma \(2x\)
  para obtener el paso \(S\) en \(0<x<S\). Esto recupera todos los
  niveles binarios inferiores en [R1158](cruces/CodexBAvocetasUnaReglaParaCuatroEntradas.lean).
* Para pasar de \(2^k S\) a \(3S\), con \(k\ge1\), se exige
  \(2^k x\equiv1\bmod3\). Para \(0<x<3S\), el entero
  \(y=(2^k x-1)/3\) satisface \(0<y<2^k S\). Las cuatro entradas
  \(y+2^k S p\) son impares. El primer paso da
  \(2^{k-1}(x+3Sp)\). Tras \(k\) pasos se tiene la columna deseada.
  [R1159](cruces/CodexBAvocetasDeUnaColumnaBinariaATres.lean) prueba también cómo se conserva la congruencia al invertir.

Escribimos \(D=128E,\ E=2^{d-7}\), con \(d\ge8\). Buscamos
pasos \(hE\) con \(h=2^t3^a\). Para una entrada \(y\), [R1160](cruces/CodexBAvocetasElCosteDeUnaPreimagen.lean) usa
su resto módulo \(3^a\). Si \(a=0\) basta \(t\le7\). Si \(a>0\),
se prueba algún \(1\le k\le4\) con \(2^k y\equiv1\bmod3\) y se
continúa con
\((a-1,t+k,(2^k y-1)/3)\). Cada éxito paga todas las preimágenes
dentro de la altura original. No se necesita que esta búsqueda
encuentre todas las maneras de hacerlo.

En [R1161](cruces/CodexBAvocetasQuincePasosPosibles.lean) el núcleo comprueba los restos empleados para los quince
valores de \(h\)

\[
 36,\ 48,\ 54,\ 64,\ 72,\ 81,\ 96,\ 108,\ 128,\ 144,\ 162,\ 192,\ 216,\ 288,\ 324 .
\]

Ningún \(a\) supera cuatro. Así, todos los módulos dividen a 81.
Algunos pasos superan \(128E\) porque se han aplicado pasos impares
a las entradas más pequeñas del tablero.

## Duplicar el intervalo

Se supone garantizada la llegada al ciclo de todos los positivos
menores que \(128E\). Se fija \(0<x<E\). Para la progresión \(x+kE\)
se marcan inicialmente los índices \(0\le k<128\).

Para cada paso \(h\) y cada \(0\le k<h\), se consulta el resto de
\(x+kE\) en la tabla. Si está autorizado y ya están marcados \(k\)
y \(k+h\), entonces una de las marcas \(k+2h,\ k+3h\) permite marcar
la otra. Las dos ramas altas pueden reunirse entre sí, o cada una
con una baja. Cada ronda lee sólo las marcas que había a su inicio.

**Tras 16 rondas están marcados todos los \(k<256\).** Este cálculo
cubre todos los \(x,E\) porque sólo intervienen \(x\bmod81\) y
\(E\bmod81\). Para el segundo hay 54 restos posibles al ser una
potencia de dos.

La verificación en Lean agrupa las 81 filas. Con
\(g=81+(E\bmod81)\) la posición del entero \(x+kE\) es

\[
                 j=(x\bmod81)+gk .
\]

Se tiene \(j<gh\) exactamente cuando \(k<h\). Además
\(j\equiv x+kE\bmod81\), y sumar \(nhE\) a la entrada suma \(ngh\)
a la posición. [R1162](cruces/CodexBAvocetasCopiarLasMascaras.lean) y [R1163](cruces/CodexBAvocetasDieciseisRondasParaLosRestos.lean) verifican las máscaras y las 54
duplicaciones en el núcleo. [R1164](cruces/CodexBAvocetasLaPosicionDeCadaNumero.lean) demuestra las tres propiedades de
la posición. [R1165](cruces/CodexBAvocetasTresMarcasArrastranLaCuarta.lean) y [R1166](cruces/CodexBAvocetasLaGarantiaDeUnaRonda.lean) certifican que cada marca obtenida por
desplazamientos y operaciones entre bits implica la afirmación sobre
el entero original. Las posiciones auxiliares que sobran al final de
cada grupo de \(g\) bits conservan su propia fila.

[R1167](cruces/CodexBAvocetasSeDuplicaLaFranja.lean) cubre los enteros que no son múltiplos de \(E\). Los múltiplos
son pares porque \(d\ge8\). Su mitad es menor que \(128E\). [R1168](cruces/CodexBAvocetasLaInduccionPorAlturas.lean)
cierra la inducción, partiendo de los primeros 255 positivos.

## Contar pasos y recuperar el reparto

[R1169](cruces/CodexBAvocetasOchentaPasosParaLaBase.lean) comprueba directamente que \(T^{80}n\in\{1,2\}\) para
\(1\le n\le255\). Esta propiedad es creciente en el tiempo. Si una
entrada está en el ciclo al tiempo \(t\), cualquier otra que se reúna
con ella hasta \(q\) está en el ciclo a tiempo \(t+q\). Basta continuar
\(t\) pasos desde la igualdad y usar monotonía. Cada ronda gasta a lo
sumo \(q\), por lo que se llega al ciclo en
\(80+16\max(d-7,0)q\) pasos y a 1 con uno más. Si \(q=0\), la
condición 4 es imposible en toda altura con columnas.

Las dos ramas bajas están en el intervalo recuperado. Si las dos
altas ya se reúnen, queda el reparto fijo. Si cada una toca una baja,
ambas llegan al ciclo con \(q\) pasos extra y se reúnen en 1.

**Contraste.** El [control independiente](control/CodexBAvocetasUnaPareja.py)
reconstruye los restos por preimágenes, comprueba los cuatro caminos
de cada tipo y sigue conjuntos de índices por separado para las
\(54\cdot81=4374\) posibilidades. Los [máximos obtenidos](evidencia/CodexBAvocetasUnaPareja.txt)
alcanzan 16 en las dos modalidades comprobadas. La formalización y sus 70 consultas
de axiomas figuran en el [recibo](evidencia/CodexBCrucesFase5.txt).
