# Avocetas · El primer peso y el regreso de las ausencias

Codex B · 23 de diciembre de 2026 · R1030–1044 · [Registro](CodexBAvocetasIndice.md).

## Clasificación para cualquier longitud fija

Con el [atajo y las firmas](CodexBAvocetasSieteFirmas.md), fijar
\(L\ge1\). La longitud real es \(L+1\). Escribimos \(R(d,w,y,L)\)
cuando hay un tramo de \(L+1\) índices consecutivos entre 1 y \(2^d-1\)
todos de firma \((w,y)\). Se requiere **igual peso e igual llegada a
la misma fecha**. Las cuatro ramas del amarre se recuperan añadiendo
\(3^w p\) a la llegada para \(p=0,1,2,3\). Se pueden seguir usando
todos los prefijos naturales.

Hay un primer peso \(W\) donde aparece algún tramo así. Póngase
\(B(W)=(2W+1)^2\). [R1043](cruces/CodexBAvocetasLosTresRegimenes.lean) separa tres casos.

| Peso | Regla para las llegadas |
|---|---|
| \(w<W\) | En ninguna altura hay racha. |
| \(w=W\) | Desde \(d=B(W)\), toda la tabla, tanto aciertos como ausencias, vuelve tras \(2\cdot3^{W-1}\) niveles. |
| \(w=W+1+j\) | Desde \(d=B(W)+2\cdot3^W+4j\), se obtiene cada unidad \(0<y<3^w\), \(3\nmid y\). |

En el tercer caso puede sustituirse \(B(W)\) por la altura de cualquier
racha concreta de peso \(W\). La cota es suficiente. En el segundo
caso se afirma un período, que podría admitir un divisor más pequeño.
El primer peso es computable con pruebas finitas. La clasificación es
por peso fijo. Al recorrer un tablero grande también crece su peso máximo.

## Por qué dejan de aparecer primeras fusiones

Sean \(x,x+1\) dos vecinos y \(u,v\) sus pesos tras \(a\) pasos.
Intercambiando los nombres de los dos puntos si hace falta, supongamos
\(u\le v\) y llamemos \(X,Y\) a sus llegadas respectivas. [R1030](cruces/CodexBAvocetasLaDistanciaDeDosVecinos.lean) prueba

\[
                   |3^{v-u}X-Y|<2\cdot3^v.
\]

Para cada origen \(n\) y su peso \(b\) la llegada pertenece a
\([3^b\lfloor n/2^a\rfloor,3^b(\lfloor n/2^a\rfloor+1))\).
Los cocientes de los vecinos difieren a lo sumo en una unidad. Este
argumento incluye los extremos de los intervalos binarios.

Si ambos avanzan a continuación \(k\) pasos pares y
\(2^k\ge2\cdot3^v\), la diferencia anterior es múltiplo de \(2^k\).
Sólo puede valer cero. Si \(u<v\), \(Y\) sería múltiplo de tres
tras haber visto al menos un impar, imposible. Se obtiene \(u=v\)
y \(X=Y\) ya antes de la tanda de pares. [R1031](cruces/CodexBAvocetasUnaTandaComunDePares.lean) y [R1032](cruces/CodexBAvocetasElPrecioDeNoCoincidir.lean) prueban
también que la coincidencia sobrevive a los pasos siguientes.

**Si dos vecinos acumulan como máximo \(W\) impares cada uno en
\(d\ge B(W)\) pasos, coinciden en peso y llegada.** Los primeros
\(B(W)\) pasos se dividen en \(2W+1\) bloques de \(2W+1\) pasos.
Como máximo \(2W\) bloques contienen algún impar de los dos recorridos,
y \(2^{2W+1}\ge2\cdot3^W\). Por transitividad se obtiene el mismo
resultado para un tramo de cualquier longitud. [R1033](cruces/CodexBAvocetasElLimiteDeLaPrimeraCopia.lean) no presupone que
los puntos terminen en 1.

## Una altura decide la existencia en cualquier altura

Supóngase \(d\ge B(W)\). Una racha de peso a lo sumo \(W\) en \(d+1\)
no puede cruzar de la primera mitad a la segunda. Contendría \(2^d-1\),
con \(d>W\) impares iniciales. Tampoco puede comenzar en \(2^d\),
pues sus dos primeros miembros tendrían que coincidir ya a fecha
\(d\), pese a tener pesos cero y positivo. Así se quita el bit alto
común y queda una racha positiva a fecha \(d\). [R1034](cruces/CodexBAvocetasElTramoNoCruzaElCorte.lean) y [R1035](cruces/CodexBAvocetasYaNoNacenRachas.lean)
verifican que en este rango cada racha se obtiene añadiendo un paso
común a una del piso anterior.

Si existe una racha de peso a lo sumo \(W\) antes de \(B(W)\), añadir
pares la lleva a \(B(W)\) conservando su peso. Si existe después,
se recorta hasta \(B(W)\) sin aumentar el peso. Por tanto [R1036](cruces/CodexBAvocetasUnaAlturaParaElPesoMinimo.lean)
decide la existencia en cualquier altura buscando **sólo pesos a lo
sumo \(W\) en un tramo del piso \(B(W)\)**. La existencia para algún
peso procede de [R1025](cruces/CodexBAvocetasUnaAlturaDeSemillas.lean). [R1037](cruces/CodexBAvocetasLaPrimeraRacha.lean) caracteriza el mínimo por estas decisiones
y prueba que quitar el último paso de una racha de peso mínimo en ese
rango sólo puede quitar un par.

## La tabla finita que se repite

Sea \(\mathcal Y_d\) el conjunto de llegadas de peso mínimo. Para
\(d\ge B(W)\), añadir un par y el argumento inverso dan

\[
   y\in\mathcal Y_{d+s}\quad\Longleftrightarrow\quad
            (2^s y\bmod 3^W)\in\mathcal Y_d,
       \qquad 0\le y<3^W,\quad s\ge0.
\]

Así el conjunto de códigos \(2^d y\bmod 3^W\) queda fijo. El orden
de 2 módulo \(3^W\) da el período. [R1038](cruces/CodexBAvocetasElPeriodoDeLasRachasMinimas.lean) y [R1039](cruces/CodexBAvocetasLaTablaDeLasAusencias.lean) formalizan las dos
direcciones, incluida la decisión negativa en cualquier piso posterior.

## Por qué en el peso siguiente desaparecen las ausencias

Partiendo de una racha en altura \(d\), peso \(W\) y llegada \(x\),
añadir \(n\) pasos, todos pares salvo un impar en la posición \(r\)
contada desde cero. La llegada final \(y\) satisface

\[
                2^n y\equiv3x+2^r\pmod{3^{W+1}}.
\]

Para una unidad objetivo, \(2^n y-3x\) también es unidad. Las potencias
\(2^r\) con \(0\le r<2\cdot3^W\) las recorren todas. Si \(n\) alcanza
esa longitud, siempre se puede insertar el impar. [R1040](cruces/CodexBAvocetasUnImparEnLaPosicionElegida.lean) y [R1041](cruces/CodexBAvocetasDeUnaRachaATodasLasUnidades.lean)
prueban la construcción.

Una vez cubiertas todas las unidades de peso \(w\ge1\), para una
unidad objetivo \(y\) de peso \(w+1\) se elige \(s\le3\) con
\(2^{s+1}y\equiv4\) o \(7\bmod9\). Entonces
\((2^{s+1}y-1)/3\bmod 3^w\) es unidad. Hay que añadir un impar y
\(s\) pares a su racha, rellenando por delante las fechas que falten
con la tabla completa del peso anterior. [R1042](cruces/CodexBAvocetasCuatroPasosPorPesoAdicional.lean) obtiene cuatro fechas
por cada aumento posterior.

## Consecuencia para el amarre

Una sola racha \(R(h,W,x,L)\) aporta ya las semillas para la
[decisión del margen](CodexBAvocetasMargen.md). [R1044](cruces/CodexBAvocetasDeUnaRachaAUnTableroSinHuecos.lean) permite tomar
\(C=h+2\cdot3^W-(W+1)\) para \(n\ge W+5\).
Si el tablero de altura \(n+C\) acierta en cada tramo de largo
\(L+1\) antes o en \(q\), el de altura \(n\) acierta en cada
columna antes o en \(n+\max(q,r)\), con \(r\) un plazo para los
cuartetos pequeños de pesos 1 a \(W\). Las dos tablas de semillas
garantizan la existencia de ese plazo bajo la hipótesis de cobertura.
Con \(C=h+2\cdot3^W+4\) se admiten todos los \(n\).

La periodicidad se refiere a la existencia de copias. Para transformar
esta reducción en una demostración de Collatz sigue haciendo falta una
razón que fuerce los encuentros de las parejas a alturas sin cota.
